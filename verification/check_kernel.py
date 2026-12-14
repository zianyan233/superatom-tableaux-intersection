"""Verify exact published source pins; optionally replay the endpoint axiom audit."""
from pathlib import Path
from hashlib import sha256
import argparse
import json
import os
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
VERIFY = ROOT / "verification"
LEAN = ROOT / "lean"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def read_axioms(text):
    result = {}
    for line in text.splitlines():
        match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]+)\]", line)
        if match:
            name, body = match.groups()
            axioms = body.split(", ")
        else:
            match = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            require(match is not None, f"Unexpected axiom output: {line}")
            name, axioms = match[1], []
        require(name not in result and set(axioms) <= STANDARD, f"Unexpected axioms for {name}")
        result[name] = axioms
    return result


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--lean", action="store_true", help="independently re-import and query the endpoint")
    args = parser.parse_args()
    manifest = json.loads((VERIFY / "kernel_manifest.json").read_text())
    units = manifest["ordered_modules"]
    names = set()
    count = 0
    for unit in units:
        module = unit["module"]
        require(bool(re.fullmatch(r"BMP\.W85\.U[0-9]{2}[ABC]?", module)), f"Unexpected module: {module}")
        require(module not in names, f"Duplicate module: {module}")
        names.add(module)
        b = (LEAN / (module.replace(".", "/") + ".lean")).read_bytes()
        require(sha256(b).hexdigest() == unit["source_sha256"], f"Source hash mismatch: {module}")
        require(not re.search(rb"\b(sorry|admit|axiom)\b", b), f"Admission or axiom declaration: {module}")
        for axioms in unit["axioms"].values():
            require(set(axioms) <= STANDARD, f"Nonstandard axiom: {module}")
            count += 1
    require(len(names) == manifest["physical_modules"] == 58, "Incorrect module count")
    require(sum(bool(re.fullmatch(r"BMP\.W85\.U[0-9]{2}", x)) for x in names) == 43, "Logical module count")
    actual_paths = {str(x.relative_to(LEAN)).replace("/", ".")[:-5] for x in (LEAN / "BMP").rglob("*.lean")}
    require(names == actual_paths, "Unexpected Lean source inventory")
    require(count == manifest["imported_axiom_checks"] == 2298, "Audit count mismatch")
    end = units[-1]
    oracle = end["axioms"]
    endpoint = manifest["final_theorem"]
    require(set(oracle[endpoint]) == STANDARD, "Endpoint does not have the expected standard axioms")
    producer = read_axioms((VERIFY / "final-producer.stdout.txt").read_text())
    consumer = read_axioms((VERIFY / "final-consumer.stdout.txt").read_text())
    require(len(producer) == 7 and producer == end["producer_embedded_axioms"], "Producer record mismatch")
    require(len(consumer) == 8 and consumer == oracle, "Consumer record mismatch")
    if args.lean:
        env = {**os.environ, "LEAN_NUM_THREADS": "1"}
        queries = "import BMP.W85.U43\n\n" + "".join(f"#print axioms {name}\n" for name in sorted(oracle))
        fresh = subprocess.run(
            ["lake", "env", "lean", "-j1", "-DwarningAsError=true", "--stdin"],
            cwd=LEAN, input=queries, capture_output=True, text=True, env=env, timeout=165,
        )
        require(fresh.returncode == 0 and not fresh.stderr, fresh.stdout + fresh.stderr)
        require(read_axioms(fresh.stdout) == oracle, "Fresh Lean output does not match the audit")
        print("Independent endpoint replay passed.")
    print("Verified 58 physical / 43 logical source pins, 2298 imported axiom checks, and final producer/consumer receipts.")


if __name__ == "__main__":
    main()
