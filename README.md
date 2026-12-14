# Super atoms by intersection of marked affine words

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25192584.svg)](https://doi.org/10.5281/zenodo.25192584)

A preprint and Lean 4 formalization of the **tableau-set equality** in Blasiak–Morse–Pun, Conjecture 2.22. This is not merely a coefficient identity, a bounded test, or a result only for rectangular weights.

**Problem source:** [J. Blasiak, J. Morse and A. Pun, *Demazure crystals and the Schur positivity of Catalan functions*, Inventiones Mathematicae 236 (2024), 483–547, Conjecture 2.22, p. 494](https://doi.org/10.1007/s00222-024-01237-5). See published equation (2.16) and [the Lapointe–Lascoux–Morse definition of super atoms](https://arxiv.org/abs/math/0008073).

- [Preprint](paper/main.pdf) and [LaTeX source](paper/main.tex)
- [Final Lean statement](lean/BMP/W85/U43.lean): `Superatom.Tableaux.Paper.original_tableaux`
- [Verified source and axiom record](verification/kernel_manifest.json)
- Final [producer output](verification/final-producer.stdout.txt) and [independent import output](verification/final-consumer.stdout.txt)

## Verification

The direct tableau formalization completed under Lean 4.33.1 and the Mathlib revision pinned in `lean/lakefile.toml`. There are 43 logical modules and 58 physical compilation units. The final theorem's dependencies are exactly `propext`, `Classical.choice`, and `Quot.sound`. The 2,298 imported axiom queries include repeated boundary checks and are not a distinct-theorem count. The relation between the Lean definitions and the two publications is explained in the manuscript, which also gives a separate affine argument. Lean does not certify the prose of that separate argument.

With Lean 4.33.1 and Git installed, the conventional clean-checkout commands are:

```sh
cd lean
lake update
lake exe cache get
LEAN_NUM_THREADS=1 lake --wfail build
cd ..
python3 -B verification/check_kernel.py --lean
PYTHONOPTIMIZE=0 python3 -B verification/strips.py
PYTHONOPTIMIZE=0 python3 -B verification/pathcheck.py
PYTHONOPTIMIZE=0 python3 -B verification/boundary.py
```

The exact source and record checks alone do not require Lean: run `python3 -B verification/check_kernel.py`. OLean hashes record the verified build; an independent rebuild need not reproduce binary encodings byte-for-byte. Finite test fixtures audit conventions, not the universal claim.

AI assistance was used in the mathematical exploration, formalization, tests and exposition. The paper and code have not undergone journal peer review.
