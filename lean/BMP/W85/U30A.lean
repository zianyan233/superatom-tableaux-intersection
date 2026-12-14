import BMP.W85.U29

namespace Superatom.Rows

abbrev Row := ℕ → ℕ

def count (x : Row) : ℕ → ℕ
  | 0 => 0
  | j+1 => count x j + x j

theorem count_step (a : Row) (i : ℕ) : count a (i+1)=count a i+a i := rfl

def Above (a b : Row) : Prop := ∀ j, count b (j+1) ≤ count a j
variable {a b c d : Row}

def Straight : List Row → Prop
  | [] => True
  | [_] => True
  | u::v::rest => Above u v ∧ Straight (v::rest)
end Superatom.Rows

namespace Superatom.Rows

abbrev Content := ℕ → ℕ

def total : List Row → ℕ → ℕ
  | [], _ => 0
  | u::rest, j => u j + total rest j
end Superatom.Rows

namespace Superatom.Rows
variable {μ : Content} {i : ℕ} {u : Row} {A B : List Row}

theorem add_total (A B : List Row) (j : ℕ) : total (A++B) j = total A j + total B j := by
  induction A with
  | nil => simp [total]
  | cons a xs h => rw [List.cons_append,total,h,total];omega
end Superatom.Rows

namespace Superatom.Rows

def blank : Row := fun _ => 0

def pad (p : ℕ) := List.replicate p blank
end Superatom.Rows

namespace Superatom.Rows

def width (k : ℕ) (μ : Content) (i p : ℕ) := min p (k-μ i+1)

inductive Split (k : ℕ) (μ : Content) : ℕ → ℕ → List ℕ → Prop
  | empty (i) : Split k μ i 0 []
  | step {i p ms} : 0<p → Split k μ (i+width k μ i p) (p-width k μ i p) ms →
      Split k μ i p (width k μ i p::ms)
variable {μ : Content} {k i p : ℕ} {ms : List ℕ}

theorem width_size (k : ℕ) (μ : Content) (i p : ℕ) (pos : 0<p) :
    0<width k μ i p ∧ width k μ i p ≤ p := by unfold width;omega

theorem split_exists (k : ℕ) (μ : Content) (i p : ℕ) : ∃ ms, Split k μ i p ms := by
  induction p using Nat.strongRecOn generalizing i with
  | ind p ih =>
    by_cases pos : 0<p
    · have q := width_size k μ i p pos
      obtain ⟨ms,s⟩ := ih (p-width k μ i p) (by omega) (i+width k μ i p)
      exact ⟨_,.step pos s⟩
    · rw [show p=0 by omega]
      exact ⟨[],.empty i⟩
end Superatom.Rows

namespace Superatom.Signature

abbrev Pair := ℕ × ℕ

def size (d : Pair) := d.1+d.2

def bridge (d u : Pair) := min d.2 u.1

def append (d u : Pair) : Pair := (d.1+(u.1-d.2),u.2+(d.2-u.1))

def capacity (d u : Pair) := d.1+(d.2-u.1)

def child (d u : Pair) (t : ℕ) := min t (capacity d u)

def headLow (d u : Pair) (t : ℕ) := bridge d u+(t-capacity d u)

def refill (d : Pair) (t : ℕ) : Pair := (t,size d-t)

def landed (d u : Pair) (t : ℕ) := refill u (headLow d u t)

def carried (d u : Pair) (t : ℕ) := refill d (child d u t)
variable {d u : Pair} {t : ℕ}

theorem left_fit (d u : Pair) (t : ℕ) : child d u t ≤ size d := by
  unfold child capacity size
  omega

theorem right_fit (a : t ≤ size (append d u)) : headLow d u t ≤ size u := by
  simp only [size,append] at a
  unfold headLow bridge capacity size
  omega

theorem refill_size (a : t ≤ size d) : size (refill d t)=size d := by
  change t + (size d - t) = size d
  omega

theorem left_size (d u : Pair) (t : ℕ) : size (carried d u t)=size d :=
  refill_size (left_fit d u t)

theorem right_size (a : t ≤ size (append d u)) : size (landed d u t)=size u :=
  refill_size (right_fit a)

theorem left_bridge (d u : Pair) (t : ℕ) : bridge d u ≤ (carried d u t).2 := by
  simp only [bridge,carried,refill,child,capacity,size]
  omega

theorem right_bridge (d u : Pair) (t : ℕ) : bridge d u ≤ (landed d u t).1 :=
  Nat.le_add_right _ _

theorem bridge_fixed (d u : Pair) (t : ℕ) :
    bridge (carried d u t) (landed d u t)=bridge d u := by
  apply le_antisymm
  · by_cases c : t ≤ capacity d u
    · have q : (landed d u t).1 = bridge d u := by
        change bridge d u + (t-capacity d u) = bridge d u
        omega
      exact le_trans (min_le_right (carried d u t).2 (landed d u t).1) (show (landed d u t).1 ≤ bridge d u by omega)
    · have q : (carried d u t).2 = bridge d u := by
        unfold capacity at c
        simp only [carried,refill,child,capacity,size,bridge]
        omega
      exact le_trans (min_le_left (carried d u t).2 (landed d u t).1) (show (carried d u t).2 ≤ bridge d u by omega)
  · exact le_min (left_bridge _ _ _) (right_bridge _ _ _)

theorem reduced_size (d u : Pair) :
    size (append d u) + 2*bridge d u = size d + size u := by
  simp only [size,append,bridge]
  omega

theorem capacity_size (d u : Pair) : capacity d u + bridge d u=size d := by
  unfold capacity bridge size
  omega

theorem capacity_fixed (d u : Pair) (t : ℕ) :
    capacity (carried d u t) (landed d u t) = capacity d u := by
  have a := capacity_size (carried d u t) (landed d u t)
  rw [bridge_fixed,left_size] at a
  have b := capacity_size d u
  omega

theorem low_count (d u : Pair) :
    (append d u).1 + bridge d u = d.1+u.1 := by
  simp only [append,bridge]
  omega

theorem high_count (d u : Pair) :
    (append d u).2 + bridge d u = d.2+u.2 := by
  simp only [append,bridge]
  omega

theorem landed_low (d u : Pair) (t : ℕ) :
    (append (carried d u t) (landed d u t)).1=t := by
  have a := low_count (carried d u t) (landed d u t)
  rw [bridge_fixed] at a
  change _ = child d u t+headLow d u t at a
  unfold child headLow at a
  omega

theorem combine (a : t ≤ size (append d u)) :
    append (carried d u t) (landed d u t)=refill (append d u) t := by
  have h := reduced_size (carried d u t) (landed d u t)
  rw [bridge_fixed,left_size,right_size a] at h
  have b := reduced_size d u
  have c := landed_low d u t
  apply Prod.ext
  · exact c
  · change _ = size (append d u)-t
    have e : size (append (carried d u t) (landed d u t))=size (append d u) := by omega
    unfold size at e ⊢
    omega

theorem recover_child (d u : Pair) (t : ℕ) :
    child (carried d u t) (landed d u t) (append d u).1 = d.1 := by
  rw [child,capacity_fixed]
  simp only [capacity,append]
  omega

theorem recover_head (a : t ≤ size (append d u)) :
    landed (carried d u t) (landed d u t) (append d u).1=u := by
  have e : headLow (carried d u t) (landed d u t) (append d u).1 = u.1 := by
    rw [headLow,bridge_fixed,capacity_fixed]
    simp only [append,capacity,bridge]
    omega
  change refill (landed d u t) (headLow (carried d u t) (landed d u t) (append d u).1) = u
  rw [e,refill,right_size a]
  exact Prod.ext rfl (by change size u-u.1=u.2;unfold size;omega)

theorem keep_final (a : t ≤ size (append d u)) :
    min u.2 (refill (append d u) t).2 ≤ (landed d u t).2 := by
  have b := right_size a
  have c := low_count d u
  have e := high_count d u
  have l : (landed d u t).1=bridge d u+(t-capacity d u) := rfl
  have r := capacity_size d u; have lb : bridge d u ≤ u.1 := min_le_right _ _
  unfold size at b r
  change min u.2 (size (append d u)-t) ≤ _
  unfold size
  omega
end Superatom.Signature

namespace Superatom.Tropical

inductive Expr (I : Type)
  | zero
  | input (i : I)
  | add (a b : Expr I)
  | sub (a b : Expr I)
  | top (a b : Expr I)

abbrev Program (I J : Type) := J → Expr I

abbrev Vec (I : Type) := I → ℤ
end Superatom.Tropical

namespace Superatom.Tropical

abbrev Coord := ℕ × ℕ

abbrev Board := Vec Coord

abbrev Transform := Program Coord Coord

def row (x : Board) (r : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => row x r j + x (r,j)

def wt (x : Board) (j : ℕ) : ℕ → ℤ
  | 0 => 0
  | r+1 => wt x j r + x (r,j)

theorem row_step (x : Board) (r j : ℕ) : row x r (j+1)=row x r j+x (r,j) := rfl

theorem wt_step (x : Board) (j i : ℕ) : wt x j (i+1)=wt x j i+x (i,j) := rfl

theorem wt_zero (x : Board) (j : ℕ) : wt x j 0=0 := rfl

structure Table (n : ℕ) (x : Board) : Prop where
  nonneg : ∀ i j, 0 ≤ x (i,j)
  bounded : ∀ i j, n ≤ i ∨ n ≤ j → x (i,j) = 0
  interlace : ∀ i j, row x (i+1) (j+1) ≤ row x i j
end Superatom.Tropical

namespace Superatom.Signature
open Tropical

def pair (x : Board) (j i : ℕ) : Pair := ((x (i,j)).toNat,(x (i,j+1)).toNat)

def sig (x : Board) (j : ℕ) : ℕ → ℕ → Pair
  | _,0 => (0,0)
  | i,r+1 => append (sig x j (i+1) r) (pair x j i)

def Fill (x y : Board) (j : ℕ) : ℕ → ℕ → ℕ → Prop
  | _,0,t => t=0
  | i,r+1,t =>
    let d := sig x j (i+1) r
    let u := pair x j i
    t ≤ size (append d u) ∧ pair y j i=landed d u t ∧
      Fill x y j (i+1) r (child d u t)
variable {x y z : Board} {n j i r t q : ℕ}

theorem Fill.bound (h : Fill x y j i r t) : t ≤ size (sig x j i r) := by
  cases r with
  | zero => exact le_of_eq h
  | succ r => exact h.1

theorem Fill.reduced (h : Fill x y j i r t) : sig y j i r = refill (sig x j i r) t := by
  induction r generalizing i t with
  | zero =>
    change t=0 at h
    subst t
    rfl
  | succ r ih =>
    rw [sig,sig,ih h.2.2,h.2.1]
    exact combine h.1

theorem Fill.sameSize (h : Fill x y j i r t) : size (sig y j i r) = size (sig x j i r) :=
  (congrArg size h.reduced).trans (refill_size h.bound)

theorem Fill.back (h : Fill x y j i r t) : Fill y x j i r (sig x j i r).1 := by
  induction r generalizing i t with
  | zero => rfl
  | succ r ih =>
    have e := h.sameSize
    refine ⟨?_,?_,?_⟩
    · change (sig x j i (r+1)).1 ≤ size (sig y j i (r+1))
      rw [e]
      exact Nat.le_add_right _ _
    · rw [sig,h.2.2.reduced,h.2.1]
      exact (recover_head h.1).symm
    · rw [sig,h.2.2.reduced,h.2.1,←carried,recover_child]
      exact ih h.2.2

theorem Fill.unique (h : Fill x y j i r t) (g : Fill x z j i r t)
    (lo : i≤q) (hi : q<i+r) : pair y j q = pair z j q := by
  induction r generalizing i t with
  | zero => omega
  | succ r ih =>
    by_cases c : i=q
    · subst q
      exact h.2.1.trans g.2.1.symm
    exact ih h.2.2 g.2.2 (by omega) (by omega)

theorem Fill.cell (h : Fill x y j i r t) (lo : i≤q) (hi : q<i+r) :
    size (pair y j q)=size (pair x j q) := by
  induction r generalizing i t with
  | zero => omega
  | succ r ih =>
    by_cases c : i=q
    · subst q
      rw [h.2.1]
      exact right_size h.1
    exact ih h.2.2 (by omega) (by omega)

theorem Fill.final (h : Fill x y j i (r+1) t) :
    min (pair x j i).2 (sig y j i (r+1)).2 ≤ (pair y j i).2 := by
  rw [h.reduced,sig,h.2.1]
  exact keep_final h.1

theorem final_le (x : Board) (j i r : ℕ) :
    (pair x j i).2 ≤ (sig x j i (r+1)).2 :=
  Nat.le_add_right _ _

theorem Fill.across (h : Fill x y j i (r+1+1) t) :
    bridge (pair x j (i+1)) (pair x j i) ≤ bridge (pair y j (i+1)) (pair y j i) := by
  let d := sig x j (i+1) (r+1)
  let u := pair x j i
  have a : bridge (pair x j (i+1)) u ≤ bridge d u :=
    le_min (le_trans (min_le_left _ _) (final_le x j (i+1) r)) (min_le_right _ _)
  have b : bridge d u ≤ (sig y j (i+1) (r+1)).2 := by
    rw [h.2.2.reduced]
    exact left_bridge d u t
  have c : bridge d u ≤ (pair y j i).1 := by
    rw [h.2.1]
    exact right_bridge d u t
  apply le_min
  · exact le_trans (le_min (min_le_left _ _) (le_trans a b)) h.2.2.final
  · exact le_trans a c

theorem Fill.adjacent (h : Fill x y j i r t) (lo : i≤q) (hi : q+1<i+r) :
    bridge (pair x j (q+1)) (pair x j q) ≤ bridge (pair y j (q+1)) (pair y j q) := by
  induction r generalizing i t with
  | zero => omega
  | succ r ih =>
    by_cases a : i=q
    · subst q
      cases r with
      | zero => omega
      | succ r => exact h.across
    exact ih h.2.2 (by omega) (by omega)
end Superatom.Signature

namespace Superatom.Signature
open Tropical

def output (x : Board) (j : ℕ) : ℕ → ℕ → ℕ → ℕ → Pair
  | _,0,_,q => pair x j q
  | i,r+1,t,q =>
    let d := sig x j (i+1) r
    let u := pair x j i
    if q=i then landed d u t else output x j (i+1) r (child d u t) q

def spin (n j : ℕ) (x : Board) : Board := fun a =>
  let u := output x j 0 n (sig x j 0 n).2 a.1
  if a.1<n then (if a.2=j then (u.1 : ℤ) else
    if a.2=j+1 then (u.2 : ℤ) else x a) else x a

structure Flip (n j : ℕ) (x y : Board) : Prop where
  nonneg : ∀ a b, 0 ≤ y (a,b)
  outside : ∀ a b, n≤a ∨ (b≠j ∧ b≠j+1) → y (a,b)=x (a,b)
  fill : Fill x y j 0 n (sig x j 0 n).2
variable {x y z : Board} {n j i r t q : ℕ}

theorem realize (a : t ≤ size (sig x j i r))
    (eq : ∀ b, i≤b → b<i+r → pair y j b=output x j i r t b) :
    Fill x y j i r t := by
  induction r generalizing i t with
  | zero =>
    change t ≤ 0 at a
    exact Nat.eq_zero_of_le_zero a
  | succ r ih =>
    refine ⟨a,?_,ih (left_fit _ _ _) ?_⟩
    · have e := eq i le_rfl (by omega)
      rw [output,if_pos rfl] at e
      exact e
    · intro b lo hi
      have e := eq b (by omega) (by omega)
      rw [output,if_neg (by omega : b ≠ i)] at e
      exact e

theorem spin_correct (nn : ∀ a b, 0 ≤ x (a,b)) (n j : ℕ) :
    Flip n j x (spin n j x) := by
  constructor
  · intro a b
    have := nn a b
    simp only [spin]
    split <;> omega
  · intro a b e
    by_cases s : a<n
    · have q : b≠j ∧ b≠j+1 := by omega
      simp only [spin,if_pos s,if_neg q.1,if_neg q.2]
    simp only [spin,if_neg s]
  · apply realize (Nat.le_add_left _ _)
    intro b _ hi
    have q : b<n := by omega
    simp only [pair,spin,if_pos q,↓reduceIte,if_neg (by omega : j+1≠j),Int.toNat_natCast]

theorem Flip.inverse (h : Flip n j x y) (nn : ∀ a b, 0 ≤ x (a,b)) : Flip n j y x := by
  refine ⟨nn,fun a b e => (h.outside a b e).symm,?_⟩
  have q : (sig y j 0 n).2=(sig x j 0 n).1 := by
    rw [h.fill.reduced]
    simp only [refill,size]
    omega
  rw [q]
  exact h.fill.back

theorem Flip.unique (h : Flip n j x y) (g : Flip n j x z) : y=z := by
  funext u
  obtain ⟨a,b⟩ := u
  by_cases e : n≤a ∨ (b≠j ∧ b≠j+1)
  · exact (h.outside a b e).trans (g.outside a b e).symm
  have q := h.fill.unique g.fill (Nat.zero_le a) (by omega)
  have p := h.nonneg a b
  have r := g.nonneg a b
  rcases (show b=j ∨ b=j+1 by omega) with s|s
  · subst b
    have t := congrArg Prod.fst q
    change (y (a,j)).toNat=(z (a,j)).toNat at t
    omega
  · subst b
    have t := congrArg Prod.snd q
    change (y (a,j+1)).toNat=(z (a,j+1)).toNat at t
    omega

theorem spin_twice (nn : ∀ a b, 0 ≤ x (a,b)) (n j : ℕ) : spin n j (spin n j x)=x := by
  have h := spin_correct nn n j
  exact (spin_correct h.nonneg n j).unique (h.inverse nn)

def pairs (x : Board) (j : ℕ) : ℕ → ℕ → ℕ
  | _,0 => 0
  | i,r+1 => pairs x j (i+1) r + bridge (sig x j (i+1) r) (pair x j i)

theorem Fill.matches (h : Fill x y j i r t) : pairs y j i r=pairs x j i r := by
  induction r generalizing i t with
  | zero => rfl
  | succ r ih =>
    rw [pairs,pairs,ih h.2.2,h.2.2.reduced,h.2.1]
    exact congrArg (fun a => pairs x j (i+1) r+a)
      (bridge_fixed (sig x j (i+1) r) (pair x j i) t)

theorem tally (nn : ∀ a b, 0 ≤ x (a,b)) (i r j : ℕ) :
    wt x j (i+r) = wt x j i + ↑(pairs x j i r + (sig x j i r).1) ∧
    wt x (j+1) (i+r) = wt x (j+1) i + ↑(pairs x j i r + (sig x j i r).2) := by
  induction r generalizing i with
  | zero =>
    constructor <;> simp [pairs,sig]
  | succ r ih =>
    have a := ih (i+1)
    rw [wt_step x j i,wt_step x (j+1) i] at a
    have b := low_count (sig x j (i+1) r) (pair x j i)
    have c := high_count (sig x j (i+1) r) (pair x j i)
    have l : ((pair x j i).1 : ℤ)=x (i,j) := Int.toNat_of_nonneg (nn i j)
    have m : ((pair x j i).2 : ℤ)=x (i,j+1) := Int.toNat_of_nonneg (nn i (j+1))
    rw [show i+(r+1)=i+1+r by omega,pairs,sig]
    omega

theorem Flip.weight (h : Flip n j x y) (nn : ∀ a b, 0 ≤ x (a,b)) :
    wt y j n = wt x (j+1) n ∧ wt y (j+1) n=wt x j n := by
  have a := tally nn 0 n j
  have b := tally h.nonneg 0 n j
  rw [h.fill.matches,h.fill.reduced] at b
  simp only [Nat.zero_add,wt,refill,size] at a b
  omega

theorem Flip.other (h : Flip n j x y) (ne : q≠j ∧ q≠j+1) (r : ℕ) :
    wt y q r=wt x q r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [wt,wt,ih,h.outside r q (Or.inr ne)]
end Superatom.Signature
