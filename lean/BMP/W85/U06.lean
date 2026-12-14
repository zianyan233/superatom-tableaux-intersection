import BMP.W85.U05

namespace Superatom

structure Direction where
  r : ℤ
  col : ℤ → ℤ

def Good (l : ℤ) (d : Direction) (x : Matrix) := Sheet l x ∧ ∀ j, x j d.r = d.col j

def Positive (l s : ℤ) (d : Direction) : Prop :=
  ∃ j, active l s j ∧ d.col j = d.col (j-1) ∧ d.col (j+1) = d.col j + 1

def Negative (l s : ℤ) (d : Direction) : Prop :=
  ∃ j, active l s j ∧ d.col j = d.col (j-1) + 1 ∧ d.col (j+1) = d.col j

def turn (l s : ℤ) (d : Direction) : Direction :=
  ⟨d.r,fun j => if active l s j then d.col (j-1)+d.col (j+1)-d.col j else d.col j⟩
variable {l s i j c : ℤ} {x y : Matrix} {d : Direction}

theorem active.difference (a : active l s i) (b : active l s j) :
    ∃ m, j = i+l*m := by
  unfold active at a b
  have p := Int.emod_add_mul_ediv (i-s) l
  have q := Int.emod_add_mul_ediv (j-s) l
  refine ⟨(j-s)/l - (i-s)/l,?_⟩
  rw [Int.mul_sub]
  omega

theorem exclusion (hx : Sheet l x) (a : active l s i) (b : active l s j)
    (r t : ℤ) (A : x i r = x (i-1) r) (B : x (i+1) r = x i r+1)
    (C : x j t = x (j-1) t + 1) (D : x (j+1) t = x j t) : False := by
  obtain ⟨m,rfl⟩ := a.difference b
  have back (k : ℤ) : x (k+l*m) t = x k (t-l*m) := by
    have u := hx.per.travel k (t-l*m) m
    rw [Int.sub_add_cancel] at u
    exact u
  rw [show i+l*m-1=i-1+l*m by omega,back,back] at C
  rw [show i+l*m+1=i+1+l*m by omega,back,back] at D
  rcases le_total r (t-l*m) with h|h
  · have e := hx.monge r (t-l*m) h (i-1) i (by omega)
    omega
  · have e := hx.monge (t-l*m) r h i (i+1) (by omega)
    omega

theorem Good.positive (h : Good l d x) (p : Positive l s d) : shrink l s x = x := by
  obtain ⟨i,a,lo,hi⟩ := p
  simp only [← h.2] at lo hi
  funext j c
  by_cases b : active l s j
  · have u := h.1.rise c (j-1) j (by omega)
    have v := h.1.rise c j (j+1) (by omega)
    rw [shrink,if_pos b]
    by_contra bad
    exact exclusion h.1 a b d.r c lo hi (by omega) (by omega)
  · simp only [shrink,if_neg b]

theorem Good.negative (h : Good l d x) (p : Negative l s d) : grow l s x = x := by
  obtain ⟨i,a,lo,hi⟩ := p
  simp only [← h.2] at lo hi
  funext j c
  by_cases b : active l s j
  · have u := h.1.rise c (j-1) j (by omega)
    have v := h.1.rise c j (j+1) (by omega)
    rw [grow,if_pos b]
    by_contra bad
    exact exclusion h.1 b a c d.r (by omega) (by omega) lo hi
  · simp only [grow,if_neg b]

theorem Good.turn_up (h : Good l d x) (hl : 1 < l) (nonneg : ¬Negative l s d) :
    Good l (turn l s d) (grow l s x) := by
  refine ⟨h.1.grow hl s,fun j => ?_⟩
  have a := h.1.rise d.r (j-1) j (by omega)
  have b := h.1.rise d.r j (j+1) (by omega)
  simp only [turn,grow,h.2] at a b ⊢
  split
  next ok =>
    by_contra z
    exact nonneg ⟨j,ok,by omega,by omega⟩
  next => rfl

theorem Good.turn_down (h : Good l d x) (hl : 1 < l) (nonpos : ¬Positive l s d) :
    Good l (turn l s d) (shrink l s x) := by
  refine ⟨h.1.shrink hl s,fun j => ?_⟩
  have a := h.1.rise d.r (j-1) j (by omega)
  have b := h.1.rise d.r j (j+1) (by omega)
  simp only [turn,shrink,h.2] at a b ⊢
  split
  next ok =>
    by_contra z
    exact nonpos ⟨j,ok,by omega,by omega⟩
  next => rfl

theorem turn_involutive (hl : 1 < l) (s : ℤ) (d : Direction) :
    turn l s (turn l s d) = d := by
  cases d with
  | mk r f =>
    unfold turn
    congr 1
    funext j
    by_cases a : active l s j
    · simp only [if_pos a,if_neg (a.next hl),if_neg (a.prev hl)]
      omega
    · simp only [if_neg a]
end Superatom
