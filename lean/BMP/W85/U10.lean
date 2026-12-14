import BMP.W85.U09

namespace Superatom
open Symbol

def descentWord (R : ℤ) : ℕ → List Symbol
  | 0 => []
  | n+1 => descentWord R n ++ [Symbol.cmp (R-1-n)]

def sweepWord (r l a : ℤ) : List Symbol := descentWord (r+l) (r+l-1-a).toNat

def prefixWord (l : ℤ) : ℕ → List Symbol
  | 0 => []
  | n+1 => prefixWord l n ++ sweepWord 0 l n
variable {r l a c : ℤ} {x y z : Matrix}

theorem Scan.unique (hl : 0 < l) (hy : Sheet l y) (hz : Sheet l z)
    (sy : Scan r l a x y) (sz : Scan r l a x z) : y = z := by
  have h (j i : ℤ) (w : Window r l i) : y j i = z j i := by
    by_cases q : i ≤ a
    · rw [sy.stop j i w q,sz.stop j i w q]
    · rw [sy.move j i w (by omega),sz.move j i w (by omega)]
  have L := periodicBelow hy.per hz.per hl (r:=r) (fun j i w => (h j i w).le)
  have R := periodicBelow hz.per hy.per hl (r:=r) (fun j i w => (h j i w).ge)
  exact funext fun j => funext fun i => le_antisymm (L j i) (R j i)

theorem active.chart (lo : r < a) (hi : a < r+l) (h : Window r l c) :
    active l a c ↔ a=c := by
  have own : active l a a := by simp [active]
  refine ⟨fun b => ?_,fun e => e ▸ own⟩
  obtain ⟨d,e⟩ := own.difference b
  obtain ⟨u,v⟩ := h
  have hl : 0 ≤ l := by omega
  rcases lt_trichotomy d 0 with p|p|p
  · have q := Int.mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) hl
    rw [Int.mul_neg_one] at q
    omega
  · rw [p,Int.mul_zero,Int.add_zero] at e
    exact e.symm
  · have q := Int.mul_le_mul_of_nonneg_left (show 1 ≤ d by omega) hl
    rw [Int.mul_one] at q
    omega

theorem Scan.letter (hl : 1 < l) (hx : Sheet l x) (hy : Sheet l y)
    (sy : Scan r l a x y) (lo : r < a) (hi : a < r+l) :
    Scan r l (a-1) x (rightStep l a y) := by
  have stop (j c : ℤ) (w : Window r l c) (q : c ≤ a-1) :
      rightStep l a y j c = x j c := by
    rw [rightStep,if_neg (fun e => by have := (active.chart lo hi w).mp e;omega)]
    exact sy.stop j c w (by omega)
  refine ⟨stop,?_,?_⟩
  · intro j i w b
    rw [rightStep]
    by_cases p : a=i
    · subst i
      have active_a : active l a a := by simp [active]
      rw [if_pos active_a,sy.stop j (a-1) ⟨by omega,by omega⟩ (by omega),
        sy.move j (a+1) ⟨by omega,by omega⟩ (by omega)]
      unfold bubble
      rw [Int.add_sub_cancel]
      have p := hx.slope j (a-1) a (by omega)
      omega
    · rw [if_neg (fun e => p ((active.chart lo hi w).mp e))]
      exact sy.move j i w (by omega)
  · intro j
    have p := (hy.right hl a).per (j-l) (a-1)
    have q := hx.per (j-l) (a-1)
    rw [Int.sub_add_cancel] at p q
    rw [p,q]
    exact stop _ _ ⟨by omega,by omega⟩ le_rfl

theorem no_letters (_hl : 1 < l) (hx : Sheet l x) : Scan r l (r+l-1) x x := by
  refine ⟨fun _ _ _ _ => rfl,?_,fun _ => rfl⟩
  intro j i w b
  have e : i = r+l := by have := w.2;omega
  subst i
  have p := hx.slope j (r+l-1) (r+l) (by omega)
  unfold bubble
  omega

theorem descent_exact (hl : 1 < l) (hx : Sheet l x) (hy : Sheet l y) (sy : Scan r l a x y)
    (lo : r ≤ a) (n : ℕ) (len : a = r+l-1-n) (tail : List Symbol) :
    Possible l (descentWord (r+l) n ++ tail) x ↔ Possible l tail y := by
  induction n generalizing a y tail with
  | zero =>
    rw [Int.natCast_zero,Int.sub_zero] at len
    subst a
    have eq := Scan.unique (by omega) hy hx sy (no_letters hl hx)
    rw [eq]
    exact Iff.rfl
  | succ n ih =>
    have p : a+1 = r+l-1-n := by omega
    obtain ⟨hz,q⟩ := makeScan hx (show r ≤ a+1 by omega) (l:=l) (by omega)
    have u := q.letter hl hx hz (by omega) (by omega)
    rw [Int.add_sub_cancel] at u
    have e := sy.unique (by omega) hy (hz.right hl (a+1)) u
    rw [descentWord,List.append_assoc,List.singleton_append,← p,e]
    exact ih hz q (by omega) p (Symbol.cmp (a+1)::tail)

theorem sweep_exact (hl : 1 < l) (hx : Sheet l x) (hy : Sheet l y) (sy : Scan r l a x y)
    (lo : r ≤ a) (hi : a < r+l) (tail : List Symbol) :
    Possible l (sweepWord r l a ++ tail) x ↔ Possible l tail y :=
  descent_exact hl hx hy sy lo (r+l-1-a).toNat (by omega) tail
end Superatom
