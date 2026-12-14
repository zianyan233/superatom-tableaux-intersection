import BMP.W85.U08

namespace Superatom
variable {x y z u : Matrix} {r l a b c d : ℤ}

def idx (a c : ℤ) := if c ≤ a then c else c-1

def sweep (r l a : ℤ) (x : Matrix) : Matrix := fun j c =>
  min (x j (idx a c)) (x j (r+l) + (r+l-c))

theorem idx_bound (ha : r ≤ a) (hc : Window r l c) :
    r ≤ idx a c ∧ idx a c ≤ c := by
  obtain ⟨lo,hi⟩ := hc
  unfold idx
  split <;> omega

theorem idx_gap (a : ℤ) (cd : c ≤ d) :
    idx a c ≤ idx a d ∧ idx a d - idx a c ≤ d-c := by
  unfold idx
  split <;> split <;> omega

theorem sweep_stop (hx : Sheet l x) (j : ℤ) (hc : Window r l c) (ac : c ≤ a) :
    sweep r l a x j c = x j c := by
  have p := (hx.slope j c (r+l) hc.2).2
  unfold sweep idx
  rw [if_pos ac]
  exact min_eq_left p

theorem sweep_strip (hx : Sheet l x) (hr : r ≤ a) (ha : a < r+l) :
    Strip r l (sweep r l a x) := by
  constructor
  · intro j
    have w : Window r l r := ⟨le_rfl,by omega⟩
    rw [sweep_stop hx j w hr]
    have m := (hx.slope (j+l) (idx a (r+l)) (r+l)
      (idx_bound hr (c:=r+l) (l:=l) ⟨by omega,le_rfl⟩).2).1
    have p := hx.per j r
    unfold sweep
    omega
  · intro j c d _ cd _
    have gap := idx_gap a cd
    have p := hx.slope j _ _ gap.1
    unfold sweep
    omega
  · intro c _ j k jk
    have p := hx.rise (idx a c) j k jk
    have q := hx.rise (r+l) j k jk
    unfold sweep
    omega
  · intro c d lo cd hi j k jk
    have gap := idx_gap a cd
    have m := hx.monge _ _ gap.1 j k jk
    have n := hx.monge (idx a c) (r+l)
      (le_trans gap.1 (le_trans (idx_bound hr (c:=d) (l:=l) ⟨le_trans lo cd,hi⟩).2 hi)) j k jk
    have p := hx.slope j _ _ gap.1
    unfold sweep
    omega
  · intro c hc
    have h := idx_bound hr hc
    have endc := hc.2
    obtain ⟨⟨i,low⟩,⟨m,high⟩⟩ := hx.ends (idx a c)
    obtain ⟨⟨i',low'⟩,⟨m',high'⟩⟩ := hx.ends (r+l)
    constructor
    · refine ⟨min i i',fun j hj => ?_⟩
      unfold sweep
      rw [low j (by omega),low' j (by omega)]
      omega
    · refine ⟨max m m',fun j hj => ?_⟩
      unfold sweep
      rw [high j (by omega),high' j (by omega)]
      omega

noncomputable def swept (r l a : ℤ) (x : Matrix) := sew r l (sweep r l a x)

theorem makeScan (hx : Sheet l x) (hr : r ≤ a) (ha : a < r+l) :
    Sheet l (swept r l a x) ∧ Scan r l a x (swept r l a x) := by
  have hl : 0 < l := by omega
  have s := sweep_strip hx hr ha
  have h : Sheet l (swept r l a x) := s.complete hl
  have stop (j c : ℤ) (w : Window r l c) (ac : c ≤ a) :
      swept r l a x j c = x j c :=
    (s.chart hl j c w).trans (sweep_stop hx j w ac)
  refine ⟨h,stop,?_,?_⟩
  · intro j c w ac
    exact (s.chart hl j c w).trans (by simp [sweep,bubble,idx,not_le.mpr ac])
  · intro j
    have p := h.per (j-l) a
    have q := hx.per (j-l) a
    rw [Int.sub_add_cancel] at p q
    rw [p,q]
    exact stop _ _ ⟨hr,le_of_lt ha⟩ le_rfl

theorem Scan.compare (sx : Scan r l a x y) (su : Scan r l b z u)
    (hl : 0 < l) (sy : Sheet l y) (sz : Sheet l z) (hu : Sheet l u)
    (le : Below x z) (ab : b ≤ a) : Below y u := by
  apply periodicBelow sy.per hu.per hl (r:=r)
  intro j c w
  by_cases h : c ≤ a
  · rw [sx.stop j c w h]
    exact le_trans (le j c) (su.rise sz.slope j c w)
  · rw [sx.move j c w (by omega),su.move j c w (by omega)]
    have L := le j (c-1)
    have R := le j (r+l)
    unfold bubble
    omega
end Superatom
