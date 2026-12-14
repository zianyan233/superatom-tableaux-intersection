import BMP.W85.U03

namespace Superatom

def active (l s i : ℤ) : Prop := (i-s)%l = 0

instance (l s i : ℤ) : Decidable (active l s i) := inferInstanceAs (Decidable ((i-s)%l = 0))

def grow (l s : ℤ) (x : Matrix) : Matrix := fun j c =>
  if active l s j then min (x (j-1) c + 1) (x (j+1) c) else x j c

def shrink (l s : ℤ) (x : Matrix) : Matrix := fun j c =>
  if active l s j then max (x (j-1) c) (x (j+1) c - 1) else x j c

def rightStep (l s : ℤ) (x : Matrix) : Matrix := fun j c =>
  if active l s c then min (x j (c-1)) (x j (c+1)+1) else x j c

def origin : Matrix := fun j c => max 0 (j-c)

def Units (x : Matrix) : Prop :=
  ∀ j c, x j c ≤ x (j+1) c ∧ x (j+1) c ≤ x j c+1
variable {l s t i : ℤ} {x y : Matrix}

theorem active.next (h : active l s i) (hl : 1 < l) : ¬ active l s (i+1) := by
  unfold active at *
  have a := Int.emod_add_mul_ediv (i-s) l
  have b := Int.emod_add_mul_ediv (i+1-s) l
  intro e
  have q : l*((i+1-s)/l - (i-s)/l)=1 := by rw [Int.mul_sub];omega
  by_cases c : (i+1-s)/l ≤ (i-s)/l
  · have p := Int.mul_le_mul_of_nonneg_left
      (show (i+1-s)/l - (i-s)/l ≤ 0 by omega) (show 0 ≤ l by omega)
    rw [Int.mul_zero] at p
    omega
  · have p := Int.mul_le_mul_of_nonneg_left
      (show 1 ≤ (i+1-s)/l - (i-s)/l by omega) (show 0 ≤ l by omega)
    rw [Int.mul_one] at p
    omega

theorem active.prev (h : active l s i) (hl : 1 < l) : ¬active l s (i-1) := by
  intro e
  have a := e.next hl
  rw [Int.sub_add_cancel] at a
  exact a h

theorem active.period (l s i : ℤ) : active l s (i+l) ↔ active l s i := by
  unfold active
  rw [show i+l-s=i-s+l by omega,Int.add_emod_right]

theorem Sheet.units (h : Sheet l x) : Units x := by
  intro j c
  have a := h.rise c j (j+1) (by omega)
  omega

theorem origin_units : Units origin := by
  intro j c
  unfold origin
  omega

theorem origin_step (l s : ℤ) : rightStep l s origin = grow l s origin := by
  funext j c
  unfold rightStep grow origin
  by_cases h : j=c
  · subst j
    split <;> omega
  · split <;> split <;> omega

theorem Units.grow_up (h : Units x) (l s : ℤ) : Below x (grow l s x) := by
  intro j c
  have p := h j c
  have q := h (j-1) c
  rw [Int.sub_add_cancel] at q
  unfold grow
  split <;> omega

theorem Units.shrink_down (h : Units x) (l s : ℤ) : Below (shrink l s x) x := by
  intro j c
  have p := h j c
  have q := h (j-1) c
  rw [Int.sub_add_cancel] at q
  unfold shrink
  split <;> omega

theorem grow_again (x : Matrix) (s : ℤ) (hl : 1 < l) : grow l s (grow l s x) = grow l s x := by
  funext j c
  by_cases a : active l s j
  · simp only [grow,if_pos a,if_neg (a.next hl),if_neg (a.prev hl)]
  · simp only [grow,if_neg a]

theorem shrink_again (x : Matrix) (s : ℤ) (hl : 1 < l) :
    shrink l s (shrink l s x) = shrink l s x := by
  funext j c
  by_cases a : active l s j
  · simp only [shrink,if_pos a,if_neg (a.next hl),if_neg (a.prev hl)]
  · simp only [shrink,if_neg a]

theorem right_mono (h : Below x y) (l t : ℤ) : Below (rightStep l t x) (rightStep l t y) := by
  intro j c
  have a := h j (c-1)
  have b := h j (c+1)
  have d := h j c
  unfold rightStep
  split <;> omega

theorem grow_mono (h : Below x y) (l s : ℤ) : Below (grow l s x) (grow l s y) := by
  intro j c
  have a := h (j-1) c
  have b := h (j+1) c
  have d := h j c
  unfold grow
  split <;> omega

theorem Units.right (h : Units x) (l t : ℤ) : Units (rightStep l t x) := by
  intro j c
  have a := h j (c-1)
  have b := h j (c+1)
  have d := h j c
  unfold rightStep
  split <;> omega

theorem Units.with_grow (h : Units x) (s : ℤ) (hl : 1 < l) : Units (grow l s x) := by
  intro j c
  have p := h (j-1) c
  have q := h j c
  have z := h (j+1) c
  rw [Int.sub_add_cancel] at p
  by_cases a : active l s j
  · rw [grow,if_pos a,grow,if_neg (a.next hl)]
    omega
  · unfold grow
    rw [if_neg a,Int.add_sub_cancel]
    split <;> omega

theorem Units.with_shrink (h : Units x) (s : ℤ) (hl : 1 < l) : Units (shrink l s x) := by
  intro j c
  have p := h (j-1) c
  have q := h j c
  have z := h (j+1) c
  rw [Int.sub_add_cancel] at p
  by_cases a : active l s j
  · rw [shrink,if_pos a,shrink,if_neg (a.next hl)]
    omega
  · unfold shrink
    rw [if_neg a,Int.add_sub_cancel]
    split <;> omega

theorem right_grow (l s t : ℤ) (x : Matrix) :
    rightStep l t (grow l s x) = grow l s (rightStep l t x) := by
  funext j c
  by_cases a : active l s j <;> by_cases b : active l t c <;>
    simp only [rightStep,grow,a,b,↓reduceIte]
  omega

theorem adjunction (hl : 1 < l) (hx : Units x) (hy : Units y) :
    Below (shrink l s x) y ↔ Below x (grow l s y) := by
  constructor
  · intro e j c
    by_cases a : active l s j
    · have L := e (j-1) c
      have R := e (j+1) c
      simp only [shrink,if_neg (a.prev hl)] at L
      simp only [shrink,if_neg (a.next hl)] at R
      have p := hx j c
      have q := hx (j-1) c
      rw [Int.sub_add_cancel] at q
      rw [grow,if_pos a]
      omega
    · simpa only [grow,shrink,if_neg a] using e j c
  · intro e j c
    by_cases a : active l s j
    · have L := e (j-1) c
      have R := e (j+1) c
      simp only [grow,if_neg (a.prev hl)] at L
      simp only [grow,if_neg (a.next hl)] at R
      have p := hy j c
      have q := hy (j-1) c
      rw [Int.sub_add_cancel] at q
      rw [shrink,if_pos a]
      omega
    · simpa only [grow,shrink,if_neg a] using e j c
end Superatom
