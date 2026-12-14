import BMP.W85.U04

namespace Superatom
variable {l r s : ℤ} {x y : Matrix}

theorem rise_of_units (h : Units x) (c : ℤ) : Rise x c := by
  intro j k le
  obtain ⟨n,rfl⟩ := Int.le.dest le
  try clear le
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.natCast_succ, ← Int.add_assoc]
    have a := h (j+n) c
    omega

theorem monge_of_one {c d : ℤ} (h : ∀ j, x j c + x (j+1) d ≤ x j d + x (j+1) c) :
    Monge x c d := by
  intro j k le
  obtain ⟨n,rfl⟩ := Int.le.dest le
  try clear le
  induction n with
  | zero => simp only [Int.natCast_zero,Int.add_zero];omega
  | succ n ih =>
    rw [Int.natCast_succ, ← Int.add_assoc]
    have a := h (j+n)
    omega

theorem Sheet.grow (hx : Sheet l x) (hl : 1 < l) (s : ℤ) : Sheet l (grow l s x) := by
  constructor
  · intro j c
    by_cases p : active l s j
    · unfold Superatom.grow
      rw [if_pos p,if_pos ((active.period _ _ _).mpr p),show j+l-1=j-1+l by omega,
        show j+l+1=j+1+l by omega,hx.per,hx.per]
    · unfold Superatom.grow
      rw [if_neg p,if_neg (fun e => p ((active.period _ _ _).mp e)),hx.per]
  · intro j c d cd
    have L := hx.slope (j-1) c d cd
    have R := hx.slope (j+1) c d cd
    have T := hx.slope j c d cd
    unfold Superatom.grow
    split <;> omega
  · exact rise_of_units (hx.units.with_grow s hl)
  · intro c d cd
    apply monge_of_one
    intro j
    by_cases a : active l s j
    · have e := hx.monge c d cd (j-1) (j+1) (by omega)
      unfold Superatom.grow
      simp only [if_pos a,if_neg (a.next hl)]
      omega
    · by_cases b : active l s (j+1)
      · have e := hx.monge c d cd j (j+1+1) (by omega)
        unfold Superatom.grow
        simp only [if_neg a,if_pos b,Int.add_sub_cancel]
        omega
      · simpa only [Superatom.grow,if_neg a,if_neg b] using hx.monge c d cd j (j+1) (by omega)
  · intro c
    obtain ⟨⟨a,low⟩,⟨b,high⟩⟩ := hx.ends c
    constructor
    · refine ⟨a-1,fun j hj => ?_⟩
      unfold Superatom.grow
      rw [low (j-1) (by omega), low (j+1) (by omega), low j (by omega)]
      split <;> omega
    · refine ⟨b+1,fun j hj => ?_⟩
      unfold Superatom.grow
      rw [high (j-1) (by omega), high (j+1) (by omega), high j (by omega)]
      split <;> omega

theorem Sheet.shrink (hx : Sheet l x) (hl : 1 < l) (s : ℤ) : Sheet l (shrink l s x) := by
  constructor
  · intro j c
    by_cases p : active l s j
    · unfold Superatom.shrink
      rw [if_pos p,if_pos ((active.period _ _ _).mpr p),show j+l-1=j-1+l by omega,
        show j+l+1=j+1+l by omega,hx.per,hx.per]
    · unfold Superatom.shrink
      rw [if_neg p,if_neg (fun e => p ((active.period _ _ _).mp e)),hx.per]
  · intro j c d cd
    have L := hx.slope (j-1) c d cd
    have R := hx.slope (j+1) c d cd
    have T := hx.slope j c d cd
    unfold Superatom.shrink
    split <;> omega
  · exact rise_of_units (hx.units.with_shrink s hl)
  · intro c d cd
    apply monge_of_one
    intro j
    by_cases a : active l s j
    · have e := hx.monge c d cd (j-1) (j+1) (by omega)
      unfold Superatom.shrink
      simp only [if_pos a,if_neg (a.next hl)]
      omega
    · by_cases b : active l s (j+1)
      · have e := hx.monge c d cd j (j+1+1) (by omega)
        unfold Superatom.shrink
        simp only [if_neg a,if_pos b,Int.add_sub_cancel]
        omega
      · simpa only [Superatom.shrink,if_neg a,if_neg b] using hx.monge c d cd j (j+1) (by omega)
  · intro c
    obtain ⟨⟨a,low⟩,⟨b,high⟩⟩ := hx.ends c
    constructor
    · refine ⟨a-1,fun j hj => ?_⟩
      unfold Superatom.shrink
      rw [low (j-1) (by omega), low (j+1) (by omega), low j (by omega)]
      split <;> omega
    · refine ⟨b+1,fun j hj => ?_⟩
      unfold Superatom.shrink
      rw [high (j-1) (by omega), high (j+1) (by omega), high j (by omega)]
      split <;> omega

def dual (x : Matrix) : Matrix := fun j c => x c j+j-c

theorem Sheet.dual_sheet (hx : Sheet l x) (hl : 0 < l) : Sheet l (dual x) := by
  constructor
  · intro j c
    unfold dual
    rw [hx.per]
    omega
  · intro j c d cd
    have e := hx.rise j c d cd
    unfold dual
    omega
  · intro c j k jk
    have e := hx.slope c j k jk
    unfold dual
    omega
  · intro c d cd j k jk
    have e := hx.monge j k jk c d cd
    unfold dual
    omega
  · intro c
    obtain ⟨⟨b,z⟩,⟨a,t⟩⟩ := hx.extremes hl c
    constructor
    · refine ⟨a,fun j hj => ?_⟩
      have d := hx.slope c j a hj
      have e := hx.floor c j
      unfold dual
      omega
    · refine ⟨b,fun j hj => ?_⟩
      have d := hx.slope c b j hj
      have e := hx.floor c j
      unfold dual
      omega

theorem right_dual (l s : ℤ) (x : Matrix) : rightStep l s x = dual (grow l s (dual x)) := by
  funext j c
  simp only [rightStep,dual,grow]
  split <;> omega

theorem Sheet.right (hx : Sheet l x) (hl : 1 < l) (s : ℤ) : Sheet l (rightStep l s x) := by
  rw [right_dual]
  have pos : 0 < l := by omega
  exact ((hx.dual_sheet pos).grow hl s).dual_sheet pos

theorem Sheet.origin (_hl : 0 < l) : Sheet l Superatom.origin := by
  constructor
  · intro j c
    unfold Superatom.origin
    omega
  · intro j c d cd
    unfold Superatom.origin
    omega
  · exact rise_of_units origin_units
  · intro c d cd j k jk
    unfold Superatom.origin
    omega
  · intro c
    refine ⟨⟨c,fun j hj => ?_⟩,⟨c,fun j hj => ?_⟩⟩ <;> unfold Superatom.origin <;> omega
end Superatom
