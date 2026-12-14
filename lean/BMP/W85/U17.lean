import BMP.W85.U16

namespace Superatom.Layers
variable {l s j r : ℤ} {a b : Weight}

def transfer (l s t : ℤ) (a : Weight) : Weight := fun i =>
  a i + (if i = letter l s then t else 0) - (if i = letter l (s+1) then t else 0)

theorem left_test (l s j : ℤ) : letter l j=letter l s ↔ active l s j := by
  rw [letter,letter,Int.emod_eq_emod_iff_emod_sub_eq_zero,
    show j-1-(s-1)=j-s by omega]
  exact Iff.rfl

theorem right_test (l s j : ℤ) : letter l j=letter l (s+1) ↔ active l s (j-1) := by
  rw [left_test]
  unfold active
  rw [show j-(s+1)=j-1-s by omega]

theorem depth_transfer (hl : 1 < l) (a : Weight) (s j : ℤ) :
    depth l (transfer l s (-(net l s a)) a) j =
      if active l s j then depth l a (j+1)
      else if active l s (j-1) then depth l a (j-1) else depth l a j := by
  change (transfer _ _ _ _ (letter l j)-(j-1)/l) = _
  simp only [transfer,left_test l s j,right_test l s j]
  by_cases p : active l s j
  · rw [if_pos p,if_neg (p.prev hl),if_pos p,←net_period (by omega) a p,net]
    unfold depth
    omega
  rw [if_neg p,if_neg p]
  by_cases v : active l s (j-1)
  · rw [if_pos v,if_pos v,←net_period (by omega) a v,net,Int.sub_add_cancel]
    unfold depth
    omega
  rw [if_neg v,if_neg v,depth]
  omega

theorem turn_step (hl : 1<l) (hn : NN a) (r s j : ℤ) :
    (turn l s (flag l r a)).col j =
      (turn l s (flag l r a)).col (j-1) + tick l (transfer l s (-(net l s a)) a) j := by
  have pos : 0<l := by omega
  have t := column_step pos hn j
  have u := column_step pos hn (j-1)
  have v := column_step pos hn (j+1)
  rw [Int.add_sub_cancel] at v
  by_cases p : active l s j
  · simp only [turn,flag,tick,depth_transfer hl,if_pos p,if_neg (p.prev hl)]
    unfold tick at v
    omega
  by_cases q : active l s (j-1)
  · simp only [turn,flag,tick,depth_transfer hl,if_neg p,if_pos q,Int.sub_add_cancel]
    unfold tick at u
    omega
  simp only [turn,flag,tick,depth_transfer hl,if_neg p,if_neg q]
  exact t

theorem flag_turn (hl : 1<l) (ha : NN a) (hb : NN b)
    (eq : b=transfer l s (-(net l s a)) a) (r : ℤ) :
    turn l s (flag l r a)=flag l r b := by
  have base (j : ℤ) (hj : j<0) :
      (turn l s (flag l r a)).col j = column l b j := by
    simp only [turn,flag,column_zero l a (by omega : j-1≤0),
      column_zero l a (by omega : j+1≤0),column_zero l a (by omega : j≤0),
      column_zero l b (by omega : j≤0)]
    split <;> omega
  have later (i : ℕ) :
      (turn l s (flag l r a)).col ((i:ℤ)-1)=column l b ((i:ℤ)-1) := by
    induction i with
    | zero => exact base _ (by omega)
    | succ i ih =>
      rw [Int.natCast_succ,Int.add_sub_cancel,turn_step hl ha,column_step (by omega) hb,
        ih,←eq]
  have e : (turn l s (flag l r a)).col=column l b := by
    funext j
    by_cases lo : j<0
    · exact base j lo
    have w := later (j+1).toNat
    rw [show ((j+1).toNat:ℤ)-1=j by omega] at w
    exact w
  exact congrArg (Direction.mk r) e

theorem transfer_net (hl : 1<l) (s t : ℤ) (a : Weight) :
    net l s (transfer l s t a)=net l s a+2*t := by
  have own : active l s s := by simp [active]
  simp only [net,depth,transfer,right_test l s s,
    left_test l s (s+1),if_true,
    if_neg (own.next hl),if_neg (own.prev hl),Int.add_sub_cancel]
  omega

theorem flag_flat (hl : 1<l) (hn : NN a) (z : net l s a=0) (r : ℤ) :
    turn l s (flag l r a)=flag l r a := by
  apply flag_turn hl hn hn
  funext j
  simp [transfer,z]
end Superatom.Layers
