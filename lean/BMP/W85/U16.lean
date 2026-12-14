import BMP.W85.U15

namespace Superatom.Layers

abbrev Weight := ℤ → ℤ

def NN (a : Weight) : Prop := ∀ i, 0 ≤ a i

def letter (l j : ℤ) := (j-1)%l

def depth (l : ℤ) (a : Weight) (j : ℤ) := a (letter l j) - (j-1)/l

def net (l s : ℤ) (a : Weight) := depth l a s - depth l a (s+1)

def tick (l : ℤ) (a : Weight) (j : ℤ) : ℤ := if depth l a j ≤ 0 then 1 else 0

def clockSum (l : ℤ) (a : Weight) : ℕ → ℤ
  | 0 => 0
  | n+1 => clockSum l a n + tick l a ((n:ℤ)+1)

def column (l : ℤ) (a : Weight) (j : ℤ) := clockSum l a j.toNat

def flag (l r : ℤ) (a : Weight) : Direction := ⟨r,column l a⟩
variable {l s j r : ℤ} {a b : Weight}

theorem tick_nonpos (hl : 0<l) (hn : NN a) (hj : j≤0) : tick l a j=0 := by
  have e : (j-1)/l<0 := (Int.ediv_lt_iff_lt_mul hl).mpr (by rw [Int.zero_mul];omega)
  have f := hn (letter l j)
  exact if_neg (show ¬depth l a j ≤ 0 by unfold depth;omega)

theorem column_zero (l : ℤ) (a : Weight) (hj : j ≤ 0) : column l a j=0 := by
  rw [column,show j.toNat=0 by omega,clockSum]

theorem column_step (hl : 0<l) (hn : NN a) (j : ℤ) :
    column l a j=column l a (j-1) + tick l a j := by
  by_cases hj : j≤0
  · rw [column_zero l a hj,column_zero l a (by omega : j-1≤0),
      tick_nonpos hl hn hj,Int.zero_add]
  rw [column,column,show j.toNat=(j-1).toNat+1 by omega,clockSum,
    show (((j-1).toNat):ℤ)+1=j by omega]

theorem depth_shift (hl : 0<l) (a : Weight) (i m : ℤ) :
    depth l a (i+l*m)=depth l a i-m := by
  simp only [depth,letter,show i+l*m-1=i-1+l*m by omega,Int.add_mul_emod_self_left,
    Int.add_mul_ediv_left _ _ (by omega : l≠0)]
  omega

theorem net_period (hl : 0<l) (a : Weight) (h : active l s j) :
    net l j a=net l s a := by
  have own : active l s s := by simp [active]
  obtain ⟨m,rfl⟩ := own.difference h
  rw [net,net,show s+l*m+1=s+1+l*m by omega,depth_shift hl,depth_shift hl]
  omega

theorem net_formula (hl : 0<l) (s : ℤ) (a : Weight) :
    net l s a = a ((s-1)%l) - a (s%l) + (if s%l=0 then 1 else 0) := by
  have lo := Int.emod_nonneg s (by omega : l≠0)
  have hi := Int.emod_lt_of_pos s hl
  have t := Int.emod_add_mul_ediv s l
  have u : (s-1)/l = (s%l-1)/l + s/l := by
    rw [← Int.add_mul_ediv_left _ _ (by omega : l≠0),show s%l-1+l*(s/l)=s-1 by omega]
  simp only [net,depth,letter,Int.add_sub_cancel]
  split
  next e =>
    rw [Int.ediv_eq_neg_one_of_neg_of_le (show s%l-1<0 by omega) (by omega)] at u
    omega
  next =>
    rw [Int.ediv_eq_zero_of_lt (by omega : 0≤s%l-1) (by omega : s%l-1<l)] at u
    omega

theorem hasSigns (hl : 0<l) (hn : NN a) (r s : ℤ) :
    (Positive l s (flag l r a) ↔ 0<net l s a) ∧
    (Negative l s (flag l r a) ↔ net l s a<0) := by
  have jumps (j : ℤ) : column l a (j+1)=column l a j + tick l a (j+1) := by
    simpa only [Int.add_sub_cancel] using column_step hl hn (j+1)
  have shifted (m : ℤ) :
      active l s (s+l*m) ∧ depth l a (s+l*m) = depth l a s-m ∧
        depth l a (s+l*m+1) = depth l a (s+1)-m := by
    refine ⟨?_,depth_shift hl _ _ _,?_⟩
    · rw [active,show s+l*m-s=l*m by omega,Int.mul_emod_right]
    · rw [show s+l*m+1=s+1+l*m by omega,depth_shift hl]
  constructor
  · constructor
    · rintro ⟨j,p,u,v⟩
      have t := net_period hl a p
      simp only [flag] at u v
      rw [← t,net]
      have e := column_step hl hn j
      have f := jumps j
      unfold tick at e f
      split at e <;> split at f <;> omega
    · intro w
      let j := s+l*depth l a (s+1)
      have p : active l s j ∧ 0<depth l a j ∧ depth l a (j+1)=0 := by
        obtain ⟨z,e,f⟩ := shifted (depth l a (s+1))
        unfold j
        unfold net at w
        exact ⟨z,by omega,by omega⟩
      exact ⟨j,p.1,by simp only [flag,column_step hl hn j,tick,if_neg p.2.1.not_ge,Int.add_zero],
        by simp only [flag,jumps j,tick,if_pos p.2.2.le]⟩
  · constructor
    · rintro ⟨j,p,u,v⟩
      have t := net_period hl a p
      simp only [flag] at u v
      rw [← t,net]
      have e := column_step hl hn j
      have f := jumps j
      unfold tick at e f
      split at e <;> split at f <;> omega
    · intro w
      let j := s+l*depth l a s
      have p : active l s j ∧ depth l a j=0 ∧ 0<depth l a (j+1) := by
        obtain ⟨z,e,f⟩ := shifted (depth l a s)
        unfold j
        unfold net at w
        exact ⟨z,by omega,by omega⟩
      exact ⟨j,p.1,by simp only [flag,column_step hl hn j,tick,if_pos p.2.1.le],
        by simp only [flag,jumps j,tick,if_neg p.2.2.not_ge,Int.add_zero]⟩
end Superatom.Layers
