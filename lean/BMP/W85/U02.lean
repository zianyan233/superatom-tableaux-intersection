import BMP.W85.U01

namespace Superatom

def Rise (x : Matrix) (c : ℤ) : Prop :=
  ∀ j k, j ≤ k → x j c ≤ x k c ∧ x k c ≤ x j c + (k-j)

def Monge (x : Matrix) (c d : ℤ) : Prop :=
  ∀ j k, j ≤ k → x j c + x k d ≤ x j d + x k c

def Tails (x : Matrix) (c : ℤ) : Prop :=
  (∃ b, ∀ j, j ≤ b → x j c = 0) ∧ (∃ b, ∀ j, b ≤ j → x j c = j-c)

structure Sheet (l : ℤ) (x : Matrix) : Prop where
  per : Period l x
  slope : Slope x
  rise : ∀ c, Rise x c
  monge : ∀ c d, c ≤ d → Monge x c d
  ends : ∀ c, Tails x c

structure Strip (r l : ℤ) (x : Matrix) : Prop where
  seam : ∀ j, x (j+l) (r+l) = x j r
  slope : ∀ j c d, r ≤ c → c ≤ d → d ≤ r+l →
    x j d ≤ x j c ∧ x j c ≤ x j d + (d-c)
  rise : ∀ c, Window r l c → Rise x c
  monge : ∀ c d, r ≤ c → c ≤ d → d ≤ r+l → Monge x c d
  ends : ∀ c, Window r l c → Tails x c

def Below (x y : Matrix) := ∀ j c, x j c ≤ y j c
variable {x y z u v : Matrix} {r l c d : ℤ}

theorem Below.trans (xy : Below x y) (yz : Below y z) : Below x z :=
  fun j i => le_trans (xy j i) (yz j i)

theorem Below.self (x : Matrix) : Below x x := fun _ _ => le_rfl

theorem Period.travel (h : Period l x) (j c m : ℤ) :
    x (j+l*m) (c+l*m) = x j c := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.mul_add, Int.mul_one, ← Int.add_assoc, ← Int.add_assoc]
    exact (h _ _).trans ih
  | pred k ih =>
    rw [Int.mul_sub, Int.mul_one]
    have step := h (j+(l * -(k : ℤ) - l)) (c+(l * -(k : ℤ) - l))
    rw [show j+(l * -(k : ℤ) - l)+l = j+l * -(k : ℤ) by omega,
        show c+(l * -(k : ℤ) - l)+l = c+l * -(k : ℤ) by omega] at step
    exact step.symm.trans ih

theorem reducePos (r : ℤ) (hl : 0 < l) (c : ℤ) :
    ∃ d m, r ≤ d ∧ d < r+l ∧ c = d+l*m := by
  refine ⟨r+(c-r)%l, (c-r)/l, ?_⟩
  have a := Int.emod_nonneg (c-r) (by omega : l ≠ 0)
  have b := Int.emod_lt_of_pos (c-r) hl
  have s := Int.emod_add_mul_ediv (c-r) l
  omega

theorem periodicBelow (px : Period l x) (py : Period l y) (hl : 0 < l)
    (sub : ∀ j c, Window r l c → x j c ≤ y j c) : Below x y := by
  intro j c
  obtain ⟨d,m,lo,hi,rfl⟩ := reducePos r hl c
  have a := px.travel (j-l*m) d m
  have b := py.travel (j-l*m) d m
  rw [Int.sub_add_cancel] at a b
  rw [a,b]
  exact sub _ _ ⟨lo,le_of_lt hi⟩

def sew (r l : ℤ) (x : Matrix) : Matrix := fun j c =>
  let d := r+(c-r)%l
  x (j-(c-d)) d

theorem sew_period (r l : ℤ) (x : Matrix) : Period l (sew r l x) := by
  intro j c
  dsimp only [sew]
  rw [show c+l-r=c-r+l by omega, Int.add_emod_right]
  congr 1
  omega

theorem Strip.chart (s : Strip r l x) (hl : 0 < l) (j c : ℤ) (hc : Window r l c) :
    sew r l x j c = x j c := by
  have core (b i : ℤ) (lo : r ≤ i) (hi : i < r+l) : sew r l x b i = x b i := by
    have eq : (i-r)%l = i-r := Int.emod_eq_of_lt (by omega) (by omega)
    simp [sew,eq,show r+(i-r)=i by omega]
  rcases lt_or_eq_of_le hc.2 with h|h
  · exact core _ _ hc.1 h
  · subst c
    have eq := sew_period r l x (j-l) r
    have eq' := s.seam (j-l)
    rw [Int.sub_add_cancel] at eq eq'
    rw [eq,eq',core _ r le_rfl (by omega)]

theorem local_to_global (one : ∀ c, (∀ j, x j (c+1) ≤ x j c ∧ x j c ≤ x j (c+1)+1)
      ∧ Monge x c (c+1)) (c d : ℤ) (le : c ≤ d) :
    (∀ j, x j d ≤ x j c ∧ x j c ≤ x j d + (d-c)) ∧ Monge x c d := by
  obtain ⟨k,rfl⟩ := Int.le.dest le
  try clear le
  induction k with
  | zero =>
    simp only [Int.natCast_zero,Int.add_zero]
    exact ⟨fun _ => ⟨le_rfl,by omega⟩,fun _ _ _ => le_rfl⟩
  | succ k ih =>
    rw [Int.natCast_succ, ← Int.add_assoc]
    have a := one (c+k)
    constructor
    · intro j
      have b := ih.1 j
      have e := a.1 j
      omega
    · intro j t jt
      have b := ih.2 j t jt
      have e := a.2 j t jt
      omega

theorem Strip.complete (s : Strip r l x) (hl : 0 < l) : Sheet l (sew r l x) := by
  let u := sew r l x
  have hp : Period l u := sew_period r l x
  have move (b k j : ℤ) (h : Window r l b) : u j (b+l*k)=x (j-l*k) b := by
    have hq := hp.travel (j-l*k) b k
    rw [Int.sub_add_cancel] at hq
    exact hq.trans (s.chart hl _ _ h)
  have one (c : ℤ) : (∀ j, u j (c+1) ≤ u j c ∧ u j c ≤ u j (c+1)+1)
      ∧ Monge u c (c+1) := by
    obtain ⟨b,k,lo,hi,rfl⟩ := reducePos r hl c
    have L := fun j => move b k j ⟨lo,le_of_lt hi⟩
    have R (j : ℤ) : u j (b+l*k+1)=x (j-l*k) (b+1) := by
      rw [show b+l*k+1=b+1+l*k by omega]
      exact move _ _ _ ⟨by omega,by omega⟩
    constructor
    · intro j
      rw [R,L]
      have a := s.slope (j-l*k) b (b+1) lo (by omega) (by omega)
      omega
    · intro j t jt
      rw [L,R,R,L]
      exact s.monge b (b+1) lo (by omega) (by omega) _ _ (by omega)
  refine ⟨hp,fun j c d le => (local_to_global one c d le).1 j, ?_,
    fun c d le => (local_to_global one c d le).2, ?_⟩
  · intro c j t jt
    obtain ⟨b,k,lo,hi,rfl⟩ := reducePos r hl c
    have w : Window r l b := ⟨lo,le_of_lt hi⟩
    change u j (b+l*k) ≤ u t (b+l*k) ∧ u t (b+l*k) ≤ u j (b+l*k) + (t-j)
    rw [move b k j w,move b k t w]
    have a := s.rise b w (j-l*k) (t-l*k) (by omega)
    omega
  · intro c
    obtain ⟨b,k,lo,hi,rfl⟩ := reducePos r hl c
    have w : Window r l b := ⟨lo,le_of_lt hi⟩
    obtain ⟨⟨i,low⟩,⟨t,high⟩⟩ := s.ends b w
    constructor
    · refine ⟨i+l*k, fun j hj => (move b k j w).trans (low _ (by omega))⟩
    · refine ⟨t+l*k,fun j hj => (move b k j w).trans ?_⟩
      rw [high _ (by omega)]
      omega
end Superatom
