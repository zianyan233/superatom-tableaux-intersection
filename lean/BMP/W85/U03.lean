import BMP.W85.U02

namespace Superatom

def indicator (w : ℤ → ℤ) (j c : ℤ) : ℤ := if w (c+1) ≤ j then 1 else 0

def count (w : ℤ → ℤ) (j c : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => count w j c n + indicator w j (c+n)

def Actual (w : ℤ → ℤ) (x : Matrix) : Prop :=
  ∀ j c, ∃ b : ℕ, ∀ n : ℕ, b ≤ n → count w j c n = x j c

def Hits (w : ℤ → ℤ) (x : Matrix) : Prop :=
  ∀ j c, x j c = x j (c+1) + indicator w j c

structure Realized (l : ℤ) (x : Matrix) (w : ℤ → ℤ) : Prop where
  perm : Function.Bijective w
  shift : ∀ i, w (i+l) = w i+l
  counts : Actual w x
  normalized : ∀ c, Tails x c
variable {l j c d : ℤ} {x : Matrix} {w : ℤ → ℤ}

theorem Sheet.floor (s : Sheet l x) (j c : ℤ) : 0 ≤ x j c ∧ j-c ≤ x j c := by
  obtain ⟨⟨a,low⟩,⟨b,high⟩⟩ := s.ends c
  have q := low (min a j) (by omega)
  have p := high (max b j) (by omega)
  have u := s.rise c (min a j) j (by omega)
  have v := s.rise c j (max b j) (by omega)
  omega

theorem Sheet.extremes (s : Sheet l x) (hl : 0 < l) (j : ℤ) :
    (∃ c, x j c=0) ∧ ∃ d, x j d=j-d := by
  obtain ⟨⟨a,low⟩,⟨b,high⟩⟩ := s.ends 0
  constructor
  · let m := max 0 (j-a)
    have p := Int.mul_le_mul_of_nonneg_right (show 1 ≤ l by omega) (show 0 ≤ m by unfold m;omega)
    rw [Int.one_mul] at p
    have q := s.per.travel (j-l*m) 0 m
    rw [Int.sub_add_cancel] at q
    exact ⟨0+l*m,q.trans (low _ (by unfold m at *; omega))⟩
  · let m := max 0 (b-j)
    have p := Int.mul_le_mul_of_nonneg_right (show 1 ≤ l by omega) (show 0 ≤ m by unfold m;omega)
    rw [Int.one_mul] at p
    have q := s.per.travel (j-l*(-m)) 0 (-m)
    rw [Int.sub_add_cancel,Int.mul_neg] at q
    refine ⟨0 + -(l*m),q.trans ?_⟩
    rw [high _ (by unfold m at *; omega)]
    omega

theorem Sheet.realizes (s : Sheet l x) :
    ∃ w, Hits w x := by
  have step (c : ℤ) : ∃ t : ℤ, ∀ j, x j c = x j (c+1)+(if t ≤ j then 1 else 0) := by
    obtain ⟨a,lo⟩ := (s.ends c).1
    obtain ⟨b,hi⟩ := (s.ends c).2
    obtain ⟨e,hi'⟩ := (s.ends (c+1)).2
    have low (i : ℤ) (h : x i (c+1)<x i c) : a ≤ i := by
      by_contra ng
      have t := lo i (by omega)
      have f := s.floor i (c+1)
      omega
    have top : x (max b e) (c+1) < x (max b e) c := by
      rw [hi' _ (by omega),hi _ (by omega)]
      omega
    obtain ⟨t,drop,first⟩ := Int.exists_least_of_bdd
      (P:=fun i => x i (c+1)<x i c) ⟨a,low⟩ ⟨_,top⟩
    refine ⟨t,fun j => ?_⟩
    have bnd := s.slope j c (c+1) (by omega)
    split
    next le =>
      have inc := s.monge c (c+1) (by omega) t j le
      omega
    next ng =>
      have no : ¬ x j (c+1)<x j c := fun z => ng (first j z)
      omega
  let w := fun i : ℤ => (step (i-1)).choose
  refine ⟨w,fun j c => ?_⟩
  unfold indicator w
  rw [Int.add_sub_cancel]
  exact (step c).choose_spec j

theorem Hits.spot (h : Hits w x) (s : Sheet l x) (i : ℤ) (e : w i=j) :
    x j (i-1)=x (j-1) (i-1)+1 ∧ x j i=x (j-1) i := by
  have a := h j (i-1)
  have b := h (j-1) (i-1)
  unfold indicator at a b
  rw [Int.sub_add_cancel,e,if_pos le_rfl] at a
  rw [Int.sub_add_cancel,e,if_neg (by omega)] at b
  have u := s.rise i (j-1) j (by omega)
  have v := s.rise (i-1) (j-1) j (by omega)
  omega

theorem Hits.bij (h : Hits w x) (s : Sheet l x) (hl : 0 < l) :
    Function.Bijective w := by
  constructor
  · intro a b e
    have p := h.spot s a e
    have q := h.spot s b rfl
    rcases lt_trichotomy a b with l'|l'|l'
    · have eq := s.monge a (b-1) (by omega) (w b-1) (w b) (by omega)
      omega
    · exact l'
    · have eq := s.monge b (a-1) (by omega) (w b-1) (w b) (by omega)
      omega
  · intro j
    obtain ⟨u,hu⟩ := (s.extremes hl j).1
    obtain ⟨v,hv⟩ := (s.extremes hl (j-1)).2
    have low (i : ℤ) (e : x j i=x (j-1) i) : v ≤ i := by
      by_contra ng
      have cross := s.monge i v (by omega) (j-1) j (by omega)
      have bnd := s.floor j v
      omega
    have up : x j u=x (j-1) u := by
      have p := s.rise u (j-1) j (by omega)
      have q := s.floor (j-1) u
      omega
    obtain ⟨i,hi,early⟩ := Int.exists_least_of_bdd
      (P:=fun i => x j i=x (j-1) i) ⟨v,low⟩ ⟨u,up⟩
    have ne : x j (i-1) ≠ x (j-1) (i-1) := fun e => by have := early _ e;omega
    have a := h j (i-1)
    have b := h (j-1) (i-1)
    unfold indicator at a b
    rw [Int.sub_add_cancel] at a b
    refine ⟨i,?_⟩
    split at a <;> split at b <;> omega

theorem Hits.periodic (h : Hits w x) (s : Sheet l x) (i : ℤ) : w (i+l)=w i+l := by
  have dif (b : ℤ) : (w (i+l) ≤ b+l) ↔ w i ≤ b := by
    have L := h (b+l) (i-1+l)
    have R := h b (i-1)
    unfold indicator at L R
    rw [Int.sub_add_cancel] at R
    rw [show i-1+l+1=i+l by omega,s.per b (i-1),s.per b i] at L
    split at L <;> split at R <;> omega
  have a := dif (w i)
  have b := dif (w (i+l)-l)
  omega

theorem Hits.telescopes (h : Hits w x) (j c : ℤ) (k : ℕ) :
    count w j c k = x j c - x j (c+k) := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [count,ih,Int.natCast_succ,← Int.add_assoc]
    have e := h j (c+k)
    omega

theorem Hits.actual (h : Hits w x) (s : Sheet l x) (hl : 0 < l) : Actual w x := by
  intro j c
  obtain ⟨d,hd⟩ := (s.extremes hl j).1
  refine ⟨(d-c).toNat,fun k hk => ?_⟩
  have a := (s.slope j d (c+k) (by omega)).1
  have b := (s.floor j (c+k)).1
  rw [h.telescopes]
  omega

theorem Sheet.realized (s : Sheet l x) (hl : 0 < l) : ∃ w, Realized l x w := by
  obtain ⟨w,h⟩ := s.realizes
  exact ⟨w,h.bij s hl,h.periodic s,h.actual s hl,s.ends⟩
end Superatom
