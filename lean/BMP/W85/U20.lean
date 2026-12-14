import BMP.W85.U19

namespace Superatom.Triangle

structure Point where
  cut : ℤ
  den : ℤ

def plus (A B : Point) : Point := ⟨A.cut+B.cut,A.den+B.den⟩

def stretch (A : Point) (t : ℕ) : Point := ⟨A.cut*t,A.den*t⟩

def mix (A B : Point) (x y : ℕ) := plus (stretch A x) (stretch B y)

def det (A B : Point) := A.den*B.cut-A.cut*B.den

def Valid (w : ℤ) (A : Point) : Prop :=
  0<A.den ∧ 0≤A.cut ∧ A.cut≤w*A.den

structure Law (F : Point → ℤ) (w r : ℤ) : Prop where
  homogeneous : ∀ {A}, Valid w A → ∀ t : ℕ, 0<t → F (stretch A t) = F A*t
  neighbour : ∀ {A B}, Valid w A → Valid w B → det A B=1 →
    0 ≤ A.den*F B-B.den*F A ∧ A.den*F B-B.den*F A ≤ r

def Fine (r D : ℤ) := ∀ d : ℤ, 0<d → d≤r → d ∣ D
variable {A B L R : Point} {w r j D : ℤ} {F : Point → ℤ} {x y z t : ℕ}

theorem Valid.plus_ok (a : Valid w A) (b : Valid w B) : Valid w (plus A B) := by
  unfold Valid at a b
  simp only [Valid,plus,Int.mul_add]
  omega

theorem det_left (A B : Point) : det A (plus A B) = det A B := by
  simp only [det,plus,Int.mul_add,Int.mul_comm A.cut A.den]
  omega

theorem det_right (A B : Point) : det (plus A B) B = det A B := by
  simp only [det,plus,Int.add_mul,Int.mul_comm B.cut B.den]
  omega

theorem Law.mediant (law : Law F w r) (a : Valid w A) (b : Valid w B)
    (one : det A B = 1) (big : r<A.den+B.den) :
    F (plus A B) = F A + F B := by
  have p := law.neighbour a (a.plus_ok b) ((det_left A B).trans one)
  have q := law.neighbour (a.plus_ok b) b ((det_right A B).trans one)
  let k := F (plus A B) - F A - F B
  have h : (A.den+B.den)*k =
      (A.den*F (plus A B)-(A.den+B.den)*F A) -
      ((A.den+B.den)*F B-B.den*F (plus A B)) := by
    simp only [k,Int.mul_sub,Int.add_mul]
    omega
  change 0 ≤ A.den*F (plus A B)-(A.den+B.den)*F A ∧
      A.den*F (plus A B)-(A.den+B.den)*F A ≤ r at p
  change 0 ≤ (A.den+B.den)*F B-B.den*F (plus A B) ∧
      (A.den+B.den)*F B-B.den*F (plus A B) ≤ r at q
  have lo : 0≤A.den+B.den := by omega
  by_cases lt : 1≤k
  · have v := Int.mul_le_mul_of_nonneg_left lt lo
    rw [Int.mul_one] at v
    omega
  by_cases neg : k≤ -1
  · have v := Int.mul_le_mul_of_nonneg_left neg lo
    rw [Int.mul_neg,Int.mul_one] at v
    omega
  unfold k at lt neg
  omega

theorem mix_left (A B : Point) (ge : y≤x) : mix A (plus A B) (x-y) y = mix A B x y := by
  simp only [mix,plus,stretch,Int.natCast_sub ge,Int.mul_sub,Int.add_mul]
  congr 1 <;> omega

theorem mix_right (A B : Point) (ge : x≤y) : mix (plus A B) B x (y-x) = mix A B x y := by
  simp only [mix,plus,stretch,Int.natCast_sub ge,Int.mul_sub,Int.add_mul]
  congr 1 <;> omega

theorem Law.cone (law : Law F w r) (a : Valid w A) (b : Valid w B)
    (one : det A B = 1) (big : r<A.den+B.den) (pos : 0<x+y) :
    F (mix A B x y) = F A*x+F B*y := by
  suffices aux : ∀ m : ℕ, x+y<m → F (mix A B x y) = F A*x+F B*y by
    exact aux (x+y+1) (by omega)
  intro m
  induction m generalizing A B x y with
  | zero => intro h; omega
  | succ m ih =>
    intro h
    by_cases zx : x=0
    · subst x
      have q := law.homogeneous b y (by omega)
      simpa only [mix,plus,stretch,Int.natCast_zero,Int.mul_zero,Int.zero_add] using q
    by_cases zy : y=0
    · subst y
      have q := law.homogeneous a x (by omega)
      simpa only [mix,plus,stretch,Int.natCast_zero,Int.mul_zero,Int.add_zero] using q
    have med := law.mediant a b one big
    have ap := a.1
    have bp := b.1
    rcases le_total y x with ge|ge
    · have q := ih (x:=x-y) (y:=y) a (a.plus_ok b) ((det_left A B).trans one)
        (by simp only [plus];omega) (by omega) (by omega)
      rw [mix_left A B ge,med,Int.natCast_sub ge,Int.mul_sub,Int.add_mul] at q
      omega
    have q := ih (x:=x) (y:=y-x) (a.plus_ok b) b ((det_right A B).trans one)
      (by simp only [plus];omega) (by omega) (by omega)
    rw [mix_right A B ge,med,Int.natCast_sub ge,Int.mul_sub,Int.add_mul] at q
    omega
end Superatom.Triangle

namespace Superatom.Triangle
variable {A B L R : Point} {w r j D : ℤ} {F : Point → ℤ} {x y z t : ℕ}

theorem axis (A B : Point) (one : det A B=1) (x y : ℕ) :
    det (mix A B x y) (plus A B) = (x:ℤ)-y := by
  have h : det (mix A B x y) (plus A B) = det A B*((x:ℤ)-y) := by
    simp only [det,mix,stretch,plus,Int.mul_add,Int.add_mul,Int.sub_mul,Int.mul_sub,
      Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
    omega
  rw [h,one,Int.one_mul]

theorem no_crossing (a : Valid w A) (b : Valid w B) (one : det A B=1)
    (grid : Fine r D) (small : A.den+B.den≤r)
    (left : mix A B x y = ⟨j,D⟩) (right : mix A B z t = ⟨j+1,D⟩) :
    (y≤x ∧ t≤z) ∨ (x≤y ∧ z≤t) := by
  have ap := a.1
  have bp := b.1
  have L := axis A B one x y
  have R := axis A B one z t
  rw [left] at L
  rw [right] at R
  obtain ⟨k,hk⟩ := grid (A.den+B.den) (by omega) small
  let m := k*(A.cut+B.cut)-j
  have link : (x:ℤ)-y = (A.den+B.den)*m ∧
      (z:ℤ)-t = (A.den+B.den)*m-(A.den+B.den) := by
    simp only [det,plus,hk,m,Int.mul_sub,Int.add_mul,Int.mul_add,
      Int.mul_left_comm,Int.mul_comm] at L R ⊢
    omega
  by_cases pos : 1≤m
  · have u := Int.mul_le_mul_of_nonneg_left pos (show 0≤A.den+B.den by omega)
    rw [Int.mul_one] at u
    omega
  have u := Int.mul_le_mul_of_nonneg_left (show m≤0 by omega) (show 0≤A.den+B.den by omega)
  rw [Int.mul_zero] at u
  omega

def Collar (w r j D : ℤ) : Prop := ∃ A B : Point, Valid w A ∧ Valid w B ∧
  det A B=1 ∧ r<A.den+B.den ∧
  ∃ x y z t : ℕ, mix A B x y = ⟨j,D⟩ ∧ mix A B z t = ⟨j+1,D⟩

theorem locate (a : Valid w A) (b : Valid w B) (one : det A B=1)
    (grid : Fine r D) (left : mix A B x y = ⟨j,D⟩) (right : mix A B z t = ⟨j+1,D⟩)
    (fuel : ℕ) (room : r<A.den+B.den+fuel) : Collar w r j D := by
  induction fuel generalizing A B x y z t with
  | zero =>
    exact ⟨A,B,a,b,one,by omega,x,y,z,t,left,right⟩
  | succ m ih =>
    by_cases big : r < A.den+B.den
    · exact ⟨A,B,a,b,one,big,x,y,z,t,left,right⟩
    have ap := a.1
    have bp := b.1
    obtain ⟨p,q⟩ | ⟨p,q⟩ := no_crossing a b one grid (by omega) left right
    · exact ih a (a.plus_ok b) ((det_left A B).trans one)
        ((mix_left A B p).trans left) ((mix_left A B q).trans right)
        (by simp only [plus];omega)
    exact ih (a.plus_ok b) b ((det_right A B).trans one)
      ((mix_right A B p).trans left) ((mix_right A B q).trans right)
      (by simp only [plus];omega)

theorem seed (grid : Fine r D) (hd : 0<D) (lo : 0≤j) (hi : j<w*D) :
    Collar w r j D := by
  let k := j/D
  let y := j%D
  have kp : 0≤k := Int.ediv_nonneg lo (Int.le_of_lt hd)
  have kb : k<w := (Int.ediv_lt_iff_lt_mul hd).mpr hi
  have yp : 0≤y := Int.emod_nonneg j (by omega : D≠0)
  have yb : y<D := Int.emod_lt_of_pos j hd
  have splitEq : j=k*D+y := by
    have h := Int.emod_add_mul_ediv j D
    rw [Int.mul_comm D] at h
    unfold k y
    omega
  have basis (u : ℤ) (p : 0≤u) (q : u≤D) :
      mix ⟨k,1⟩ ⟨k+1,1⟩ (D-u).toNat u.toNat = ⟨k*D+u,D⟩ := by
    simp only [mix,plus,stretch,
      show ((D-u).toNat:ℤ)=D-u by omega,show (u.toNat:ℤ)=u by omega,
      Int.add_mul,Int.mul_sub,Int.one_mul]
    congr 1 <;> omega
  have a : Valid w ⟨k,1⟩ := by simp only [Valid,Int.mul_one];omega
  have b : Valid w ⟨k+1,1⟩ := by simp only [Valid,Int.mul_one];omega
  have one : det ⟨k,1⟩ ⟨k+1,1⟩=1 := by simp only [det,Int.one_mul,Int.mul_one];omega
  have l := basis y yp (Int.le_of_lt yb)
  have u := basis (y+1) (by omega) (by omega)
  rw [←splitEq] at l
  rw [←Int.add_assoc,←splitEq] at u
  exact locate a b one grid l u r.toNat (by change r<(1:ℤ)+1+r.toNat;omega)
end Superatom.Triangle

namespace Superatom.Triangle
variable {A B L R : Point} {w r j D : ℤ} {F : Point → ℤ}
  {x y z t m u : ℕ}

theorem lin_mix (A B : Point) (x y z t m u : ℕ) :
    mix (mix A B x y) (mix A B z t) m u =
      mix A B (x*m+z*u) (y*m+t*u) := by
  simp only [mix,plus,stretch,Int.natCast_add,Int.natCast_mul,
    Int.mul_add,Int.add_mul,Int.mul_assoc]
  congr 1 <;> omega

theorem positive_mix (h : 0<(mix A B x y).den) : 0<x+y := by
  by_contra q
  simp only [show x=0 by omega,show y=0 by omega,mix,plus,stretch,
    Int.natCast_zero,Int.mul_zero] at h
  omega

theorem Law.recombine (law : Law F w r) (a : Valid w A) (b : Valid w B)
    (one : det A B=1) (big : r<A.den+B.den)
    (left : mix A B x y=L) (right : mix A B z t=R)
    (lo : 0<L.den) (hi : 0<R.den) (pos : 0<(mix L R m u).den) :
    F (mix L R m u) = F L*m+F R*u := by
  subst L
  subst R
  rw [lin_mix] at pos ⊢
  rw [law.cone a b one big (positive_mix pos),
    law.cone a b one big (positive_mix lo),law.cone a b one big (positive_mix hi)]
  simp only [Int.natCast_add,Int.natCast_mul,Int.add_mul,Int.mul_add,Int.mul_assoc]
  omega

theorem Law.segment (law : Law F w r) (grid : Fine r D) (hd : 0<D)
    (lo : 0≤j) (hi : j<w*D) (hm : 0<m) (bound : u≤m) :
    F ⟨j*m+u,D*m⟩ = F ⟨j,D⟩*((m:ℤ)-u)+F ⟨j+1,D⟩*u := by
  obtain ⟨A,B,a,b,e,g,x,y,z,t,L,R⟩ := seed grid hd lo hi
  have eq : mix ⟨j,D⟩ ⟨j+1,D⟩ (m-u) u = ⟨j*m+u,D*m⟩ := by
    simp only [mix,plus,stretch,Int.natCast_sub bound,Int.mul_sub,Int.add_mul,Int.one_mul]
    congr 1 <;> omega
  have pos : 0<(mix ⟨j,D⟩ ⟨j+1,D⟩ (m-u) u).den := by
    rw [eq]
    exact Int.mul_pos hd (by omega : 0<(m:ℤ))
  have z := law.recombine a b e g L R hd hd pos
  rw [eq,Int.natCast_sub bound] at z
  exact z
end Superatom.Triangle

namespace Superatom.Triangle

structure Slot (w r : ℕ) (F : ℕ → ℕ → ℤ) : Prop where
  zoom : ∀ N i m : ℕ, 0<N → i≤w*N → 0<m → F (N*m) (i*m) = F N i*m
  step : ∀ N i : ℕ, i<w*N → 0≤F N (i+1)-F N i ∧ F N (i+1)-F N i≤r

def RefinementRule : Prop := ∀ {w r d i m t : ℕ} {F : ℕ → ℕ → ℤ},
    Slot w r F → Fine r d → 0<d → i<w*d → 0<m → t≤m →
    F (d*m) (i*m+t) = F (d*m) (i*m)+(t:ℤ)*(F d (i+1)-F d i)

def evaluate (F : ℕ → ℕ → ℤ) (A : Point) := F A.den.toNat A.cut.toNat
variable {A : Point} {w r d i m t : ℕ} {F : ℕ → ℕ → ℤ}

theorem on_grid (a : Valid w A) :
    ∃ x N : ℕ, 0<N ∧ x≤w*N ∧ A=⟨x,N⟩ := by
  obtain ⟨p,q,e⟩ := a
  refine ⟨A.cut.toNat,A.den.toNat,by omega,?_,?_⟩
  · rw [←show (A.den.toNat:ℤ)=A.den by omega,←Int.natCast_mul] at e
    omega
  rw [show (A.den.toNat:ℤ)=A.den by omega,show (A.cut.toNat:ℤ)=A.cut by omega]

theorem calculate (F : ℕ → ℕ → ℤ) (j N : ℕ) : evaluate F ⟨j,N⟩=F N j := by
  simp [evaluate]

theorem Slot.law (p : Slot w r F) : Law (evaluate F) w r := by
  constructor
  · intro A a m hm
    obtain ⟨x,N,hn,hx,rfl⟩ := on_grid a
    rw [stretch,←Int.natCast_mul,←Int.natCast_mul,calculate,calculate,p.zoom _ _ _ hn hx hm]
  intro A B a b detOne
  obtain ⟨x,N,hn,hx,rfl⟩ := on_grid a
  obtain ⟨y,K,hk,hy,rfl⟩ := on_grid b
  change (N:ℤ)*y-(x:ℤ)*K=1 at detOne
  rw [Int.mul_comm (N:ℤ) (y:ℤ),←Int.natCast_mul,←Int.natCast_mul] at detOne
  have next : y*N=x*K+1 := by omega
  have limit := Nat.mul_le_mul_right N hy
  rw [next,Nat.mul_assoc,Nat.mul_comm K N] at limit
  have h := p.step (N*K) (x*K) (by omega)
  have q := p.zoom K y N hk hy hn
  rw [next,Nat.mul_comm K N] at q
  rw [q,p.zoom N x K hn hx hk] at h
  change 0≤(N:ℤ)*evaluate F ⟨y,K⟩-(K:ℤ)*evaluate F ⟨x,N⟩ ∧
      (N:ℤ)*evaluate F ⟨y,K⟩-(K:ℤ)*evaluate F ⟨x,N⟩≤r
  rw [calculate,calculate,Int.mul_comm (N:ℤ),Int.mul_comm (K:ℤ)]
  exact h

theorem Slot.inside (p : Slot w r F) (grid : Fine r d) (hd : 0<d)
    (lo : i<w*d) (hm : 0<m) (ht : t≤m) :
    F (d*m) (i*m+t) = F (d*m) (i*m)+(t:ℤ)*(F d (i+1)-F d i) := by
  have z : (i:ℤ)<(w:ℤ)*d := by rw [←Int.natCast_mul];omega
  have k := p.law.segment grid (by omega) (by omega : 0≤(i:ℤ)) z hm ht
  rw [←Int.natCast_mul,←Int.natCast_add,←Int.natCast_mul,←Int.natCast_succ,
    calculate,calculate,calculate,Nat.succ_eq_add_one] at k
  rw [k,p.zoom d i m hd (Nat.le_of_lt lo) hm,Int.mul_sub,Int.mul_sub,
    Int.mul_comm (t:ℤ) (F d (i+1)),Int.mul_comm (t:ℤ) (F d i)]
  omega

theorem verified_rule : RefinementRule := @Slot.inside

theorem discharge_rule {P : Prop} (consume : RefinementRule → P) : P :=
  consume verified_rule
end Superatom.Triangle
