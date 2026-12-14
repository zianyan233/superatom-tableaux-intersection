import BMP.W85.U21A

namespace Superatom.Bins
variable {n i t : ℕ} {a d v c u : Vec}

def dot (i t : ℕ) := if t=i then 1 else 0

def upOne (i : ℕ) (u : Vec) : Vec := fun t => u t+dot i t

def dnOne (i : ℕ) (u : Vec) : Vec := fun t => u t-dot i t

theorem dot_zero (ne : t≠i) : dot i t=0 := if_neg ne

theorem dot_self (i : ℕ) : dot i i=1 := if_pos rfl

theorem next_dot (hi : i<n) (ht : t<n) : dot i (nxt n t)=dot (prev n i) t := by
  have h : nxt n t=i ↔ t=prev n i := by
    constructor
    · intro e;rw [←e,pn ht]
    · intro e;rw [e,np hi]
  simp only [dot,h]

theorem prev_dot (hi : i<n) (ht : t<n) : dot i (prev n t)=dot (nxt n i) t := by
  have h : prev n t=i ↔ t=nxt n i := by
    constructor
    · intro e;rw [←e,np ht]
    · intro e;rw [e,pn hi]
  simp only [dot,h]

theorem dn_balance (h : 0<u i) (t : ℕ) : dnOne i u t+dot i t=u t := by
  by_cases e : t=i
  · subst t
    simp only [dnOne,dot_self]
    omega
  simp [dnOne,dot_zero e]

theorem tx (hn : 2≤n) (hi : i<n) (h : 0<a i) (t : ℕ) :
    transfer n i a t+dot i t = a t+dot (prev n i) t := by
  by_cases e : t=i
  · subst t
    have f := ne_p hn hi
    rw [(impulse hn hi a).1,dot_self,dot_zero (Ne.symm f)]
    omega
  by_cases q : t=prev n i
  · subst t
    simp [transfer,e,dot_zero e,dot_self]
  simp [transfer,e,q,dot_zero e,dot_zero q]

theorem tx_far (hi : i<n) (ht : n≤t) (a : Vec) : transfer n i a t=a t := by
  have y := pv hi
  simp only [transfer,if_neg (by omega : t≠i),if_neg (by omega : t≠prev n i)]

theorem Bus.raise_short (s : Bus n d a v c u) (hn : 2≤n) (hi : i<n) (h : d i<a i) :
    Bus n d (transfer n i a) v (transfer n (nxt n i) c) (dnOne i u) := by
  have x := s.current i hi
  have y := s.room i hi
  have z := s.room _ (nx hi)
  have e := s.debit _ (nx hi)
  rw [pn hi] at e
  have uc : 0<u i := by omega
  have ch : 0<c (nxt n i) := by omega
  have ah : 0<a i := by omega
  constructor
  · intro j hj
    have p := dn_balance uc j
    have r := dn_balance uc (nxt n j)
    rw [next_dot hi hj] at r
    have k := tx hn hi ah j
    have w := s.current j hj
    omega
  · exact s.room
  · intro j hj g
    have w := s.full _ hj g
    unfold dnOne
    omega
  · intro j hj
    have p := tx hn (nx hi) ch j
    rw [pn hi] at p
    have r := tx hn hi ah (prev n j)
    rw [prev_dot hi hj,prev_dot (pv hi) hj,np hi] at r
    have q := s.debit j hj
    omega
  · intro j hj
    rw [tx_far hi hj,tx_far (nx hi) hj]
    exact s.outside j hj

theorem Bus.raise_free (s : Bus n d a v c u) (hn : 2≤n) (hi : i<n) (h : a i≤d i)
    (q : v (nxt n i)<d (nxt n i)) :
    Bus n (transfer n (nxt n i) d) a v (transfer n (nxt n i) c) u := by
  have dh : 0<d (nxt n i) := by omega
  have e := s.debit _ (nx hi)
  rw [pn hi] at e
  have ch : 0<c (nxt n i) := by omega
  have w := s.complete hi q
  have u0 := s.full _ (nx hi) q
  have u1 := s.current i hi
  constructor
  · exact s.current
  · intro j hj
    have r := s.room j hj
    by_cases same : j=nxt n i
    · subst j;rw [(impulse hn (nx hi) d).1];omega
    simp only [transfer,if_neg same,pn hi]
    split <;> omega
  · intro j hj g
    by_cases same : j=i
    · subst j;omega
    apply s.full _ hj
    simp only [transfer,pn hi,if_neg same] at g
    split at g <;> omega
  · intro j hj
    have p := tx hn (nx hi) dh j
    have r := tx hn (nx hi) ch j
    have k := s.debit j hj
    omega
  · intro j hj
    rw [tx_far (nx hi) hj,tx_far (nx hi) hj]
    exact s.outside j hj

theorem Bus.raise_full (s : Bus n d a v c u) (hn : 2≤n) (hi : i<n)
    (dh : 0<d (nxt n i)) (q : v (nxt n i)=d (nxt n i)) :
    Bus n (transfer n (nxt n i) d) a (transfer n (nxt n i) v) c (upOne (nxt n i) u) := by
  have vh : 0<v (nxt n i) := by omega
  constructor
  · intro j hj
    have e := tx hn (nx hi) vh j
    have r := s.current j hj
    simp only [upOne,next_dot (nx hi) hj]
    omega
  · intro j hj
    have r := tx hn (nx hi) vh j
    have t := tx hn (nx hi) dh j
    have vj := s.room j hj
    omega
  · intro j hj g
    have r := tx hn (nx hi) vh j
    have t := tx hn (nx hi) dh j
    have f : v j<d j := by omega
    have ne : j≠nxt n i := by intro e;rw [e] at f;omega
    simp [upOne,dot_zero ne,s.full j hj f]
  · intro j hj
    have r := tx hn (nx hi) vh j
    have t := tx hn (nx hi) dh j
    have e := s.debit j hj
    omega
  · intro j hj
    rw [tx_far (nx hi) hj,tx_far (nx hi) hj]
    exact s.outside j hj
end Superatom.Bins

namespace Superatom.Bins
variable {n i : ℕ} {a d v f g : Vec} {x y z : Board}

theorem Up.inspect (u : Up n i (a::x) (v::y)) :
    (eps n i x≤a (prev n i) ∧ 0<a i ∧ v=transfer n i a ∧ y=x) ∨
      (a (prev n i)<eps n i x ∧ Up n i x y ∧ v=a) := by
  cases u with
  | here e p => exact .inl ⟨e,p,rfl,rfl⟩
  | later e g => exact .inr ⟨e,g,rfl⟩
end Superatom.Bins

namespace Superatom.Bins
variable {n i j : ℕ} {d a u v c u' v' c' : Vec} {x y y' : Board}

def restore (n : ℕ) (d v a : Vec) : Vec := fun i =>
  if i<n then d i-v i+a (prev n i) else d i

theorem Bus.empty (h : Fits n d a) : Bus n d a a (rem n d a) (fun _ => 0) := by
  constructor
  · intro i _;rfl
  · exact h
  · intro _ _ _;rfl
  · intro i hi
    have e := h i hi
    simp only [rem,if_pos hi]
    omega
  · intro i hi
    simp [rem,Nat.not_lt.mpr hi]

theorem Bus.undo (hn : 2≤n) (hi : i<n) (sur : d i<a i)
    (s : Bus n d (transfer n i a) v c u) :
    Bus n d a v (restore n d v a) (upOne i u) := by
  constructor
  · intro j hj
    have e := tx hn hi (by omega : 0<a i) j
    have r := s.current j hj
    simp only [upOne,next_dot hi hj]
    omega
  · exact s.room
  · intro j hj room
    have ne : j≠i := by
      intro eq;subst j
      have p := s.lower hi
      have q := (impulse hn hi a).1
      omega
    simp [upOne,s.full j hj room,dot_zero ne]
  · intro j hj
    have e := s.room j hj
    simp only [restore,if_pos hj]
    omega
  · intro j hj
    obtain ⟨p,_⟩ := s.outside j hj
    rw [tx_far hi hj] at p
    exact ⟨p,by simp [restore,Nat.not_lt.mpr hj]⟩

theorem Bus.build (hn : 2≤n) (h : mass n a≤mass n d) :
    ∃ v c u, Bus n d a v c u := by
  refine capacity_induct hn d (fun b => ∃ v c u, Bus n d b v c u) ?_ ?_ a h
  · exact fun _ p => ⟨_,_,_,Bus.empty p⟩
  · rintro _ _ hi sur ⟨_,_,_,s⟩
    exact ⟨_,_,_,Bus.undo hn hi sur s⟩

theorem tr_inc (hi : i<n) (hj : j<n) (ne : j≠i) :
    dist n j (nxt n i)<dist n j i := by
  unfold dist nxt
  split <;> split <;> split <;> omega

theorem next_forall (P : ℕ → Prop) (hi : i<n) (h : P i)
    (step : ∀ j<n, P j → P (nxt n j)) (j : ℕ) (hj : j<n) : P j := by
  suffices s : ∀ m, ∀ t<n, P t → dist n j t≤m → P j from s _ i hi h le_rfl
  intro m
  induction m with
  | zero =>
    intro t ht p e
    have u : t=j := by unfold dist at e; split at e <;> omega
    exact u ▸ p
  | succ m ih =>
    intro t ht p e
    by_cases same : j=t
    · rw [same];exact p
    have dec := tr_inc ht hj same
    exact ih _ (nx ht) (step _ ht p) (by omega)

theorem Bus.ordered (s : Bus n d a v c u) (t : Bus n d a v' c' u') (hi : i<n) :
    v i≤v' i := by
  by_contra ng
  have room := s.room i hi
  have zero := t.full i hi (by omega)
  have arrow : u' (nxt n i)<u (nxt n i) := by
    have a₁ := s.current i hi
    have a₂ := t.current i hi
    omega
  have force : ∀ j<n, u' j<u j → v j=d j := by
    intro j hj e
    have q := s.room j hj
    by_contra bad
    have z := s.full j hj (by omega)
    omega
  have all : ∀ j<n, u' j<u j := by
    apply next_forall (fun j => u' j<u j) (nx hi) arrow
    intro j hj e
    have q := force _ hj e
    have r := t.room j hj
    have a₁ := s.current j hj
    have a₂ := t.current j hj
    omega
  have le : ∀ j<n, v' j≤v j := by
    intro j hj
    rw [force j hj (all j hj)]
    exact t.room _ hj
  have p := at_mass le hi
  have r := s.sums.1
  have l := t.sums.1
  omega

theorem Bus.unique (s : Bus n d a v c u) (t : Bus n d a v' c' u') : v=v' ∧ c=c' := by
  have e : v=v' := by
    funext i
    by_cases hi : i<n
    · exact le_antisymm (s.ordered t hi) (t.ordered s hi)
    exact (s.outside i (by omega)).1.trans (t.outside i (by omega)).1.symm
  refine ⟨e,?_⟩
  funext i
  by_cases hi : i<n
  · have a₁ := s.debit _ hi
    have a₂ := t.debit _ hi
    rw [e] at a₁
    omega
  exact (s.outside i (by omega)).2.trans (t.outside i (by omega)).2.symm
end Superatom.Bins

namespace Superatom.Bins

def backstep (n : ℕ) (a : Vec) : Vec := fun i =>
  if i<n then a (nxt n i) else a i

def revBin (n i : ℕ) : ℕ := n-1-i

def mirrorRow (n : ℕ) (a : Vec) : Vec := fun i =>
  if i<n then a (revBin n i) else a i

def Exchange (n : ℕ) (d b v c : Vec) : Prop :=
  ∃ u, Bus n d (backstep n b) v c u
variable {n i j : ℕ} {a b d v c e f z y : Vec}

theorem backstep_in (hi : i<n) (a : Vec) :
    backstep n a i = a (nxt n i) := if_pos hi

theorem backstep_prev (hi : i<n) (a : Vec) :
    backstep n a (prev n i)=a i := by rw [backstep_in (pv hi), np hi]

theorem backstep_mass (n : ℕ) (a : Vec) : mass n (backstep n a)=mass n a := by
  have u := mm (a:=backstep n a) (b:=fun i => a (nxt n i)) (n:=n)
    (fun _ hi => le_of_eq (backstep_in hi a))
  have w := mm (a:=fun i => a (nxt n i)) (b:=backstep n a) (n:=n)
    (fun _ hi => ge_of_eq (backstep_in hi a))
  have h := next_mass n a
  exact (le_antisymm u w).trans h

theorem rev_low (hi : i<n) : revBin n i<n := by unfold revBin; omega

theorem rev_step (hi : i<n) : revBin n (nxt n i)=prev n (revBin n i) := by
  unfold nxt prev revBin
  split <;> split <;> omega

theorem mirror_in (hi : i<n) (a : Vec) :
    mirrorRow n a i=a (revBin n i) := if_pos hi

theorem mirror_twice (n : ℕ) (a : Vec) : mirrorRow n (mirrorRow n a)=a := by
  funext i
  by_cases l : i<n
  · rw [mirror_in l,mirror_in (rev_low l)]
    congr 1
    unfold revBin
    omega
  simp [mirrorRow,l]

theorem mirror_prefix (hj : j≤n) (a : Vec) :
    mass j (mirrorRow n a)+mass (n-j) a=mass n a := by
  induction j with
  | zero => simp [mass]
  | succ j ih =>
    have lt : j<n := by omega
    have indStep := ih (by omega)
    have m : n-j=revBin n j+1 := by unfold revBin; omega
    have t : n-(j+1)=revBin n j := by unfold revBin; omega
    rw [m,mass] at indStep
    rw [mass,mirror_in lt,t]
    omega

theorem mirror_mass (n : ℕ) (a : Vec) : mass n (mirrorRow n a)=mass n a := by
  simpa [mass] using mirror_prefix (n:=n) (j:=n) (by omega) a

theorem Exchange.masses (s : Exchange n d b v c) :
    mass n v=mass n b ∧ mass n c=mass n d := by
  obtain ⟨u,h⟩ := s
  exact ⟨h.sums.1.trans (backstep_mass n b),h.sums.2⟩

theorem Exchange.balance (s : Exchange n d b v c) (i : ℕ) :
    c i+v i=d i+b i := by
  obtain ⟨u,h⟩ := s
  by_cases hi : i<n
  · exact (h.debit i hi).trans (by rw [backstep_prev hi])
  obtain ⟨x,y⟩ := h.outside i (by omega)
  simp [x,y,backstep,hi]

theorem Exchange.mirrored (s : Exchange n d b v c) :
    Exchange n (mirrorRow n c) (mirrorRow n v) (mirrorRow n b) (mirrorRow n d) := by
  obtain ⟨u,h⟩ := s
  refine ⟨mirrorRow n u,?_⟩
  constructor
  · intro i hi
    rw [backstep_in hi,mirror_in hi,mirror_in hi,mirror_in (nx hi),
      mirror_in (nx hi),rev_step hi]
    have e := h.current _ (pv (rev_low hi))
    rw [backstep_prev (rev_low hi),np (rev_low hi)] at e
    exact e.symm
  · intro i hi
    rw [mirror_in hi,mirror_in hi]
    have e := h.debit _ (rev_low hi)
    rw [backstep_prev (rev_low hi)] at e
    have x := h.room _ (rev_low hi)
    omega
  · intro i hi q
    rw [mirror_in hi,mirror_in hi] at q
    rw [mirror_in hi]
    have e := h.debit _ (rev_low hi)
    rw [backstep_prev (rev_low hi)] at e
    exact h.full _ (rev_low hi) (by omega)
  · intro i hi
    rw [backstep_prev hi,mirror_in hi,mirror_in hi,mirror_in hi,mirror_in hi]
    have e := h.debit _ (rev_low hi)
    rw [backstep_prev (rev_low hi)] at e
    exact e.symm
  · intro i hi
    have l : ¬ i<n := by omega
    obtain ⟨x,y⟩ := h.outside i hi
    simp only [backstep,if_neg l] at x
    simp only [mirrorRow,backstep,if_neg l]
    exact ⟨x.symm,y.symm⟩

theorem Exchange.forward (hn : 2≤n) (h : mass n b≤mass n d) :
    ∃ v c, Exchange n d b v c := by
  have e : mass n (backstep n b) ≤ mass n d := by rw [backstep_mass]; exact h
  obtain ⟨v,c,u,r⟩ := Bus.build hn e
  exact ⟨v,c,u,r⟩

theorem Exchange.backward (hn : 2≤n) (h : mass n v≤mass n c) :
    ∃ d b, Exchange n d b v c := by
  have m : mass n (mirrorRow n v) ≤ mass n (mirrorRow n c) := by
    rw [mirror_mass,mirror_mass];exact h
  obtain ⟨b,d,q⟩ := Exchange.forward hn m
  refine ⟨mirrorRow n d,mirrorRow n b,?_⟩
  simpa only [mirror_twice] using q.mirrored

theorem Exchange.functional (s : Exchange n d b v c) (t : Exchange n d b z y) :
    v=z ∧ c=y := by
  obtain ⟨_,s⟩ := s
  obtain ⟨_,t⟩ := t
  exact s.unique t

theorem Exchange.injective (s : Exchange n d b v c) (t : Exchange n e f v c) :
    d=e ∧ b=f := by
  obtain ⟨h,k⟩ := s.mirrored.functional t.mirrored
  have x := congrArg (mirrorRow n) k
  have y := congrArg (mirrorRow n) h
  simp only [mirror_twice] at x y
  exact ⟨x,y⟩
end Superatom.Bins

namespace Superatom.Layers
variable {u : Signs} {xs : List Signs} {r m : ℕ}

theorem join_assoc (a b c : Signs) : join (join a b) c=join a (join b c) := by
  apply Prod.ext <;> simp only [join] <;> omega

theorem height_join (a b : Signs) : height (join a b)=height a + height b := by
  simp only [join,height]
  omega

theorem reduce_append (xs ys : List Signs) :
    reduce (xs++ys)=join (reduce xs) (reduce ys) := by
  induction xs with
  | nil => simp [reduce,join]
  | cons q qs ih =>
    rw [List.cons_append,reduce,reduce,ih,join_assoc]
end Superatom.Layers
