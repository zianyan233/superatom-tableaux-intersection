import BMP.W85.U21


namespace Superatom.Bins
open Stub
open Superatom.Layers (join)
variable {n i w t : ℕ} {a b c d h z : Vec} {x y : Wire}

theorem sig_two (n i : ℕ) (a b : Stub) :
    sig n i [a,b]=join (readSign n i a) (readSign n i b) := by
  rw [sig_cons,sig_one]

theorem Move.rows (p : Move n i [row a,row b] x) :
    ∃ c d, x=[row c,row d] ∧ Up n i [a,b] [c,d] := by
  cases p with
  | first le e =>
    cases e with
    | act pos =>
      rw [sig_one] at le
      exact ⟨_,_,rfl,.here (by simpa [eps] using (show b i≤a (prev n i) from le)) pos⟩
  | later lt u =>
    rw [sig_one] at lt
    cases u with
    | first _ s =>
      cases s with
      | act pos =>
        exact ⟨_,_,rfl,.later (by simpa [eps] using (show a (prev n i)<b i from lt))
          (.here (by simp [eps]) pos)⟩
    | later _ q => cases q

theorem Up.rows (p : Up n i [a,b] [c,d]) :
    Move n i [row a,row b] [row c,row d] := by
  rcases p.two with ⟨h,pos,rfl,rfl⟩|⟨h,rfl,rfl⟩
  · exact .first (by rw [sig_one];exact h) (.act pos)
  exact .later (by rw [sig_one];exact h)
    (.first (by simp [sig_nil]) (.act (by omega)))

theorem Move.reserve (p : Move n i [bank w,row a] x) :
    0<(reserved n i w a).1 ∧ x=[bank w,row (transfer n i a)] := by
  cases p with
  | first _ e => cases e
  | later lt u =>
    rw [sig_one] at lt
    change stockAt i w<a i at lt
    cases u with
    | first _ e =>
      cases e with
      | act _ => exact ⟨by simp only [reserved,join,rowPair];omega,rfl⟩
    | later _ u => cases u

theorem Divert.rows (p : Divert n i w h a b c) :
    Move n i [row h,bank w,row a] [row b,bank w,row c] := by
  cases p with
  | high le pos =>
    exact .first (by rw [sig_two];exact le) (.act pos)
  | low lt =>
    refine .later (by rw [sig_two];exact lt) ?_
    simp only [reserved,join,rowPair] at lt
    exact .later (by rw [sig_one];change stockAt i w<a i;omega)
      (.first (by simp [sig_nil]) (.act (by omega)))

abbrev Link := Wire → Wire → Prop

structure Forwards (n : ℕ) (R : Link) : Prop where
  same : ∀ {i x y}, i<n → R x y → sig n i x=sig n i y
  goes : ∀ {i x y z}, i<n → R x y → Move n i x z → ∃ v, R z v ∧ Move n i y v

inductive Crossover (n : ℕ) : Wire → Wire → Prop
  | pair {d b v c : Vec} : Exchange n d b v c → Crossover n [row v,row c] [row d,row b]

inductive Peel (n w : ℕ) : Wire → Wire → Prop
  | trim {x h a : Vec} : Trim n w x h a → Peel n w [bank w,row x] [row h,bank w,row a]

inductive Divide (t w : ℕ) : Wire → Wire → Prop
  | sole : Divide t w [bank (t+w)] [bank t,bank w]

theorem crossover (hn : 2≤n) : Forwards n (Crossover n) := by
  constructor
  · intro i x y hi r
    cases r with
    | pair e => rw [sig_two,sig_two];exact (e.signs hi).symm
  · intro i x y z hi r m
    cases r with
    | pair e =>
      obtain ⟨v,c,rfl,h⟩ := m.rows
      obtain ⟨d,b,p,u⟩ := e.pull hn hi h
      exact ⟨_,.pair p,u.rows⟩

theorem peel (hn : 2≤n) (w : ℕ) : Forwards n (Peel n w) := by
  constructor
  · intro i x y hi r
    cases r with
    | trim t => rw [sig_two,sig_cons,sig_two];exact t.signs hi
  · intro i x y z hi r m
    cases r with
    | trim t =>
      obtain ⟨p,rfl⟩ := m.reserve
      obtain ⟨b,c,e,u⟩ := t.push hn hi p
      exact ⟨_,.trim e,u.rows⟩

theorem divide (n t w : ℕ) : Forwards n (Divide t w) := by
  constructor
  · intro i x y hi r
    cases r
    rw [sig_one,sig_two]
    by_cases z : i=0 <;> simp [readSign,join,stockAt,z,Nat.add_comm]
  · intro i x y z hi r m
    cases r
    cases m with
    | first _ a => cases a
    | later _ t => cases t
end Superatom.Bins

namespace Superatom.Bins

def followed (R S : Link) : Link := fun x z => ∃ y, R x y ∧ S y z

def side (R S : Link) : Link := fun x y =>
  ∃ a b c d, x=a++c ∧ y=b++d ∧ R a b ∧ S c d

def copyWire (k : ℕ) : Link := fun x y => x.length=k ∧ x=y

structure Fixed (R : Link) (k l : ℕ) : Prop where
  size : ∀ {x y}, R x y → x.length=k ∧ y.length=l
  functor : ∀ {x y z}, R x y → R x z → y=z
  recover : ∀ {x y z}, R x z → R y z → x=y
variable {n i k l m j : ℕ} {R S : Link} {x y u v : Wire}

theorem Move.arity (p : Move n i x y) : x.length=y.length := by
  induction p with
  | first _ _ => rfl
  | later _ _ ih => rw [List.length_cons,List.length_cons,ih]

theorem separate (e : x++u=y++v) (h : x.length=y.length) : x=y ∧ u=v := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨rfl,e⟩
    | cons => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      obtain ⟨ab,tail⟩ := List.cons.inj e
      obtain ⟨rfl,t⟩ := ih tail (by simpa using h)
      exact ⟨by rw [ab],t⟩

theorem Fixed.follow (p : Fixed R k l) (q : Fixed S l m) :
    Fixed (followed R S) k m := by
  constructor
  · rintro _ _ ⟨_,a,b⟩;exact ⟨(p.size a).1,(q.size b).2⟩
  · rintro _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    obtain rfl := p.functor a c
    exact q.functor b d
  · rintro _ _ _ ⟨_,a,b⟩ ⟨_,c,d⟩
    obtain rfl := q.recover b d
    exact p.recover a c

theorem Fixed.both (p : Fixed R k l) (q : Fixed S m j) :
    Fixed (side R S) (k+m) (l+j) := by
  constructor
  · rintro _ _ ⟨_,_,_,_,rfl,rfl,a,b⟩
    rw [List.length_append,List.length_append,(p.size a).1,(p.size a).2,
      (q.size b).1,(q.size b).2]
    exact ⟨rfl,rfl⟩
  · rintro _ _ _ ⟨_,_,_,_,rfl,rfl,a,b⟩ ⟨_,_,_,_,e,rfl,c,d⟩
    obtain ⟨rfl,rfl⟩ := separate e ((p.size a).1.trans (p.size c).1.symm)
    rw [p.functor a c,q.functor b d]
  · rintro _ _ _ ⟨_,_,_,_,rfl,rfl,a,b⟩ ⟨_,_,_,_,rfl,e,c,d⟩
    obtain ⟨rfl,rfl⟩ := separate e ((p.size a).2.trans (p.size c).2.symm)
    rw [p.recover a c,q.recover b d]

theorem Forwards.follow (p : Forwards n R) (q : Forwards n S) :
    Forwards n (followed R S) := by
  constructor
  · rintro _ _ _ hi ⟨_,a,b⟩;exact (p.same hi a).trans (q.same hi b)
  · rintro _ _ _ _ hi ⟨_,a,b⟩ g
    obtain ⟨_,c,t⟩ := p.goes hi a g
    obtain ⟨_,d,h⟩ := q.goes hi b t
    exact ⟨_,⟨_,c,d⟩,h⟩

theorem Forwards.both (p : Forwards n R) (q : Forwards n S) :
    Forwards n (side R S) := by
  constructor
  · rintro _ _ _ hi ⟨_,_,_,_,rfl,rfl,a,b⟩
    rw [sig_append,sig_append,p.same hi a,q.same hi b]
  · rintro _ _ _ _ hi ⟨x,y,u,v,rfl,rfl,a,b⟩ m
    rcases m.locate with ⟨le,z,s,rfl⟩|⟨gt,z,s,rfl⟩
    · obtain ⟨_,c,t⟩ := p.goes hi a s
      rw [p.same hi a,q.same hi b] at le
      exact ⟨_,⟨_,_,_,_,rfl,rfl,c,b⟩,t.earlier le⟩
    obtain ⟨_,d,t⟩ := q.goes hi b s
    rw [p.same hi a,q.same hi b] at gt
    exact ⟨_,⟨_,_,_,_,rfl,rfl,a,d⟩,t.after gt⟩

theorem copy_fixed (k : ℕ) : Fixed (copyWire k) k k := by
  constructor
  · rintro _ _ ⟨h,rfl⟩;exact ⟨h,h⟩
  · rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩;rfl
  · rintro _ _ _ ⟨_,rfl⟩ ⟨_,rfl⟩;rfl

theorem copy_forwards (n k : ℕ) : Forwards n (copyWire k) := by
  constructor
  · rintro _ _ _ _ ⟨_,rfl⟩;rfl
  · rintro _ _ _ _ _ ⟨h,rfl⟩ s
    exact ⟨_,⟨s.arity.symm.trans h,rfl⟩,s⟩

theorem cross_fixed (n : ℕ) : Fixed (Crossover n) 2 2 := by
  constructor
  · intro _ _ h;cases h;exact ⟨rfl,rfl⟩
  · intro x y z a b
    cases a with
    | pair p =>
      cases b with
      | pair q =>
        obtain ⟨rfl,rfl⟩ := p.injective q
        rfl
  · intro x y z a b
    cases a with
    | pair p =>
      cases b with
      | pair q =>
        obtain ⟨rfl,rfl⟩ := p.functional q
        rfl

theorem peel_fixed (n w : ℕ) : Fixed (Peel n w) 2 3 := by
  constructor
  · intro _ _ h;cases h;exact ⟨rfl,rfl⟩
  · intro x y z a b
    cases a with
    | trim p =>
      cases b with
      | trim q =>
        obtain ⟨rfl,rfl⟩ := p.unique q
        rfl
  · intro x y z a b
    cases a with
    | @trim u h v p =>
      cases b with
      | @trim t _ _ q =>
        have e : u=t := funext fun r => (p.sum r).trans (q.sum r).symm
        rw [e]

theorem divide_fixed (t w : ℕ) : Fixed (Divide t w) 1 2 := by
  constructor
  · intro _ _ h;cases h;exact ⟨rfl,rfl⟩
  · intro _ _ _ a b;cases a;cases b;rfl
  · intro _ _ _ a b;cases a;cases b;rfl
end Superatom.Bins

namespace Superatom.Bins
open Stub

def throughRow (n : ℕ) : ℕ → Link
  | 0 => copyWire 1
  | r+1 => followed (side (copyWire 1) (throughRow n r)) (side (Crossover n) (copyWire r))

def extendRow (n w r : ℕ) : Link :=
  followed (side (copyWire (r+2)) (throughRow n r))
    (side (copyWire (r+1)) (side (Peel n w) (copyWire r)))

def wiring (n t w : ℕ) : ℕ → Link
  | 0 => Divide t w
  | r+1 => followed (side (wiring n t w r) (copyWire 1)) (extendRow n w r)

theorem through_fixed (n r : ℕ) : Fixed (throughRow n r) (r+1) (r+1) := by
  induction r with
  | zero => exact copy_fixed 1
  | succ r ih =>
    have p := (copy_fixed 1).both ih
    have q := (cross_fixed n).both (copy_fixed r)
    rw [show 1+(r+1)=r+1+1 by omega] at p
    rw [show 2+r=r+1+1 by omega] at q
    exact p.follow q

theorem extend_fixed (n w r : ℕ) : Fixed (extendRow n w r) (2*r+3) (2*(r+1)+2) := by
  have p := (copy_fixed (r+2)).both (through_fixed n r)
  have q := (copy_fixed (r+1)).both ((peel_fixed n w).both (copy_fixed r))
  rw [show r+2+(r+1)=2*r+3 by omega] at p
  rw [show r+1+(2+r)=2*r+3 by omega,show r+1+(3+r)=2*(r+1)+2 by omega] at q
  exact p.follow q

theorem wiring_fixed (n t w r : ℕ) : Fixed (wiring n t w r) (r+1) (2*r+2) := by
  induction r with
  | zero => exact divide_fixed t w
  | succ r ih => exact (ih.both (copy_fixed 1)).follow (extend_fixed n w r)

theorem through_forwards {n : ℕ} (hn : 2≤n) (r : ℕ) : Forwards n (throughRow n r) := by
  induction r with
  | zero => exact copy_forwards n 1
  | succ r ih =>
    exact ((copy_forwards n 1).both ih).follow ((crossover hn).both (copy_forwards n r))

theorem extend_forwards {n : ℕ} (hn : 2≤n) (w r : ℕ) :
    Forwards n (extendRow n w r) :=
  ((copy_forwards n (r+2)).both (through_forwards hn r)).follow
    ((copy_forwards n (r+1)).both ((peel hn w).both (copy_forwards n r)))

theorem wiring_forwards {n : ℕ} (hn : 2≤n) (t w r : ℕ) :
    Forwards n (wiring n t w r) := by
  induction r with
  | zero => exact divide n t w
  | succ r ih => exact (ih.both (copy_forwards n 1)).follow (extend_forwards hn w r)

def array (b : Board) : Wire := b.map Stub.row

def framed (k : ℕ) (b : Board) : Wire := bank k :: array b

def uniform (n k : ℕ) (b : Board) : Prop := ∀ a∈b, mass n a=k
variable {n w k r : ℕ} {y a : Vec} {b c : Board}

theorem array_size (b : Board) : (array b).length=b.length := List.length_map Stub.row

theorem frame_size (k : ℕ) (b : Board) : (framed k b).length=b.length+1 := by
  rw [framed,List.length_cons,array_size]

theorem uniform.cons (m : mass n a=k) (h : uniform n k b) :
    uniform n k (a::b) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl|v
  · exact m
  exact h u v

theorem uniform.snoc (h : uniform n k b) (m : mass n a=k) :
    uniform n k (b++[a]) := by
  intro u hu
  rcases List.mem_append.mp hu with x|y
  · exact h u x
  obtain rfl := List.mem_singleton.mp y
  exact m

theorem through_exists (hn : 2≤n) (h : uniform n w b) (le : w≤mass n y) :
    ∃ d c, throughRow n b.length (array b++[row y]) (row d::array c) ∧
      mass n d=mass n y ∧ uniform n w c ∧ c.length=b.length := by
  induction b with
  | nil =>
    refine ⟨y,[],⟨rfl,rfl⟩,rfl,?_,rfl⟩
    intro _ h;cases h
  | cons a b ih =>
    have q := h a (by simp)
    obtain ⟨d,c,t,m,u,e⟩ := ih (fun v hv => h v (List.mem_cons_of_mem a hv))
    obtain ⟨z,g,s⟩ := Exchange.backward (v:=a) (c:=d) hn (by omega)
    refine ⟨z,g::c,?_,s.masses.2.symm.trans m,uniform.cons (s.masses.1.symm.trans q) u,
      by rw [List.length_cons,e,List.length_cons]⟩
    have id : copyWire b.length (array c) (array c) := ⟨(array_size c).trans e,rfl⟩
    exact ⟨row a::row d::array c,⟨[row a],[row a],_,_,rfl,rfl,⟨rfl,rfl⟩,t⟩,
      ⟨[row a,row d],[row z,row g],_,_,rfl,rfl,.pair s,id⟩⟩
end Superatom.Bins

namespace Superatom.Bins
open Stub
variable {n t w r : ℕ} {x y v a : Vec} {A B C D E F : Board}

theorem framed_snoc (t : ℕ) (B : Board) (a : Vec) :
    framed t (B++[a])=framed t B++[row a] := by simp [framed,array]

theorem extend_exists (hn : 2≤n) (hb : B.length=r)
    (hc : C.length=r) (h : uniform n w C) (m : mass n y=t+w) :
    ∃ a E, extendRow n w r ((framed t B++framed w C)++[row y])
      (framed t (B++[a])++framed w E) ∧ mass n a=t ∧
      uniform n w E ∧ E.length=r+1 := by
  obtain ⟨d,Z,hz,eq,q,zc⟩ := through_exists (y:=y) hn h (by omega)
  obtain ⟨a,b,u⟩ := Trim.obtainable (n:=n) (x:=d) (w:=w) (by omega)
  have ha := u.highMass
  refine ⟨a,b::Z,?_,by omega,uniform.cons u.stock q,by rw [List.length_cons,zc,hc]⟩
  let k := framed t B++[bank w]
  have p : copyWire (r+2) k k := by
    refine ⟨?_,rfl⟩
    simp [k,frame_size,hb]
  have e : copyWire (r+1) (framed t B) (framed t B) :=
    ⟨by rw [frame_size,hb],rfl⟩
  have f : copyWire r (array Z) (array Z) := ⟨by rw [array_size,zc,hc],rfl⟩
  rw [hc] at hz
  refine ⟨k++row d::array Z,?_,?_⟩
  · exact ⟨k,k,_,_,by simp [k,framed,List.append_assoc],rfl,p,hz⟩
  exact ⟨_,_,[bank w,row d]++array Z,[row a,bank w,row b]++array Z,
    by simp [k,List.append_assoc],by simp [List.append_assoc,framed,array],
    e,⟨_,_,_,_,rfl,rfl,.trim u,f⟩⟩

structure Cutting (n t w : ℕ) (A B C : Board) : Prop where
  base : uniform n (t+w) A
  first : uniform n t B
  second : uniform n w C
  sizeL : B.length=A.length
  sizeR : C.length=A.length
  runs : wiring n t w A.length (framed (t+w) A) (framed t B++framed w C)

theorem Cutting.next (hn : 2≤n) (p : Cutting n t w A B C) (m : mass n y=t+w) :
    ∃ D E, Cutting n t w (A++[y]) D E := by
  obtain ⟨a,E,z,r,u,l⟩ := extend_exists hn p.sizeL p.sizeR p.second m
  refine ⟨B++[a],E,p.base.snoc m,p.first.snoc r,u,?_,?_,?_⟩
  · simp [p.sizeL]
  · simp [l]
  rw [List.length_append,List.length_singleton,framed_snoc,wiring]
  exact ⟨_,⟨_,_,[row y],[row y],rfl,rfl,p.runs,⟨rfl,rfl⟩⟩,z⟩

theorem Cutting.exists (hn : 2≤n) (h : uniform n (t+w) A) :
    ∃ B C, Cutting n t w A B C := by
  have go : ∀ b : Board, uniform n (t+w) b.reverse → ∃ B C, Cutting n t w b.reverse B C := by
    intro b
    induction b with
    | nil =>
      intro base
      exact ⟨[],[],base,by simp [uniform],by simp [uniform],rfl,rfl,Divide.sole⟩
    | cons a b ih =>
      rw [List.reverse_cons]
      intro base
      obtain ⟨B,C,p⟩ := ih (fun u hu => base u (List.mem_append.mpr (.inl hu)))
      exact p.next (y:=a) hn (base a (by simp))
  simpa only [List.reverse_reverse] using go A.reverse (by simpa using h)

theorem framed_injective (w : ℕ) (e : framed w B=framed w C) : B=C := by
  have q := (List.cons.inj e).2
  change B.map row=C.map row at q
  clear e
  induction B generalizing C with
  | nil =>
    cases C with
    | nil => rfl
    | cons => cases q
  | cons b B ih =>
    cases C with
    | nil => cases q
    | cons c C =>
      obtain ⟨eq,t⟩ := List.cons.inj q
      obtain rfl := Stub.row.inj eq
      rw [ih t]

theorem Cutting.unique (p : Cutting n t w A B C) (q : Cutting n t w A D E) :
    B=D ∧ C=E := by
  have e := (wiring_fixed n t w A.length).functor p.runs q.runs
  obtain ⟨l,r⟩ := separate e (by rw [frame_size,frame_size,p.sizeL,q.sizeL])
  exact ⟨framed_injective t l,framed_injective w r⟩
end Superatom.Bins
