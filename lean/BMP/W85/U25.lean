import BMP.W85.U24

namespace Superatom.Bins
open Superatom.Layers (Signs join reduce reduce_append)
variable {n i : ℕ} {a b c : Stub} {x y z v t : Wire}

theorem Move.unique (p : Move n i x y) (q : Move n i x z) : y=z := by
  induction p generalizing z with
  | first le t =>
    cases q with
    | first _ s => cases t;cases s;rfl
    | later gt _ => omega
  | later gt _ ih =>
    cases q with
    | first le _ => omega
    | later _ s => rw [ih s]
end Superatom.Bins

namespace Superatom.Bins
open Stub
variable {n t w r : ℕ} {x y v a : Vec} {A B C D E F : Board}

theorem Cutting.injective (p : Cutting n t w A B C) (q : Cutting n t w F B C) :
    A=F := by
  have t₁ := p.runs
  rw [←p.sizeL,q.sizeL] at t₁
  exact framed_injective (t+w) ((wiring_fixed n t w F.length).recover t₁ q.runs)
end Superatom.Bins

namespace Superatom.Bins
open Stub
variable {n i k w t : ℕ} {x : Wire} {A B C D E F : Board}

theorem Move.array_case (p : Move n i (array A) x) :
    ∃ B, x=array B ∧ Up n i A B := by
  induction A generalizing x with
  | nil => cases p
  | cons a b ih =>
    change Move n i (row a::array b) x at p
    cases p with
    | first z q =>
      cases q with
      | act pos =>
        rw [sig_array] at z
        exact ⟨transfer n i a::b,rfl,.here z pos⟩
    | later z q =>
      rw [sig_array] at z
      obtain ⟨c,rfl,h⟩ := ih q
      exact ⟨a::c,rfl,.later z h⟩

theorem Move.frame_case (p : Move n i (framed k A) x) :
    ∃ D, x=framed k D ∧ Hit n i k A D := by
  rw [framed] at p
  cases p with
  | first _ t => cases t
  | later l u =>
    rw [sig_array] at l
    obtain ⟨D,rfl,h⟩ := u.array_case
    exact ⟨D,rfl,l,h⟩
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (join join_assoc)
variable {n k i r s : ℕ} {a d : Vec} {A B : Board}

theorem summit_support (k s r : ℕ) : bounded (s+r) (summit k s r) := by
  induction r generalizing s with
  | zero => simp [bounded,summit]
  | succ r ih =>
    intro a ha j hj
    rw [summit] at ha
    rcases List.mem_cons.mp ha with h|h
    · rw [h]
      exact if_neg (by omega)
    exact ih (s+1) a h j (by omega)

theorem summit_sign (k : ℕ) (h : s+r<n) (hi : i<n) :
    join (0,station k s i) (sig n i (array (summit k s r)))=(0,station k (s+r) i) := by
  induction r generalizing s with
  | zero => simp [summit,array,sig_nil,join]
  | succ r ih =>
    rw [summit]
    change join (0,station k s i)
      (sig n i (Stub.row (station k s)::array (summit k (s+1) r)))=_
    rw [sig_cons,←join_assoc]
    have z : join (0,station k s i) (readSign n i (Stub.row (station k s)))=
        (0,station k (s+1) i) := by
      have e := station_advance (s:=s) (by omega) hi k
      simp [join,readSign,rowPair,e]
    rw [z,ih (s:=s+1) (by omega)]
    rw [show s+1+r=s+(r+1) by omega]

theorem summit_frame (k : ℕ) (h : r<n) (hi : i<n) :
    sig n i (framed k (summit k 0 r))=(0,station k r i) := by
  rw [framed,sig_cons]
  change join (0,station k 0 i) (sig n i (array (summit k 0 r)))=_
  simpa only [Nat.zero_add] using summit_sign (r:=r) (s:=0) k (by omega) hi
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (join)
variable {n k r s t w : ℕ} {A B C : Board}

theorem bounded.widen (u : bounded r B) (e : r≤n) : bounded n B :=
  fun a p j l => u a p j (Nat.le_trans e l)
end Superatom.Bins

namespace Superatom.Bins
open Stub

inductive Moves (n i : ℕ) : Wire → ℕ → Wire → Prop
  | none (x : Wire) : Moves n i x 0 x
  | step {x y z : Wire} {b : ℕ} :
      Move n i x y → Moves n i y b z → Moves n i x (b+1) z
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Multiple)

def nullRows (r : ℕ) : Board := List.replicate r (fun _ => 0)

def eraseWire (r : ℕ) : Link := fun x y => x=framed 0 (nullRows r) ∧ y=[]
variable {n r k i d : ℕ} {A B : Board} {xs : List Board} {s : ℤ}

theorem null_size (r : ℕ) : (nullRows r).length=r := List.length_replicate

theorem null_sign (n i r : ℕ) : sig n i (framed 0 (nullRows r))=(0,0) := by
  have h : sig n i (array (nullRows r))=(0,0) := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [nullRows,List.replicate_succ]
      change sig n i (Stub.row (fun _ => 0)::array (nullRows r))=(0,0)
      rw [sig_cons,ih]
      rfl
  rw [framed,sig_cons,h]
  simp [Superatom.Layers.join,readSign,stockAt]

theorem uniform.empty (h : uniform n 0 A) (f : bounded n A) :
    A=nullRows A.length := by
  induction A with
  | nil => rfl
  | cons a b ih =>
    have e : a=fun _ => 0 := by
      funext j
      by_cases q : j<n
      · have z := h a (by simp)
        have m := mass_low q a
        omega
      exact f a (by simp) j (by omega)
    have z := ih h.rest f.rest
    rw [List.length_cons,nullRows,List.replicate_succ,e]
    exact congrArg (fun b => (fun _ : ℕ => (0:ℕ))::b) z

theorem erase_fixed (r : ℕ) : Fixed (eraseWire r) (r+1) 0 := by
  constructor
  · rintro _ _ ⟨rfl,rfl⟩;exact ⟨by rw [frame_size,null_size],rfl⟩
  · rintro _ _ _ ⟨_,x⟩ ⟨_,y⟩;exact x.trans y.symm
  · rintro _ _ _ ⟨x,_⟩ ⟨y,_⟩;exact x.trans y.symm

theorem erase_forwards (hn : 2≤n) (r : ℕ) : Forwards n (eraseWire r) := by
  constructor
  · rintro i _ _ _ ⟨rfl,rfl⟩;exact null_sign n i r
  · rintro i _ _ z hi ⟨rfl,rfl⟩ u
    have e := (u.change hn hi).1
    rw [null_sign n i r] at e
    omega
end Superatom.Bins

namespace Superatom.Bins
open Stub
open Superatom.Layers (join)

def sizes : List ℕ → List ℕ
  | [] => []
  | w::ds => (w+ds.sum)::sizes ds

structure Typed (n : ℕ) (ds : List ℕ) (B : Board) : Prop where
  finite : bounded n B
  shape : B.map (mass n)=sizes ds
variable {n i k : ℕ} {a : Vec} {A B C : Board} {ds : List ℕ}

theorem sizes_length (d : List ℕ) : (sizes d).length=d.length := by
  induction d with
  | nil => rfl
  | cons w d ih => simp only [sizes,List.length_cons,ih]

theorem Typed.length (h : Typed n ds B) : B.length=ds.length := by
  have l := congrArg List.length h.shape
  rwa [List.length_map,sizes_length] at l

theorem Up.dims (h : Up n i A B) (hn : 2≤n) (hi : i<n) :
    A.map (mass n)=B.map (mass n) := by
  induction h with
  | here _ p => simp only [List.map_cons,conserved hn hi p]
  | later _ _ ih => simp only [List.map_cons,ih]

theorem Typed.rise (p : Typed n ds A) (u : Up n i A B) (hn : 2≤n) (hi : i<n) :
    Typed n ds B :=
  ⟨u.bounded p.finite hi,(u.dims hn hi).symm.trans p.shape⟩

theorem Typed.uncons (p : Typed n (k::ds) (a::A)) :
    mass n a=k+ds.sum ∧ Typed n ds A := by
  have z := p.shape
  rw [List.map_cons,sizes] at z
  have e := List.cons.inj z
  exact ⟨e.1,p.finite.rest,e.2⟩
end Superatom.Bins

namespace Superatom.Bins
open Stub

abbrev Slab := ℕ × Board

def packed : List Slab → Wire
  | [] => []
  | (k,A)::xs => framed k A++packed xs

inductive Funnel (n : ℕ) : Board → List ℕ → Board → List Slab → Prop
  | endAt {A} : uniform n 0 A → bounded n A → Funnel n A [] [] []
  | layer {A y ds k B C Y xs} :
    Cutting n k ds.sum (A++[y]) B C → Funnel n C ds Y xs →
      Funnel n A (k::ds) (y::Y) ((k,B)::xs)

structure Embed (n : ℕ) (ds : List ℕ) (Y : Board) (xs : List Slab) : Prop where
  typed : Typed n ds Y
  run : Funnel n [] ds Y xs

def wireCount : ℕ → List ℕ → ℕ
  | _, [] => 0
  | r, _::ds => r+2+wireCount (r+1) ds

def fan (n : ℕ) : ℕ → List ℕ → Link
  | r, [] => eraseWire r
  | r, k::ds =>
    followed
      (side (wiring n k ds.sum (r+1)) (copyWire ds.length))
      (side (copyWire (r+2)) (fan n (r+1) ds))
variable {n i r k : ℕ} {A B C Y Z : Board} {y : Vec} {ds : List ℕ} {xs ys : List Slab}

theorem snoc_bounded (f : bounded n A) (q : ∀ j, n≤j → y j=0) : bounded n (A++[y]) := by
  intro x hx
  rcases List.mem_append.mp hx with l|s
  · exact f x l
  rw [List.mem_singleton.mp s]
  exact q

theorem Funnel.exists (hn : 2≤n) (u : uniform n ds.sum A) (f : bounded n A)
    (t : Typed n ds Y) : ∃ xs, Funnel n A ds Y xs := by
  induction ds generalizing A Y with
  | nil =>
    have l := t.length
    cases Y with
    | nil => exact ⟨[],.endAt u f⟩
    | cons => simp at l
  | cons k ds ih =>
    cases Y with
    | nil => have h := t.length; simp at h
    | cons y Y =>
      obtain ⟨m,e⟩ := t.uncons
      rw [List.sum_cons] at u
      obtain ⟨B,C,s⟩ := Cutting.exists (t:=k) (w:=ds.sum) hn (u.snoc m)
      have g := snoc_bounded f (t.finite y (by simp))
      obtain ⟨xs,h⟩ := ih s.second (s.support g).2 e
      exact ⟨_,.layer s h⟩

theorem Funnel.sizes (h : Funnel n A ds Y xs) : Y.length=ds.length := by
  induction h with
  | endAt => rfl
  | layer _ _ ih => simp only [List.length_cons,ih]

theorem fan_fixed (n r : ℕ) (ds : List ℕ) :
    Fixed (fan n r ds) (r+1+ds.length) (wireCount r ds) := by
  induction ds generalizing r with
  | nil => exact erase_fixed r
  | cons k ds ih =>
    have f := (wiring_fixed n k ds.sum (r+1)).both (copy_fixed ds.length)
    have g := (copy_fixed (r+2)).both (ih (r+1))
    rw [show 2*(r+1)+2+ds.length=r+2+(r+1+1+ds.length) by omega] at f
    rw [fan,wireCount,List.length_cons,show r+1+(ds.length+1)=r+1+1+ds.length by omega]
    exact f.follow g

theorem fan_forwards (hn : 2≤n) (r : ℕ) (ds : List ℕ) : Forwards n (fan n r ds) := by
  induction ds generalizing r with
  | nil => exact erase_forwards hn r
  | cons k ds ih =>
    exact ((wiring_forwards hn k ds.sum (r+1)).both (copy_forwards n ds.length)).follow
      ((copy_forwards n (r+2)).both (ih (r+1)))

theorem Funnel.works (p : Funnel n A ds Y xs) :
    fan n A.length ds (framed ds.sum (A++Y)) (packed xs) := by
  induction p with
  | @endAt A u f =>
    rw [List.append_nil]
    exact ⟨congrArg (framed 0) (u.empty f),rfl⟩
  | @layer A y ds k B C Y xs s g ih =>
    have z := s.runs
    rw [List.length_append,List.length_singleton] at z
    have l : B.length=A.length+1 := by rw [s.sizeL,List.length_append,List.length_singleton]
    rw [s.sizeR,List.length_append,List.length_singleton] at ih
    have m : array Y= array Y := rfl
    have e : framed ds.sum (C++Y)=framed ds.sum C++array Y := by simp [framed,array]
    rw [e] at ih
    rw [fan,packed,List.sum_cons]
    refine ⟨(framed k B++framed ds.sum C)++array Y,?_,?_⟩
    · refine ⟨_,_,_,_,?_,rfl,z,⟨?_,m⟩⟩
      · simp [framed,array]
      · simp [array,g.sizes]
    · exact ⟨_,_,_,_,List.append_assoc _ _ _,rfl,⟨by rw [frame_size,l],rfl⟩,ih⟩

theorem Embed.works (p : Embed n ds Y xs) :
    fan n 0 ds (framed ds.sum Y) (packed xs) := p.run.works

theorem Embed.recover (p : Embed n ds Y xs) (q : Embed n ds Z xs) : Y=Z :=
  framed_injective _ ((fan_fixed n 0 ds).recover p.works q.works)

theorem Embed.same (p : Embed n ds Y xs) (hn : 2≤n) (hi : i<n) :
    sig n i (framed ds.sum Y)=sig n i (packed xs) :=
  (fan_forwards hn 0 ds).same hi p.works

theorem Embed.transport (p : Embed n ds Y xs) (q : Embed n ds Z ys)
    (hn : 2≤n) (hi : i<n) (h : Hit n i ds.sum Y Z) :
    Move n i (packed xs) (packed ys) := by
  obtain ⟨v,t,m⟩ := (fan_forwards hn 0 ds).goes hi p.works h.move
  rw [(fan_fixed n 0 ds).functor t q.works] at m
  exact m
end Superatom.Bins

namespace Superatom.Bins

def shade (n : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | a+1, i => shade n a (nxt n i)
variable {n i a r : ℕ} {ds : List ℕ} {xs : List Slab} {y : Wire}

theorem shade_lt (hi : i<n) (a : ℕ) : shade n a i<n := by
  induction a generalizing i with
  | zero => exact hi
  | succ a ih => exact ih (nx hi)
end Superatom.Bins

namespace Superatom.Bins

def stops (n : ℕ) (ds : List ℕ) := ∀ d∈ds, d<n
end Superatom.Bins

namespace Superatom.Bins

def Flight (n i : ℕ) (x y : Wire) := Moves n i x (sig n i x).1 y

inductive Slide (n a : ℕ) : ℕ → ℕ → Wire → Wire → Prop
  | nil (d : ℕ) (x : Wire) : Slide n a d 0 x x
  | step {d m x y z} : Slide n a (d+1) m x y → Flight n (shade n a (d+1)) y z →
      Slide n a d (m+1) x z
variable {n i a r k d m : ℕ} {A B C : Board} {ds : List ℕ} {xs ys : List Slab}
  {x y z : Wire}

theorem Move.some (p : 0<(sig n i x).1) : ∃ y, Move n i x y := by
  induction x with
  | nil => exact False.elim (Nat.lt_irrefl _ p)
  | cons a x ih =>
    rw [sig_cons] at p
    simp only [Superatom.Layers.join] at p
    by_cases gt : (readSign n i a).2 < (sig n i x).1
    · obtain ⟨y,u⟩ := ih (by omega)
      exact ⟨_,.later gt u⟩
    have q : 0<(readSign n i a).1 := by omega
    cases a with
    | bank => exact False.elim (Nat.lt_irrefl _ q)
    | row => exact ⟨_,.first (by omega) (.act q)⟩
end Superatom.Bins

namespace Superatom.Bins
variable {n i : ℕ}

inductive Border (n : ℕ) : ℕ → List ℕ → List ℕ → Wire → Prop
  | nil {a} : Border n a [] [] []
  | head {a k d ds ts x y} :
    Slide n (a+1) d (n-1-d) x y → Border n (a+1) ds ts y →
    Border n a (k::ds) (d::ts) (framed k (summit k 0 (a+1))++x)

theorem Border.expose {a k t : ℕ} {ds ts : List ℕ} {y : Wire}
    (b : Border n a (k::ds) (t::ts) y) :
    ∃ u v, y=framed k (summit k 0 (a+1))++u ∧
      Slide n (a+1) t (n-1-t) u v ∧ Border n (a+1) ds ts v := by
  cases b with
  | head p q => exact ⟨_,_,rfl,p,q⟩

theorem shade_exit {a : ℕ} (ha : a<n) (hi : i<n) :
    shade n a i=a+i ∨ shade n a i+n=a+i := by
  induction a generalizing i with
  | zero => exact .inl (by rw [shade,Nat.zero_add])
  | succ a ih =>
    have h := ih (by omega) (nx hi)
    rw [shade]
    by_cases z : i+1<n
    · rw [nxt,if_pos z] at h ⊢
      omega
    rw [nxt,if_neg z] at h ⊢
    omega
end Superatom.Bins

namespace Superatom.Bins.Prefix
variable {n a i m d r k : ℕ} {A B : Board} {ds ts : List ℕ}
  {xs : List Slab} {x y : Wire} {v : Vec}

def Carried (n a : ℕ) (ds : List ℕ) (A : Board) (x : Wire) : Prop :=
  ∃ Y X, A.length=a ∧ uniform n ds.sum A ∧ bounded n A ∧ Typed n ds Y ∧
    Funnel n A ds Y X ∧ x=packed X

theorem noReturn (hn : 2≤n) (ha : a<n) (hi : i<n) (avoid : i≠a)
    (e : Move n i x (framed k (summit k 0 a))) : False := by
  have z := (e.change hn hi).2
  rw [summit_frame k ha hi] at z
  simp only [station,if_neg avoid] at z
  omega

theorem frameJoin (k : ℕ) (A B : Board) :
    framed k (A++B)=framed k A++array B := by simp [framed,array]

theorem synch (f : Funnel n A ds B xs) (hn : 2≤n) (hi : i<n)
    (step : Move n i (packed xs) y)
    {C Z : Board} {X : List Slab} (same : C.length=A.length) (q : Funnel n C ds Z X)
    (run : Move n i (framed ds.sum A++array B) (framed ds.sum C++array Z)) :
    y=packed X := by
  rw [←frameJoin,←frameJoin] at run
  obtain ⟨w,h,t⟩ := (fan_forwards hn _ _).goes hi f.works run
  have b := q.works
  rw [same] at b
  exact (step.unique t).trans ((fan_fixed n _ _).functor h b)

theorem arrow (hn : 2≤n) (ha : a<n) (hi : i<n) (avoid : i≠a)
    (f : Carried n a ds A x) (step : Move n i x y) :
    ∃ C, Carried n a ds C y ∧ (C=summit ds.sum 0 a ↔ A=summit ds.sum 0 a) := by
  obtain ⟨Y,X,len,u,g,t,s,rfl⟩ := f
  have h := (step.change hn hi).1
  rw [←(fan_forwards hn _ _).same hi s.works,frameJoin] at h
  obtain ⟨z,mv⟩ := Move.some (n:=n) (i:=i) (x:=framed ds.sum A++array Y) (by omega)
  rcases mv.locate with ⟨p,z,w,_⟩|⟨p,z,w,_⟩
  · obtain ⟨C,rfl,q⟩ := w.frame_case
    have size := q.2.same_size hn hi u
    have bb := q.2.bounded g hi
    obtain ⟨L,v⟩ := Funnel.exists hn size bb t
    have link := synch s hn hi step q.2.length v (w.earlier p)
    refine ⟨C,⟨Y,L,q.2.length.trans len,size,bb,t,v,link⟩,?_⟩
    constructor
    · intro hit
      rw [hit] at w
      exact (noReturn hn ha hi avoid w).elim
    · intro old
      have z := (w.change hn hi).1
      rw [old,summit_frame _ ha hi] at z
      omega
  · obtain ⟨Z,rfl,q⟩ := w.array_case
    have rt := t.rise q hn hi
    obtain ⟨L,v⟩ := Funnel.exists hn u g rt
    have link := synch s hn hi step rfl v (w.after p)
    exact ⟨A,⟨Z,L,len,u,g,rt,v,link⟩,Iff.rfl⟩

theorem arrows (hn : 2≤n) (ha : a<n) (hi : i<n) (avoid : i≠a)
    (f : Carried n a ds A x) (steps : Moves n i x m y) :
    ∃ C, Carried n a ds C y ∧ (C=summit ds.sum 0 a ↔ A=summit ds.sum 0 a) := by
  induction steps generalizing A with
  | none => exact ⟨A,f,Iff.rfl⟩
  | step h _ ih =>
    obtain ⟨B,g,p⟩ := arrow hn ha hi avoid f h
    obtain ⟨C,k,q⟩ := ih g
    exact ⟨C,k,q.trans p⟩

theorem avoided (ha : a<n) (hi : i<n) (nz : 0<i) : shade n a i≠a := by
  have h := shade_exit ha hi
  omega

theorem slide (hn : 2≤n) (ha : a<n) (l : d+m<n)
    (f : Carried n a ds A x) (steps : Slide n a d m x y) :
    ∃ C, Carried n a ds C y ∧ (C=summit ds.sum 0 a ↔ A=summit ds.sum 0 a) := by
  induction steps with
  | nil => exact ⟨A,f,Iff.rfl⟩
  | @step d m x y z _ s ih =>
    obtain ⟨B,g,p⟩ := ih (by omega) f
    have hi : d+1<n := by omega
    obtain ⟨C,k,q⟩ := arrows hn ha (shade_lt hi a) (avoided ha hi (by omega)) g s
    exact ⟨C,k,q.trans p⟩

theorem unsnoc (e : A++[v]=summit k 0 (a+1)) :
    A=summit k 0 a ∧ v=station k a := by
  rw [summit_snoc,Nat.zero_add] at e
  have h := congrArg List.reverse e
  rw [List.reverse_append,List.reverse_append] at h
  have u : v=station k a ∧ A.reverse=(summit k 0 a).reverse := List.cons.inj h
  exact ⟨by simpa only [List.reverse_reverse] using congrArg List.reverse u.2,u.1⟩

def NextStation (w a : ℕ) : Board → Prop
  | [] => True
  | v::_ => v=station w a

theorem barrier (hn : 2≤n) (f : Funnel n A ds B xs) (g : bounded n A)
    (t : Typed n ds B) (len : A.length=a) (r : a+ds.length<n)
    (good : stops n ts) (b : Border n a ds ts (packed xs)) :
    A=summit ds.sum 0 a ∧ NextStation ds.sum a B := by
  induction ds generalizing a A B xs ts with
  | nil =>
    cases f with
    | endAt u e =>
      have h := (summit_uniform (n:=n) (s:=0) (r:=a) 0 (by omega)).empty
        ((summit_support 0 0 a).widen (by omega))
      rw [summit_length] at h
      exact ⟨(u.empty e).trans ((congrArg nullRows len).trans h.symm),True.intro⟩
  | cons k ds ih =>
    cases f with
    | @layer _ v _ _ L C Y X cut tail =>
      rw [List.length_cons] at r
      cases ts with
      | nil => cases b
      | cons d ts =>
        obtain ⟨u,z,e,h,accepted⟩ := b.expose
        rw [packed] at e
        obtain ⟨first,rest⟩ := separate e (by
          rw [frame_size,frame_size,cut.sizeL,List.length_append,List.length_singleton,
              len,summit_length])
        have left := framed_injective k first
        have cf := (cut.support (snoc_bounded g (t.finite v (by simp)))).2
        have start : Carried n (a+1) ds C u :=
          ⟨Y,X,by rw [cut.sizeR,List.length_append,List.length_singleton,len],
            cut.second,cf,t.uncons.2,tail,rest.symm⟩
        have hd : d<n := good d (by simp)
        obtain ⟨C',⟨Z,R,cLen,_,cg,ct,ff,eq⟩,pull⟩ :=
          slide (a:=a+1) (d:=d) (m:=n-1-d) hn (by omega) (by omega) start h
        rw [eq] at accepted
        have right := pull.mp (ih ff cg ct cLen (by omega)
          (fun j p => good j (List.mem_cons_of_mem d p)) accepted).1
        rw [left,right] at cut
        rw [List.sum_cons,NextStation]
        exact unsnoc (cut.injective (cut_summit hn (r:=a+1) (by omega) _ _))
end Superatom.Bins.Prefix

namespace Superatom.Bins

structure Conveyor (n : ℕ) : Prop where
  front {a k t : ℕ} {L C : Board} : a+1<n →
    Cutting n k t (summit (k+t) 0 a++[station (k+t) a]) L C →
    L=summit k 0 (a+1) ∧ C=summit t 0 (a+1)
  demand {a : ℕ} {ds ts : List ℕ} {A : Board} {xs : List Slab} :
    a+ds.length<n → stops n ts → Typed n ds A →
    Funnel n (summit ds.sum 0 a) ds A xs → Border n a ds ts (packed xs) →
    Prefix.NextStation ds.sum a A
  ride {a i : ℕ} {ds : List ℕ} {A : Board} {xs : List Slab} :
    a<n → i<n → i≠a → Typed n ds A → Funnel n (summit ds.sum 0 a) ds A xs →
    sig n i (packed xs)=sig n i (array A) ∧ ∀ B, Up n i A B →
      ∃ ys, Funnel n (summit ds.sum 0 a) ds B ys ∧ Move n i (packed xs) (packed ys)

theorem conveyor {n : ℕ} (hn : 2≤n) : Conveyor n := by
  constructor
  · intro a k t L C h c
    have z := cut_summit hn h k t
    rw [summit_snoc (k+t) 0 a,Nat.zero_add] at z
    exact c.unique z
  · intro a ds ts A xs h g u f p
    exact (Prefix.barrier hn f ((summit_support _ 0 a).widen (by omega)) u
      (summit_length _ _ _) h g p).2
  intro a i ds A xs ha hi avoid t f
  have e : (sig n i (framed ds.sum (summit ds.sum 0 a)))=(0,0) := by
    rw [summit_frame _ ha hi,station,if_neg avoid]
  constructor
  · rw [←(fan_forwards hn _ _).same hi f.works,Prefix.frameJoin,sig_append,e]
    simp [Superatom.Layers.join]
  intro B step
  obtain ⟨ys,q⟩ := Funnel.exists hn (summit_uniform (s:=0) (r:=a) ds.sum (by omega))
    ((summit_support _ 0 a).widen (by omega)) (t.rise step hn hi)
  refine ⟨ys,q,?_⟩
  have h := step.array_move
  have u := h.after (x:=framed ds.sum (summit ds.sum 0 a)) (by
    rw [e,(h.change hn hi).1]
    exact Nat.succ_pos _)
  rw [←Prefix.frameJoin,←Prefix.frameJoin] at u
  obtain ⟨z,r,s⟩ := (fan_forwards hn _ _).goes hi f.works u
  rw [(fan_fixed n _ _).functor r q.works] at s
  exact s
end Superatom.Bins
