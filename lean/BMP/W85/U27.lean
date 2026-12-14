import BMP.W85.U26

namespace Superatom.Bins
open Stub
variable {n i j t m q a b : ℕ} {r s : Vec} {x y z v u : Wire}

theorem Moves.change (p : Moves n i x a y) (hn : 2≤n) (hi : i<n) :
    (sig n i x).1=(sig n i y).1+a ∧ (sig n i y).2=(sig n i x).2+a := by
  induction p with
  | none => exact ⟨rfl,rfl⟩
  | step f _ ih =>
    have e := f.change hn hi
    omega
end Superatom.Bins

namespace Superatom.Bins
open Stub
open Superatom.Layers (join)
variable {n i k : ℕ} {a : Vec} {A B C : Board} {ds : List ℕ}

theorem Up.reflect_support (h : Up n i A B) (q : Superatom.Bins.bounded n B) (hi : i<n) :
    Superatom.Bins.bounded n A := by
  induction h with
  | @here a b _ _ =>
    intro x hx j hj
    rcases List.mem_cons.mp hx with eq|hb
    · subst x
      have t := q (transfer n i a) (by simp) j hj
      rw [tx_far hi hj] at t
      exact t
    exact q.rest x hb j hj
  | @later a b c _ _ ih =>
    intro x hx j hj
    rcases List.mem_cons.mp hx with eq|hb
    · subst x
      exact q a (by simp) j hj
    exact ih q.rest x hb j hj

theorem Typed.fall (p : Typed n ds B) (u : Up n i A B) (hn : 2≤n) (hi : i<n) :
    Typed n ds A :=
  ⟨u.reflect_support p.finite hi,(u.dims hn hi).trans p.shape⟩
end Superatom.Bins

namespace Superatom.Bins
open Stub

inductive Shapes (n : ℕ) : ℕ → List ℕ → List Slab → Prop
  | nil {r} : Shapes n r [] []
  | cons {r ds k A xs} :
    uniform n k A → bounded n A → A.length=r+1 → Shapes n (r+1) ds xs →
      Shapes n r (k::ds) ((k,A)::xs)
variable {n i r k : ℕ} {A B C Y Z : Board} {y : Vec} {ds : List ℕ} {xs ys : List Slab}

theorem Typed.embed (t : Typed n ds Y) (hn : 2≤n) : ∃ xs, Embed n ds Y xs := by
  obtain ⟨xs,h⟩ := Funnel.exists (A:=[]) hn (by simp [uniform]) (by simp [bounded]) t
  exact ⟨xs,t,h⟩

theorem Funnel.shape (p : Funnel n A ds Y xs) (f : bounded n A)
    (g : bounded n Y) : Shapes n A.length ds xs := by
  induction p with
  | endAt => exact .nil
  | @layer A y ds k B C Y xs s _ ih =>
    obtain ⟨b,c⟩ := s.support (snoc_bounded f (g y (by simp)))
    have q := ih c g.rest
    rw [s.sizeR,List.length_append,List.length_singleton] at q
    exact .cons s.first b (by rw [s.sizeL,List.length_append,List.length_singleton]) q

theorem Embed.shape (p : Embed n ds Y xs) : Shapes n 0 ds xs :=
  p.run.shape (by simp [bounded]) p.typed.finite
end Superatom.Bins

namespace Superatom.Bins
open Stub
open Superatom.Layers (join join_assoc)

def advance (n : ℕ) (a : Vec) : Vec := fun i =>
  if i<n then a (prev n i) else a i

def raisedRows (n : ℕ) (B : Board) : Board := B.map (advance n)
variable {n i k j s r t w : ℕ} {a b : Vec} {A B C D E F : Board}

theorem advance_inside (hi : i<n) (a : Vec) : advance n a i=a (prev n i) := if_pos hi

theorem advance_next (hi : i<n) (a : Vec) : advance n a (nxt n i)=a i := by
  rw [advance_inside (nx hi),pn hi]

theorem backstep_advance (n : ℕ) (a : Vec) : backstep n (advance n a)=a := by
  funext i
  by_cases hi : i<n
  · rw [backstep_in hi,advance_next hi]
  simp [backstep,advance,hi]

theorem advance_backstep (n : ℕ) (a : Vec) : advance n (backstep n a)=a := by
  funext i
  by_cases hi : i<n
  · rw [advance_inside hi,backstep_prev hi]
  simp [backstep,advance,hi]

theorem advance_mass (n : ℕ) (a : Vec) : mass n (advance n a)=mass n a := by
  have q := backstep_mass n (advance n a)
  rw [backstep_advance] at q
  exact q.symm

theorem advance_station (h : s+1<n) (k : ℕ) :
    advance n (station k s)=station k (s+1) := by
  funext i
  by_cases hi : i<n
  · rw [advance_inside hi,station_advance h hi]
  simp [advance,station,hi,show i≠s by omega,show i≠s+1 by omega]

theorem sig_advance (hi : i<n) (A : Board) :
    sig n (nxt n i) (array (raisedRows n A))=sig n i (array A) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    change sig n (nxt n i) (row (advance n a)::array (raisedRows n A))=
      sig n i (row a::array A)
    rw [sig_cons,sig_cons,ih]
    simp only [readSign,rowPair,advance_next hi,pn hi,advance_inside hi]

theorem advance_transfer (hn : 2≤n) (hi : i<n) (p : 0<a i) :
    advance n (transfer n i a)=transfer n (nxt n i) (advance n a) := by
  have v : 0<advance n a (nxt n i) := by rw [advance_next hi];exact p
  have g := backstep_transfer hn (nx hi) v
  rw [backstep_advance,pn hi] at g
  rw [←g,advance_backstep]

theorem Up.advance (p : Up n i A B) (hn : 2≤n) (hi : i<n) :
    Up n (nxt n i) (raisedRows n A) (raisedRows n B) := by
  have h (Y : Board) : eps n (nxt n i) (raisedRows n Y)=eps n i Y := by
    rw [←sig_array,←sig_array,sig_advance hi]
  induction p with
  | @here a b le pos =>
    change Up n (nxt n i) (Superatom.Bins.advance n a::raisedRows n b)
      (Superatom.Bins.advance n (transfer n i a)::raisedRows n b)
    rw [advance_transfer hn hi pos]
    exact .here (by rw [h,pn hi,advance_inside hi]; exact le)
      (by rw [advance_next hi];exact pos)
  | later lt _ ih =>
    apply Up.later _ ih
    rw [h,pn hi,advance_inside hi]
    exact lt
end Superatom.Bins

namespace Superatom.Bins
variable {n i a r : ℕ} {ds : List ℕ} {xs : List Slab} {y : Wire}

theorem Shapes.advanceOne (p : Shapes n r ds xs) (hn : 2≤n) (hi : i<n)
    (m : Move n i (packed xs) y) : ∃ ys, Shapes n r ds ys ∧ y=packed ys := by
  induction p generalizing y with
  | nil => cases m
  | @cons r ds k A xs u f l p ih =>
    rw [packed] at m
    rcases m.locate with ⟨_,z,q,rfl⟩|⟨_,z,q,rfl⟩
    · obtain ⟨B,rfl,hit⟩ := q.frame_case
      exact ⟨(k,B)::xs,.cons (hit.2.same_size hn hi u) (hit.2.bounded f hi)
        (hit.2.length.trans l) p,rfl⟩
    obtain ⟨ys,g,rfl⟩ := ih q
    exact ⟨(k,A)::ys,.cons u f l g,rfl⟩
end Superatom.Bins

namespace Superatom.Bins
variable {n i j c : ℕ} {a : Vec} {b t v : Board}

inductive Sweep (n i : ℕ) : Board → Board → Prop
  | done {b : Board} : eps n i b=0 → Sweep n i b b
  | step {b c t : Board} : Up n i b c → Sweep n i c t → Sweep n i b t

theorem Sweep.exists (hn : 2≤n) (hi : i<n) (b : Board) : ∃ t, Sweep n i b t := by
  suffices x : ∀ m, ∀ v, eps n i v≤m → ∃ t, Sweep n i v t from x _ b le_rfl
  intro m
  induction m with
  | zero => exact fun v p => ⟨v,.done (by omega)⟩
  | succ m ih =>
    intro v p
    by_cases z : eps n i v=0
    · exact ⟨v,.done z⟩
    obtain ⟨q,u⟩ := Up.exists n i v (by omega)
    have e := Up.shift hn hi u
    obtain ⟨r,s⟩ := ih q (by omega)
    exact ⟨r,.step u s⟩
end Superatom.Bins

namespace Superatom.Bins

inductive Ladder (n : ℕ) : ℕ → ℕ → Board → Board → Prop
  | nil (i : ℕ) (b : Board) : Ladder n i 0 b b
  | step {i m b c t} : Ladder n (i+1) m b c → Sweep n (i+1) c t →
      Ladder n i (m+1) b t

inductive Triangle (n : ℕ) : ℕ → Board → Board → Prop
  | nil (b : Board) : Triangle n 0 b b
  | step {m b c t} : Triangle n m b c → Ladder n 0 m c t → Triangle n (m+1) b t
variable {n a m i : ℕ} {b c t : Board}

theorem Ladder.exists (hn : 2≤n) (hi : a+m<n) (b : Board) :
    ∃ t, Ladder n a m b t := by
  induction m generalizing a with
  | zero => exact ⟨_,.nil _ _⟩
  | succ m ih =>
    obtain ⟨c,f⟩ := ih (a:=a+1) (by omega)
    obtain ⟨t,g⟩ := Sweep.exists hn (by omega : a+1<n) c
    exact ⟨t,.step f g⟩

theorem Triangle.exists (hn : 2≤n) (hi : m≤n) (b : Board) :
    ∃ t, Triangle n m b t := by
  induction m with
  | zero => exact ⟨_,.nil _⟩
  | succ m ih =>
    obtain ⟨c,p⟩ := ih (by omega)
    obtain ⟨t,q⟩ := Ladder.exists hn (by omega : 0+m<n) c
    exact ⟨t,.step p q⟩
end Superatom.Bins

namespace Superatom.Bins

def roll (n : ℕ) (b : Board) : Board := b.map (backstep n)

def first (n : ℕ) (a : Vec) : Prop := a 0=mass n a
variable {p n i j d : ℕ} {a : Vec} {b t : Board}

theorem first.only (e : first n a) (pos : 0<i) (low : i<n) : a i=0 := by
  let z : Vec := fun j => if j=0 then a 0 else 0
  have q : ∀ j<n,z j≤a j := by
    intro j _
    by_cases k : j=0
    · simp [z,k]
    · simp [z,k]
  have m (p : ℕ) : mass (p+1) z=a 0 := by
    induction p with
    | zero => simp [z,mass]
    | succ p ih =>
      rw [mass,ih]
      simp [z]
  have w := at_mass q low
  have v : mass n z=a 0 := by
    simpa only [show n-1+1=n by omega] using m (n-1)
  have t : z i=0 := if_neg (by omega)
  unfold first at e
  omega
end Superatom.Bins

namespace Superatom.Bins

def stages (n : ℕ) : List ℕ → Board → Prop
  | [], _ => True
  | _::_, [] => False
  | d::ds, a::b => first n a ∧ ∃ t, Ladder n d (n-1-d) (roll n b) t ∧ stages n ds t

def process (n : ℕ) (b : Board) (ds : List ℕ) :=
  ∃ c, Triangle n n b c ∧ stages n ds c
end Superatom.Bins

namespace Superatom.Bins
variable {n i a r k : ℕ} {A B : Board} {x : Vec} {ds : List ℕ} {xs ys : List Slab}

theorem raised_roll (n : ℕ) (A : Board) : raisedRows n (roll n A)=A := by
  induction A with
  | nil => rfl
  | cons x A ih =>
    change advance n (backstep n x)::raisedRows n (roll n A)=_
    rw [advance_backstep,ih]

theorem raised_bound (p : bounded n A) : bounded n (raisedRows n A) := by
  intro z hz j hj
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp hz
  rw [advance,if_neg (Nat.not_lt.mpr hj)]
  exact p y h j hj

theorem Typed.raised (p : Typed n ds A) : Typed n ds (raisedRows n A) := by
  refine ⟨raised_bound p.finite,?_⟩
  rw [raisedRows,List.map_map]
  have e : mass n ∘ advance n = mass n := funext (advance_mass n)
  rw [e,p.shape]

theorem Typed.rolled (p : Typed n ds A) : Typed n ds (roll n A) := by
  constructor
  · intro z hz j hj
    obtain ⟨y,h,rfl⟩ := List.mem_map.mp hz
    rw [backstep,if_neg (Nat.not_lt.mpr hj)]
    exact p.finite y h j hj
  rw [roll,List.map_map]
  have e : mass n ∘ backstep n = mass n := funext (backstep_mass n)
  rw [e,p.shape]
end Superatom.Bins

namespace Superatom.Bins

inductive Install (n : ℕ) : ℕ → Wire → Wire → Prop
  | nil (x : Wire) : Install n 0 x x
  | step {m x y z} : Install n m x y → Slide n 0 0 m y z → Install n (m+1) x z
variable {n i a r k d m : ℕ} {A B C : Board} {ds : List ℕ} {xs ys : List Slab}
  {x y z : Wire}

theorem Moves.unique (p : Moves n i x k y) (q : Moves n i x k z) : y=z := by
  induction p generalizing z with
  | none => cases q; rfl
  | step u _ ih =>
    cases q with
    | step t g =>
      obtain rfl := u.unique t
      exact ih g

theorem Flight.done (p : Flight n i x y) (hn : 2≤n) (hi : i<n) :
    (sig n i y).1=0 := by
  have q := (Moves.change p hn hi).1
  omega

theorem Flight.unique (p : Flight n i x y) (q : Flight n i x z) : y=z := Moves.unique p q

theorem Shapes.fly (p : Shapes n r ds xs) (hn : 2≤n) (hi : i<n) :
    ∃ ys, Shapes n r ds ys ∧ Flight n i (packed xs) (packed ys) := by
  suffices f : ∀ k, ∀ zs, Shapes n r ds zs → (sig n i (packed zs)).1=k →
      ∃ ys, Shapes n r ds ys ∧ Moves n i (packed zs) k (packed ys) from f _ xs p rfl
  intro k
  induction k with
  | zero => exact fun zs v _ => ⟨zs,v,.none _⟩
  | succ k ih =>
    intro zs q e
    obtain ⟨x,t⟩ := Move.some (n:=n) (i:=i) (x:=packed zs) (by omega)
    obtain ⟨ws,w,rfl⟩ := q.advanceOne hn hi t
    have b := (t.change hn hi).1
    obtain ⟨ys,u,m⟩ := ih ws w (by omega)
    exact ⟨ys,u,.step t m⟩

theorem Slide.unique (p : Slide n a d m x y) (q : Slide n a d m x z) : y=z := by
  induction p generalizing z with
  | nil => cases q; rfl
  | step _ s ih =>
    cases q with
    | step t u =>
      obtain rfl := ih t
      exact s.unique u
end Superatom.Bins

namespace Superatom.Bins

theorem Funnel.no_layers {n : ℕ} {A B : Board} {xs : List Slab}
    (h : Funnel n A [] B xs) : xs=[] := by
  cases h
  rfl

theorem first_station (hn : 0<n) (k : ℕ) : first n (station k 0) := by
  rw [first,station_count,if_pos hn]
  rfl

theorem Border.next {n a t : ℕ} {A : Board} {x y : Wire}
    (l : A.length=a+1) (k : ℕ)
    (z : Slide n (a+1) t (n-1-t) x y) (ds ts : List ℕ) :
    Border n a (k::ds) (t::ts) (framed k A++x) ↔
      A=summit k 0 (a+1) ∧ Border n (a+1) ds ts y := by
  constructor
  · intro b
    obtain ⟨u,v,e,p,q⟩ := b.expose
    obtain ⟨left,rfl⟩ := separate e (by rw [frame_size,frame_size,summit_length,l])
    rw [z.unique p]
    exact ⟨framed_injective _ left,q⟩
  rintro ⟨rfl,b⟩
  exact .head z b

theorem Install.unique {n m : ℕ} {x y z : Wire} (p : Install n m x y) (q : Install n m x z) :
    y=z := by
  induction p generalizing z with
  | nil => cases q; rfl
  | step _ s ih =>
    cases q with
    | step t u =>
      obtain rfl := ih t
      exact s.unique u
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (join)

def turnHead (n : ℕ) : ℕ → Vec → Vec
  | 0, v => v
  | a+1, v => turnHead n a (advance n v)

def rotor (n : ℕ) : ℕ → Board → Board
  | 0, A => A
  | a+1, A => rotor n a (raisedRows n A)

structure PackedAt (n a : ℕ) (ds : List ℕ) (A : Board) (x : Wire) : Prop where
  typeA : Typed n ds A
  witness : ∃ xs, Funnel n (summit ds.sum 0 a) ds (rotor n a A) xs ∧ x=packed xs
variable {n a i s d m k : ℕ} {ds ts : List ℕ} {x y : Wire}
  {A B : Board} {v w : Vec} {xs : List Slab}

theorem rotor_cons (n a : ℕ) (v : Vec) (A : Board) :
    rotor n a (v::A)=turnHead n a v::rotor n a A := by
  induction a generalizing v A with
  | zero => rfl
  | succ a ih =>
    change rotor n a (advance n v::raisedRows n A)=_
    exact ih _ _

theorem turnHead_inj (h : turnHead n a v=turnHead n a w) : v=w := by
  induction a generalizing v w with
  | zero => exact h
  | succ a ih =>
    rw [turnHead,turnHead] at h
    simpa only [backstep_advance] using congrArg (backstep n) (ih h)

theorem turnHead_at (h : s+a<n) (k : ℕ) : turnHead n a (station k s)=station k (s+a) := by
  induction a generalizing s with
  | zero => rfl
  | succ a ih =>
    rw [turnHead,advance_station (n:=n) (s:=s) (by omega),ih (s:=s+1) (by omega),
      show s+1+a=s+(a+1) by omega]

theorem Typed.turn (h : Typed n ds A) (a : ℕ) : Typed n ds (rotor n a A) := by
  induction a generalizing A with
  | zero => exact h
  | succ a ih => exact ih h.raised

theorem Up.turn (h : Up n i A B) (hn : 2≤n) (hi : i<n) (a : ℕ) :
    Up n (shade n a i) (rotor n a A) (rotor n a B) := by
  induction a generalizing A B i with
  | zero => exact h
  | succ a ih => exact ih (h.advance hn hi) (nx hi)

theorem sig_turn (hi : i<n) (a : ℕ) (A : Board) :
    sig n (shade n a i) (array (rotor n a A))=sig n i (array A) := by
  induction a generalizing A i with
  | zero => rfl
  | succ a ih => exact (ih (nx hi) (raisedRows n A)).trans (sig_advance hi A)

theorem PackedAt.following (gate : Conveyor n) (p : PackedAt n a ds A x)
    (hn : 2≤n) (ha : a<n) (hi : i<n) (pos : 0<i) :
    sig n (shade n a i) x = sig n i (array A) ∧
    ∀ B, Up n i A B → ∃ y, PackedAt n a ds B y ∧ Move n (shade n a i) x y := by
  obtain ⟨xs,f,rfl⟩ := p.witness
  have avoid : shade n a i≠a := by have := shade_exit ha hi;omega
  obtain ⟨h,u⟩ := gate.ride ha (shade_lt hi a) avoid (p.typeA.turn a) f
  refine ⟨h.trans (sig_turn hi a A),?_⟩
  intro B z
  obtain ⟨ys,q,v⟩ := u _ (z.turn hn hi a)
  exact ⟨_,⟨p.typeA.rise z hn hi,ys,q,rfl⟩,v⟩

theorem PackedAt.flight (gate : Conveyor n) (p : PackedAt n a ds A x) (hn : 2≤n)
    (ha : a<n) (hi : i<n) (pos : 0<i) (z : Sweep n i A B) :
    ∃ y, PackedAt n a ds B y ∧ Flight n (shade n a i) x y := by
  induction z generalizing x with
  | done stop =>
    refine ⟨x,p,?_⟩
    rw [Flight,(PackedAt.following gate p hn ha hi pos).1,sig_array,stop]
    exact .none _
  | step b _ ih =>
    obtain ⟨y,q,mv⟩ := (PackedAt.following gate p hn ha hi pos).2 _ b
    obtain ⟨w,r,u⟩ := ih q
    refine ⟨w,r,?_⟩
    rw [Flight,(mv.change hn (shade_lt hi a)).1]
    exact .step mv u

theorem PackedAt.ascend (gate : Conveyor n) (p : PackedAt n a ds A x) (hn : 2≤n)
    (ha : a<n) (h : d+m<n) (z : Ladder n d m A B) :
    ∃ y, PackedAt n a ds B y ∧ Slide n a d m x y := by
  induction z generalizing x with
  | nil => exact ⟨_,p,.nil _ _⟩
  | @step i m A B C _ s ih =>
    obtain ⟨y,q,t⟩ := ih p (by omega)
    obtain ⟨w,r,u⟩ := PackedAt.flight gate q hn ha (by omega : i+1<n) (by omega) s
    exact ⟨_,r,.step t u⟩

theorem PackedAt.initialize (gate : Conveyor n) (p : PackedAt n 0 ds A x) (hn : 2≤n)
    (h : m≤n) (z : Triangle n m A B) :
    ∃ y, PackedAt n 0 ds B y ∧ Install n m x y := by
  induction z generalizing x with
  | nil => exact ⟨_,p,.nil _⟩
  | step _ s ih =>
    obtain ⟨y,q,t⟩ := ih p (by omega)
    obtain ⟨w,r,u⟩ := PackedAt.ascend gate q hn (by omega) (by omega) s
    exact ⟨_,r,.step t u⟩
end Superatom.Bins

namespace Superatom.Bins
variable {n a k d : ℕ} {ds ts : List ℕ} {x y : Wire} {A B : Board}
  {v : Vec} {xs : List Slab}

theorem PackedAt.must (gate : Conveyor n) (p : PackedAt n a (k::ds) (v::A) x) (hn : 2≤n)
    (l : a+(k::ds).length<n) (g : stops n ts) (b : Border n a (k::ds) ts x) :
    first n v := by
  obtain ⟨xs,f,rfl⟩ := p.witness
  have ha : 0+a<n := by omega
  have j := gate.demand l g (p.typeA.turn a) f b
  rw [rotor_cons,Prefix.NextStation] at j
  have r := turnHead_at (s:=0) ha (k::ds).sum
  rw [Nat.zero_add] at r
  have z : v=station (k::ds).sum 0 := turnHead_inj (j.trans r.symm)
  rw [z]
  exact first_station (by omega) _

theorem PackedAt.peel (gate : Conveyor n) (p : PackedAt n a (k::ds) (v::A) x) (_hn : 2≤n)
    (ha : a+1<n) (h : first n v) :
    ∃ y, PackedAt n (a+1) ds (roll n A) y ∧ x=framed k (summit k 0 (a+1))++y := by
  have z : v=station (k+ds.sum) 0 := by
    funext i
    by_cases e : i=0
    · rw [e,station,if_pos rfl]
      exact Eq.trans h p.typeA.uncons.1
    rw [station,if_neg e]
    by_cases b : i<n
    · exact h.only (by omega) b
    exact p.typeA.finite v (by simp) _ (by omega)
  have u := p.typeA.uncons.2.rolled
  obtain ⟨xs,f,rfl⟩ := p.witness
  rw [rotor_cons,z,turnHead_at (n:=n) (a:=a) (s:=0) (by omega : 0+a<n),
    Nat.zero_add,List.sum_cons] at f
  cases f with
  | @layer _ _ _ _ L C V ys cut q =>
    obtain ⟨rfl,rfl⟩ := gate.front ha cut
    refine ⟨packed ys,⟨u,ys,?_,rfl⟩,rfl⟩
    rw [rotor,raised_roll]
    exact q

theorem PackedAt.check (gate : Conveyor n) (p : PackedAt n a ds A x) (hn : 2≤n)
    (l : a+ds.length<n) (g : stops n ts) (same : ds.length=ts.length) :
    Border n a ds ts x ↔ stages n ts A := by
  induction ts generalizing a ds x A with
  | nil =>
    cases ds with
    | cons => simp at same
    | nil =>
      obtain ⟨xs,f,rfl⟩ := p.witness
      rw [f.no_layers]
      exact ⟨fun _ => True.intro,fun _ => .nil⟩
  | cons d ts ih =>
    cases ds with
    | nil => simp at same
    | cons k ds =>
      cases A with
      | nil => have e := p.typeA.length; simp at e
      | cons v A =>
        rw [List.length_cons,List.length_cons] at same
        have h0 : Border n a (k::ds) (d::ts) x → first n v := PackedAt.must gate p hn l g
        rw [List.length_cons] at l
        have hd := g d (by simp)
        have ok : d+(n-1-d)<n := by omega
        have tail : stops n ts := fun j hj => g j (List.mem_cons_of_mem _ hj)
        have onward (h : first n v) {C : Board} (t : Ladder n d (n-1-d) (roll n A) C) :
            Border n a (k::ds) (d::ts) x ↔ stages n ts C := by
          obtain ⟨u,q,eq⟩ := PackedAt.peel gate p hn (by omega) h
          obtain ⟨w,r,s⟩ := PackedAt.ascend gate q hn (by omega) ok t
          rw [eq,Border.next (summit_length k 0 (a+1)) k s,ih r (by omega) tail (by omega)]
          exact ⟨fun a => a.2,fun a => ⟨rfl,a⟩⟩
        rw [stages]
        constructor
        · intro b
          have z := h0 b
          obtain ⟨C,t⟩ := Ladder.exists hn ok (roll n A)
          exact ⟨z,C,t,(onward z t).mp b⟩
        rintro ⟨z,C,t,w⟩
        exact (onward z t).mpr w

theorem board_border (gate : Conveyor n) (e : Embed n ds A xs) (hn : 2≤n)
    (l : ds.length<n) (g : stops n ts) (same : ds.length=ts.length) :
    (∃ y, Install n n (packed xs) y ∧ Border n 0 ds ts y) ↔ process n A ts := by
  have start : PackedAt n 0 ds A (packed xs) := ⟨e.typed,xs,e.run,rfl⟩
  constructor
  · rintro ⟨y,s,b⟩
    obtain ⟨C,t⟩ := Triangle.exists hn (Nat.le_refl n) A
    obtain ⟨z,q,h⟩ := PackedAt.initialize gate start hn (Nat.le_refl n) t
    rw [s.unique h] at b
    exact ⟨C,t,(PackedAt.check gate q hn (by omega) g same).mp b⟩
  rintro ⟨C,t,w⟩
  obtain ⟨z,q,h⟩ := PackedAt.initialize gate start hn (Nat.le_refl n) t
  exact ⟨z,h,(PackedAt.check gate q hn (by omega) g same).mpr w⟩
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Facet fixedAt insertion)
open Symbol

def fall (a : ℕ) : ℕ → ℕ → List ℤ
  | _,0 => []
  | b,m+1 => fall a (b+1) m++[(a:ℤ)+b+1]

def stepsIn : ℕ → List ℤ
  | 0 => []
  | m+1 => stepsIn m ++ fall 0 0 m

def recital (n : ℕ) : ℕ → List ℕ → Panels → List Symbol
  | a,t::ts,G::D => G.map (fixedAt ((a:ℤ)+1)) ++
      ((fall (a+1) t (n-1-t)).map Symbol.cmp ++ recital n (a+1) ts D)
  | _,_,_ => []

theorem fall_letters (a b m : ℕ) :
    (fall a b m).map Symbol.cmp = descentWord ((a:ℤ)+b+m+1) m := by
  induction m generalizing b with
  | zero => rfl
  | succ m ih =>
    rw [fall,List.map_append,ih,descentWord]
    simp only [List.map_cons,List.map_nil,Int.natCast_succ]
    rw [show (a:ℤ)+(b+1)+m+1=a+b+(m+1)+1 by omega,
        show (a:ℤ)+b+(m+1)+1-1-m=a+b+1 by omega]

theorem steps_equal (n : ℕ) : (stepsIn n).map Symbol.cmp=insertion n := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [stepsIn,List.map_append,ih,fall_letters,insertion]
    simp
end Superatom.Bins

namespace Superatom.Bins
variable {n i : ℕ}

theorem shade_mod (a : ℕ) (hi : i<n) : ((a:ℤ)+i)%n=(shade n a i:ℤ) := by
  induction a generalizing i with
  | zero =>
    rw [shade,Int.natCast_zero,Int.zero_add,Int.emod_eq_of_lt (by omega) (by omega)]
  | succ a ih =>
    rw [shade,←ih (nx hi),Int.natCast_succ]
    by_cases h : i+1<n
    · rw [nxt,if_pos h,Int.natCast_succ,show (a:ℤ)+1+i=a+(i+1) by omega]
    rw [nxt,if_neg h,Int.natCast_zero,Int.add_zero,
      show (a:ℤ)+1+i=a+n by omega,Int.add_emod_right]
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Facet fixedAt insertion)

abbrev Typeface := ℕ → List ℕ → List Slab → Panels → Prop

structure Register (n : ℕ) (R : Typeface) : Prop where
  put {a : ℕ} {ds : List ℕ} {xs : List Slab} : Shapes n a ds xs →
    ∃ D, R a ds xs D ∧ D.length=ds.length
  factor {a k : ℕ} {ds : List ℕ} {A : Board} {xs : List Slab} {D : Panels} :
    a+(k::ds).length<n → R a (k::ds) ((k,A)::xs) D →
    ∃ H E, D=H::E ∧ R (a+1) ds xs E ∧
      ∀ tail, Possible n (H.map (fixedAt (a+1:ℕ)) ++ tail) origin ↔
        A=summit k 0 (a+1) ∧ Possible n tail origin
  touch {a i : ℕ} {s : ℤ} {ds : List ℕ} {xs ys : List Slab} {D E : Panels} :
    R a ds xs D → R a ds ys E → Flight n i (packed xs) (packed ys) →
    i<n → s%n=(i:ℤ) → a+ds.length<n →
    ∀ {ts : List ℕ}, ds.length=ts.length → ∀ P : List ℤ,
    Possible n (Symbol.cmp s::(P.map Symbol.cmp ++ recital n a ts D)) origin ↔
    Possible n (P.map Symbol.cmp ++ recital n a ts E) origin
variable {n a t b m : ℕ} {R : Typeface} {ds ts : List ℕ} {xs : List Slab} {D : Panels}

theorem Register.scan (G : Register n R) (hn : 2≤n)
    (p : Shapes n a ds xs) (q : R a ds xs D) (l : a+ds.length<n)
    (h : ds.length=ts.length) (top : b+m<n) (P : List ℤ) :
    ∃ ys E, Shapes n a ds ys ∧ R a ds ys E ∧ Slide n t b m (packed xs) (packed ys) ∧
    (Possible n ((fall t b m++P).map Symbol.cmp++recital n a ts D) origin ↔
      Possible n (P.map Symbol.cmp++recital n a ts E) origin) := by
  induction m generalizing b P with
  | zero => exact ⟨xs,D,p,q,.nil _ _,Iff.rfl⟩
  | succ m ih =>
    obtain ⟨ws,F,w,v,z,r⟩ := ih (b:=b+1) (by omega) (((t:ℤ)+b+1)::P)
    have hi : b+1<n := by omega
    have e : ((t:ℤ)+b+1)%n=(shade n t (b+1):ℤ) := by
      rw [←shade_mod t hi,Int.natCast_succ,←Int.add_assoc]
    obtain ⟨ys,g,f⟩ := w.fly hn (shade_lt hi t)
    obtain ⟨E,u,_⟩ := G.put g
    refine ⟨ys,E,g,u,.step z f,?_⟩
    rw [fall,List.append_assoc]
    exact r.trans (G.touch v u f (shade_lt hi t) e l h P)

theorem Register.start (G : Register n R) (hn : 2≤n)
    (p : Shapes n a ds xs) (q : R a ds xs D) (l : a+ds.length<n)
    (h : ds.length=ts.length) (le : m≤n) (P : List ℤ) :
    ∃ ys E, Shapes n a ds ys ∧ R a ds ys E ∧ Install n m (packed xs) (packed ys) ∧
    (Possible n ((stepsIn m++P).map Symbol.cmp++recital n a ts D) origin ↔
      Possible n (P.map Symbol.cmp++recital n a ts E) origin) := by
  induction m generalizing P with
  | zero => exact ⟨xs,D,p,q,.nil _,Iff.rfl⟩
  | succ m ih =>
    obtain ⟨ws,F,w,v,z,r⟩ := ih (by omega) (fall 0 0 m++P)
    obtain ⟨ys,E,g,u,f,s⟩ := G.scan (t:=0) (b:=0) (m:=m) hn w v l h (by omega) P
    refine ⟨ys,E,g,u,.step z f,?_⟩
    rw [stepsIn,List.append_assoc]
    exact r.trans s

theorem Register.eliminate (G : Register n R) (hn : 2≤n)
    (p : Shapes n a ds xs) (q : R a ds xs D) (l : a+ds.length<n)
    (h : ds.length=ts.length) (gs : stops n ts) :
    Possible n (recital n a ts D) origin ↔ Border n a ds ts (packed xs) := by
  induction ds generalizing a xs D ts with
  | nil =>
    cases ts with
    | cons => simp at h
    | nil =>
      cases p
      cases D <;> exact ⟨fun _ => .nil,fun _ => True.intro⟩
  | cons k ds ih =>
    cases ts with
    | nil => simp at h
    | cons t ts =>
      cases p with
      | @cons _ _ _ A zs _ _ e z =>
        obtain ⟨H,F,rfl,v,first⟩ := G.factor l q
        rw [List.length_cons] at l
        rw [List.length_cons,List.length_cons] at h
        have ht : t<n := gs _ (by simp)
        have hs : stops n ts := fun i y => gs i (List.mem_cons_of_mem t y)
        have bound : t+(n-1-t)<n := by omega
        obtain ⟨ys,E,w,u,r,s⟩ := G.scan (t:=a+1) hn z v (by omega)
          (by omega : ds.length=ts.length) bound []
        rw [List.append_nil,List.map_nil,List.nil_append] at s
        have next := ih w u (by omega) (by omega : ds.length=ts.length) hs
        rw [recital,←Int.natCast_succ,first,s,next,packed,Border.next e k r]

theorem Register.fixed (G : Register n R) (hn : 2≤n)
    (p : Shapes n 0 ds xs) (l : ds.length<n) :
    ∃ D : Panels, D.length=ds.length ∧ R 0 ds xs D ∧
      ∀ ts : List ℕ, ds.length=ts.length → stops n ts →
      (Possible n (insertion n ++ recital n 0 ts D) origin ↔
        ∃ y, Install n n (packed xs) y ∧ Border n 0 ds ts y) := by
  obtain ⟨D,q,c⟩ := G.put p
  refine ⟨D,c,q,?_⟩
  intro ts h g
  obtain ⟨ys,E,w,u,r,s⟩ := G.start hn p q (by omega) h (Nat.le_refl n) []
  rw [List.append_nil,steps_equal,List.map_nil,List.nil_append] at s
  rw [s,G.eliminate hn w u (by omega) h g]
  constructor
  · exact fun b => ⟨_,r,b⟩
  rintro ⟨y,z,b⟩
  rwa [r.unique z]

theorem board_tape {Y : Board} (gate : Conveyor n) (G : Register n R)
    (hn : 2≤n) (t : Typed n ds Y) (l : ds.length<n) :
    ∃ D : Panels, D.length=ds.length ∧
      ∀ ts : List ℕ, ds.length=ts.length → stops n ts →
      (Possible n (insertion n ++ recital n 0 ts D) origin ↔ process n Y ts) := by
  obtain ⟨xs,e⟩ := t.embed hn
  obtain ⟨D,lengthD,_,give⟩ := G.fixed hn e.shape l
  refine ⟨D,lengthD,?_⟩
  intro ts b h
  exact (give ts b h).trans (board_border gate e hn l h b)

def tracks (n : ℕ) : Prop :=
  ∀ {i : ℕ} {ds : List ℕ} {A B : Board} {xs ys : List Slab},
    Embed n ds A xs → Embed n ds B ys → i<n → Hit n i ds.sum A B →
    Move n i (packed xs) (packed ys) ∧
      sig n i (framed ds.sum B)=sig n i (packed ys)

def traffic (n : ℕ) (R : Typeface) : Prop :=
  ∀ {i : ℕ} {ds ts : List ℕ} {xs ys : List Slab} {D E : Panels},
    R 0 ds xs D → R 0 ds ys E → i<n → ds.length<n → ds.length=ts.length →
    Move n i (packed xs) (packed ys) → (0<i ∨ 0<(sig n i (packed ys)).1) →
    (Possible n (insertion n ++ recital n 0 ts D) origin ↔
      Possible n (insertion n ++ recital n 0 ts E) origin)

def gateDeep (n : ℕ) : Prop :=
  ∀ {i : ℕ} {ds ts : List ℕ} {A B : Board}, Typed n ds A → i<n →
    ds.length<n → Up n i A B → (0<i ∨ ds.sum<eps n i B) →
    stops n ts → ds.length=ts.length → (process n A ts ↔ process n B ts)

theorem board_deep (gate : Conveyor n) (G : Register n R)
    (hn : 2≤n) (move : tracks n) (pass : traffic n R) : gateDeep n := by
  intro i ds ts A B u hi l m deep g h
  obtain ⟨aslab,a⟩ := u.embed hn
  obtain ⟨bslab,b⟩ := (u.rise m hn hi).embed hn
  obtain ⟨D,_,ra,f⟩ := G.fixed hn a.shape l
  obtain ⟨E,_,rb,j⟩ := G.fixed hn b.shape l
  have hit : Hit n i ds.sum A B := by
    refine ⟨?_,m⟩
    rw [m.shift hn hi,stockAt]
    split <;> omega
  obtain ⟨s,c⟩ := move a b hi hit
  have nz : 0<i ∨ 0<(sig n i (packed bslab)).1 := by
    rw [←c,sig_frame,stockAt]
    split <;> omega
  have lft := (f ts h g).trans (board_border gate a hn l g h)
  have rgt := (j ts h g).trans (board_border gate b hn l g h)
  exact lft.symm.trans ((pass ra rb hi l h s nz).trans rgt)
end Superatom.Bins
