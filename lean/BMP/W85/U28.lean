import BMP.W85.U27

namespace Superatom.Bins
open Stub

def blend (m q : ℕ) (x y : Vec) : Vec := fun j => x j*(m-q)+y j*q
variable {n i j t m q a b : ℕ} {r s : Vec} {x y z v u : Wire}

theorem Moves.add (p : Moves n i x a y) (q : Moves n i y b z) :
    Moves n i x (a+b) z := by
  induction p with
  | none => rw [Nat.zero_add];exact q
  | step f _ ih =>
    rw [Nat.succ_add]
    exact .step f (ih q)

theorem Moves.earlier (p : Moves n i x a y) (hn : 2≤n) (hi : i<n)
    (l : (sig n i z).1≤(sig n i x).2) : Moves n i (x++z) a (y++z) := by
  induction p with
  | none => exact .none _
  | step f _ ih =>
    have e := f.change hn hi
    exact .step (f.earlier l) (ih (by omega))

theorem Moves.after (p : Moves n i x a y) (hn : 2≤n) (hi : i<n)
    (l : (sig n i z).2+a≤(sig n i x).1) : Moves n i (z++x) a (z++y) := by
  induction p with
  | none => exact .none _
  | step f _ ih =>
    have e := f.change hn hi
    exact .step (f.after (by omega)) (ih (by omega))

theorem Moves.lift {R : Link} (p : Moves n i x a y) (hi : i<n)
    (f : Forwards n R) (r : R x u) : ∃ v, R y v ∧ Moves n i u a v := by
  induction p generalizing u with
  | none => exact ⟨_,r,.none _⟩
  | step g _ ih =>
    obtain ⟨w,h,t⟩ := f.goes hi r g
    obtain ⟨v,l,s⟩ := ih h
    exact ⟨v,l,.step t s⟩

theorem Moves.sameTarget {R : Link} {k l : ℕ} (p : Moves n i x a y) (hi : i<n)
    (f : Forwards n R) (e : Fixed R k l) (r : R x u) (s : R y v) :
    Moves n i u a v := by
  obtain ⟨_,w,t⟩ := p.lift hi f r
  rw [←e.functor w s]
  exact t

theorem blend_begin (m : ℕ) (r s : Vec) : blend m 0 r s=times m r := by
  funext j;simp [blend,times]

theorem blend_end (m : ℕ) (r s : Vec) : blend m m r s=times m s := by
  funext j;simp [blend,times]

theorem blend_step (hn : 2≤n) (hi : i<n) (pos : 0<r i) (small : q<m) :
    Take n i (row (blend m q r (transfer n i r))) (row (blend m (q+1) r (transfer n i r))) := by
  have lo : 0<blend m q r (transfer n i r) i :=
    Nat.add_pos_left (Nat.mul_pos pos (by omega : 0<m-q)) _
  have eq : transfer n i (blend m q r (transfer n i r))=blend m (q+1) r (transfer n i r) := by
    funext j
    have x := tx hn hi lo j
    have y := tx hn hi pos j
    have e : m-q=m-(q+1)+1 := by omega
    have v : blend m q r (transfer n i r) j =
        r j*(m-(q+1))+r j+transfer n i r j*q := by
      rw [blend,e,Nat.mul_succ]
    rw [v] at x
    rw [show blend m (q+1) r (transfer n i r) j =
        r j*(m-(q+1))+transfer n i r j*(q+1) from rfl, Nat.mul_succ]
    omega
  rw [←eq]
  exact .act lo

theorem Take.power {g h : Stub} (p : Take n i g h) (hn : 2≤n) (hi : i<n)
    (m : ℕ) : Moves n i [stretch m g] m [stretch m h] := by
  cases p with
  | @act r pos =>
    let s := transfer n i r
    have path : ∀ b q : ℕ, q+b=m →
        Moves n i [row (blend m q r s)] b [row (times m s)] := by
      intro b
      induction b with
      | zero =>
        intro q e
        have h : q=m := by omega
        rw [h,blend_end]
        exact .none _
      | succ b ih =>
        intro q e
        exact .step (.first (by simp [sig_nil]) (blend_step hn hi pos (q:=q) (m:=m) (by omega)))
          (ih (q+1) (by omega))
    have x := path m 0 (Nat.zero_add _)
    rw [blend_begin] at x
    exact x

theorem Move.power (p : Move n i x y) (hn : 2≤n) (hi : i<n) (m : ℕ) :
    Moves n i (dilate m x) m (dilate m y) := by
  induction p with
  | @first a b u h t =>
    refine (t.power hn hi m).earlier (z:=dilate m u) hn hi ?_
    change (sig n i (dilate m u)).1 ≤ (sig n i (dilate m [a])).2
    rw [sig_dilate,sig_dilate,sig_one]
    exact Nat.mul_le_mul_left m h
  | @later a u v h t ih =>
    refine ih.after (z:=dilate m [a]) hn hi ?_
    rw [sig_dilate,sig_dilate,sig_one]
    have l := Nat.mul_le_mul_left m (show (readSign n i a).2+1≤(sig n i u).1 from h)
    rw [Nat.mul_succ] at l
    exact l

theorem Moves.power (p : Moves n i x a y) (hn : 2≤n) (hi : i<n) (m : ℕ) :
    Moves n i (dilate m x) (m*a) (dilate m y) := by
  induction p with
  | none => rw [Nat.mul_zero];exact .none _
  | step f _ ih =>
    rw [Nat.mul_succ,Nat.add_comm]
    exact (f.power hn hi m).add ih
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Weight NN Record Alter Pure height net letter coherent)

def label (n i : ℕ) (A : Board) : Record :=
  .cell A.length (weightOf A) (sig n i (framed 1 A))
variable {n i j : ℕ} {s : ℤ} {A B : Board} {x y : Wire}

theorem label_pure (hi : i<n) (e : s%n=(i:ℤ)) (u : Pure (sig n i (framed 1 A))) :
    coherent n s (label n i A) := ⟨weight_nn A,weight_balance hi e A,u⟩

theorem Move.tallies (h : Move n i x y) (hn : 2≤n) (hi : i<n) (j : ℕ) :
    tally j y+dot i j=tally j x+dot (prev n i) j := by
  induction h with
  | first _ t =>
    cases t with
    | act p =>
      have q := tx hn hi p j
      simp only [tally,units];omega
  | later _ _ ih => simp only [tally];omega

theorem Hit.weight (h : Hit n i 1 A B) (hn : 2≤n) (hi : i<n) (e : s%n=(i:ℤ)) :
    weightOf B=Superatom.Layers.transfer n s 1 (weightOf A) := by
  obtain ⟨l,r⟩ := at_color hi e
  funext j
  rw [Superatom.Layers.transfer,l,r]
  by_cases neg : j<0
  · rw [if_neg (by omega : j≠(prev n i:ℤ)),if_neg (by omega : j≠(i:ℤ))]
    simp [weightOf,neg]
  let z := j.toNat
  have eq : j=(z:ℤ) := by unfold z;omega
  have q := h.move.tallies hn hi z
  rw [frame_tally,frame_tally] at q
  rw [eq,weight_nat,weight_nat]
  simp only [dot] at q
  split at q <;> split at q <;> split <;> split <;> omega

theorem Hit.alter (h : Hit n i 1 A B) (hn : 2≤n) (hi : i<n) (e : s%n=(i:ℤ)) :
    Alter n s (label n i A) (label n i B) := by
  obtain ⟨a,b⟩ := h.move.change hn hi
  have z : sig n i (framed 1 B)=
      ((sig n i (framed 1 A)).1-1,(sig n i (framed 1 A)).2+1) :=
    Prod.ext (by dsimp only;omega) b
  rw [label,label,h.2.length,h.weight hn hi e,z]
  exact .one _ (by omega)
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Record raw count Edit Journey join raw_cons)

inductive Break
  | still (s : ℤ)
  | block (r : ℕ)

inductive Spell (n i : ℕ) : List Break → Wire → List Record → Prop
  | nil : Spell n i [] [] []
  | pause {p x u} (s : ℤ) : Spell n i p x u → Spell n i (.still s::p) x (.rest s::u)
  | cons {p x u r} {A : Board} : A.length=r → Spell n i p x u →
      Spell n i (.block r::p) (framed 1 A++x) (label n i A::u)
variable {n i a : ℕ} {s : ℤ} {p : List Break} {x y : Wire} {u v w : List Record}

theorem Spell.measures (d : Spell n i p x u) : raw u=sig n i x := by
  induction d with
  | nil => rfl
  | pause s _ ih => rw [raw_cons,ih];simp [_root_.Superatom.Layers.count,join]
  | @cons _ x _ _ A _ _ ih =>
    exact (congrArg (join (sig n i (framed 1 A))) ih).trans
      (sig_append n i (framed 1 A) x).symm

theorem Spell.unique (d : Spell n i p x u) (e : Spell n i p x v) : u=v := by
  induction d generalizing v with
  | nil => cases e;rfl
  | pause s _ ih =>
    cases e with
    | pause _ f => rw [ih f]
  | @cons p x u r A l _ ih =>
    have elim : ∀ {y v}, Spell n i (.block r::p) y v →
        ∃ (B : Board) (z : Wire) (w : List Record), B.length=r ∧ y=framed 1 B++z ∧ v=label n i B::w ∧ Spell n i p z w := by
      intro y v q
      cases q with
      | cons t f => exact ⟨_,_,_,t,rfl,rfl,f⟩
    obtain ⟨B,z,w,t,a,rfl,f⟩ := elim e
    obtain ⟨b,rfl⟩ := separate a (by rw [frame_size,frame_size,l,t])
    obtain rfl := framed_injective 1 b
    rw [ih f]

theorem Spell.one (d : Spell n i p x u) (m : Move n i x y)
    (hn : 2≤n) (hi : i<n) (e : s%n=(i:ℤ)) :
    ∃ v, Spell n i p y v ∧ Edit n s u v := by
  induction d generalizing y with
  | nil => cases m
  | pause t h ih =>
    obtain ⟨v,q,z⟩ := ih m
    have l := m.change hn hi
    exact ⟨_,.pause t q,.right (by rw [h.measures];simp only [_root_.Superatom.Layers.count];omega) z⟩
  | @cons p x u r A l h ih =>
    rcases m.locate with ⟨le,z,a,rfl⟩|⟨lt,z,a,rfl⟩
    · obtain ⟨B,rfl,b⟩ := a.frame_case
      exact ⟨_,.cons (b.2.length.trans l) h,.left
        (by rw [h.measures];exact le) (b.alter hn hi e)⟩
    obtain ⟨v,q,z⟩ := ih a
    exact ⟨_,.cons l q,.right (by rw [h.measures];exact lt) z⟩

theorem prepend_edit {l s : ℤ} (h : Edit l s u v) (r : Journey l s v a w) :
    Journey l s u (a+1) w := by
  induction r generalizing u with
  | start => exact .extend (.start _) h
  | extend _ t ih => exact .extend (ih h) t

theorem Spell.travel (d : Spell n i p x u) (m : Moves n i x a y)
    (hn : 2≤n) (hi : i<n) (e : s%n=(i:ℤ)) (g : Spell n i p y v) :
    Journey n s u a v := by
  induction m generalizing u with
  | none =>
    rw [d.unique g]
    exact .start _
  | step t _ ih =>
    obtain ⟨w,q,h⟩ := d.one t hn hi e
    exact prepend_edit h (ih q g)
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Multiple)

def chips (n r : ℕ) : ℕ → Link
  | 0 => eraseWire r
  | k+1 => followed (wiring n 1 k r) (side (copyWire (r+1)) (chips n r k))

def series : List Board → Wire
  | [] => []
  | a::b => framed 1 a++series b
variable {n r k i d : ℕ} {A B : Board} {xs : List Board} {s : ℤ}

theorem null_good (n r : ℕ) : uniform n 0 (nullRows r) := by
  intro a h
  have z := (List.mem_replicate.mp h).2
  rw [z]
  induction n with
  | zero => rfl
  | succ n ih => rw [mass,ih]

theorem chips_fixed (n r k : ℕ) : Fixed (chips n r k) (r+1) ((r+1)*k) := by
  induction k with
  | zero => rw [Nat.mul_zero];exact erase_fixed r
  | succ k ih =>
    have z := (copy_fixed (r+1)).both ih
    rw [show r+1+(r+1)=2*r+2 by omega] at z
    rw [Nat.mul_succ,Nat.add_comm ((r+1)*k)]
    exact (wiring_fixed n 1 k r).follow z

theorem chips_forwards (hn : 2≤n) (r k : ℕ) : Forwards n (chips n r k) := by
  induction k with
  | zero => exact erase_forwards hn r
  | succ k ih =>
    exact (wiring_forwards hn 1 k r).follow ((copy_forwards n (r+1)).both ih)

theorem Carve.wired (p : Carve n k A xs) (f : bounded n A) :
    chips n A.length k (framed k A) (series xs) := by
  induction p with
  | endAt u => exact ⟨congrArg (framed 0) (u.empty f),rfl⟩
  | @beginAt k A B C xs cut _ ih =>
    have m := ih (cut.support f).2
    rw [cut.sizeR] at m
    have y : copyWire (A.length+1) (framed 1 B) (framed 1 B) :=
      ⟨by rw [frame_size,cut.sizeL],rfl⟩
    rw [chips,show framed (k+1) A=framed (1+k) A by rw [Nat.add_comm]]
    exact ⟨_,cut.runs,⟨_,_,_,_,rfl,rfl,y,m⟩⟩

theorem Carve.reading (p : Carve n k A xs) (i : ℕ) :
    Spell n i (List.replicate k (Break.block A.length)) (series xs) (xs.map (label n i)) := by
  induction p with
  | endAt => exact .nil
  | beginAt cut _ ih =>
    rw [cut.sizeR] at ih
    rw [List.replicate_succ]
    exact .cons cut.sizeL ih
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Record ready raw Journey)

structure OnTape (n d i : ℕ) (s : ℤ) (R : Link) (p : List Break)
    (x : Wire) (u : List Record) : Prop where
  commutes : Forwards n R
  arity : ∃ k l, Fixed R k l
  written : ∃ y, R (dilate d x) y ∧ Spell n i p y u
  valid : ready n s u
variable {n d k i a : ℕ} {s : ℤ} {R S : Link} {x y : Wire} {p q : List Break}
  {u v : List Record} {A : Board} {xs : List Board}

theorem Spell.append (x₁ : Spell n i p x u) (x₂ : Spell n i q y v) :
    Spell n i (p++q) (x++y) (u++v) := by
  induction x₁ with
  | nil => exact x₂
  | pause t _ ih => exact .pause t ih
  | cons l _ ih => rw [List.append_assoc];exact .cons l ih

theorem OnTape.append (t : OnTape n d i s R p x u) (b : OnTape n d i s S q y v) :
    OnTape n d i s (side R S) (p++q) (x++y) (u++v) := by
  obtain ⟨_,_,f⟩ := t.arity
  obtain ⟨_,_,g⟩ := b.arity
  obtain ⟨_,z,a⟩ := t.written
  obtain ⟨_,w,c⟩ := b.written
  refine ⟨t.commutes.both b.commutes,⟨_,_,f.both g⟩,
    ⟨_,⟨_,_,_,_,dilate_append _ _ _,rfl,z,w⟩,a.append c⟩,?_⟩
  intro h e
  rcases List.mem_append.mp e with m|m
  · exact t.valid _ m
  exact b.valid _ m

theorem OnTape.pause (t : OnTape n d i s R p x u) (j : ℤ) :
    OnTape n d i s R (.still j::p) x (.rest j::u) := by
  obtain ⟨_,y,g⟩ := t.written
  refine ⟨t.commutes,t.arity,⟨_,y,.pause j g⟩,?_⟩
  intro h e
  rcases List.mem_cons.mp e with rfl|m
  · exact True.intro
  exact t.valid _ m

theorem OnTape.stats (t : OnTape n d i s R p x u) (hi : i<n) :
    raw u=Superatom.Layers.scale d (sig n i x) := by
  obtain ⟨_,r,h⟩ := t.written
  rw [h.measures,←t.commutes.same hi r,sig_dilate]

theorem OnTape.journey (t : OnTape n d i s R p x u) (b : OnTape n d i s R p y v)
    (hn : 2≤n) (hi : i<n) (e : s%n=(i:ℤ)) (m : Moves n i x a y) :
    Journey n s u (d*a) v := by
  obtain ⟨_,_,f⟩ := t.arity
  obtain ⟨_,rx,g⟩ := t.written
  obtain ⟨_,ry,h⟩ := b.written
  exact g.travel ((m.power hn hi d).sameTarget hi t.commutes f rx ry) hn hi e h
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Record ready raw Journey projectTape)
variable {n d i : ℕ} {s : ℤ} {R : Link} {p : List Break}
  {x y : Wire} {u v : List Record}

theorem OnTape.saturated (t : OnTape n d i s R p x u) (b : OnTape n d i s R p y v)
    (hn : 2≤n) (hi : i<n) (e : s%n=(i:ℤ)) (m : Moves n i x (sig n i x).1 y) :
    Journey n s u (raw u).1 v := by
  rw [t.stats hi]
  exact t.journey b hn hi e m
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Facet fixedAt insertion)
open Symbol

inductive Layout (n d : ℕ) : ℕ → List ℕ → List Slab → Panels → Prop
  | nil {a} : Layout n d a [] [] []
  | cons {a k ds A xs cells D} : uniform n k A → bounded n A → A.length=a+1 →
    Carve n (k*d) (inflate d A) cells → Layout n d (a+1) ds xs D →
    Layout n d a (k::ds) ((k,A)::xs) (facets n cells::D)

def drum (n d : ℕ) : ℕ → List ℕ → Link
  | _, [] => copyWire 0
  | a,k::ds => side (chips n (a+1) (k*d)) (drum n d (a+1) ds)

def bars (n d : ℕ) : ℕ → List ℕ → List ℕ → List Break
  | a,k::ds,t::ts => List.replicate (k*d) (.block (a+1)) ++
      ((fall (a+1) t (n-1-t)).map Break.still ++ bars n d (a+1) ds ts)
  | _,_,_ => []
variable {n d a k r i b m : ℕ} {ds ts : List ℕ} {xs : List Slab}
  {D : Panels} {R : Link} {p : List Break} {x : Wire} {u : List Superatom.Layers.Record}
  {s : ℤ} {cells : List Board}

theorem Layout.length (p : Layout n d a ds xs D) : D.length=ds.length := by
  induction p with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp only [List.length_cons,ih]

def Cutter (n : ℕ) : Prop := ∀ {k : ℕ} {A : Board}, uniform n k A → ∃ cs, Carve n k A cs

theorem Shapes.place (p : Shapes n a ds xs) (make : Cutter n) (d : ℕ) :
    ∃ D, Layout n d a ds xs D := by
  induction p with
  | nil => exact ⟨_,.nil⟩
  | cons u f l _ ih =>
    obtain ⟨cs,g⟩ := make (u.inflate d)
    obtain ⟨D,q⟩ := ih
    exact ⟨_,.cons u f l g q⟩
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Record ready raw Journey projectTape Multiple Pure fixedAt)

def Drain (n : ℕ) : Prop :=
  ∀ {s : ℤ} {u v : List Record}, Journey n s u (raw u).1 v →
    ready n s u → ready n s v →
    (Possible n (Symbol.cmp s :: projectTape n u) origin ↔ Possible n (projectTape n v) origin)
variable {n d a k r i : ℕ} {A : Board} {cells : List Board} {ds ts : List ℕ}
  {xs ys : List Slab} {D E : Panels} {s : ℤ} {R : Link} {p : List Break}
  {x : Wire} {u : List Record}

theorem rectangle (good : PanelPurity n d) (h : Carve n (k*d) (inflate d A) cells)
    (b : uniform n k A) (f : bounded n A) (l : A.length<n) (grid : Multiple A.length d)
    (hn : 2≤n) (hi : i<n) (e : s%n=(i:ℤ)) :
    OnTape n d i s (chips n A.length (k*d))
      (List.replicate (k*d) (.block A.length)) (framed k A) (cells.map (label n i)) := by
  have c := h.wired (f.inflate d)
  have z := h.reading i
  rw [inflate_length] at c z
  refine ⟨chips_forwards hn _ _,⟨_,_,chips_fixed _ _ _⟩,
    ⟨_,by rw [frame_dilate];exact c,z⟩,?_⟩
  intro y hy
  obtain ⟨X,hx,rfl⟩ := List.mem_map.mp hy
  exact label_pure hi e (good h b f l grid hi hx)

theorem mapCells (p : Carve n k A cells) (h : A.length=r) (i : ℕ) :
    projectTape n (cells.map (label n i)) = (facets n cells).map (fixedAt r) := by
  rw [projectTape,facets,List.map_map,List.map_map]
  apply List.map_congr_left
  intro X m
  change Symbol.mark (Superatom.Layers.flag n X.length (weightOf X)) =
    Symbol.mark (Superatom.Layers.flag n r (weightOf X))
  rw [(p.heights m).1,h]

theorem OnTape.front (t : OnTape n d i s R p x u) (P : List ℤ) :
    OnTape n d i s R (P.map Break.still++p) x (P.map Record.rest++u) := by
  induction P with
  | nil => exact t
  | cons j P ih => exact ih.pause j

theorem projectFront (n : ℕ) (P : List ℤ) (u : List Record) :
    projectTape n (P.map Record.rest++u)=P.map Symbol.cmp++projectTape n u := by
  induction P with
  | nil => rfl
  | cons j P ih =>
    change Symbol.cmp j :: projectTape n (P.map Record.rest++u)=Symbol.cmp j :: _
    exact congrArg (List.cons (Symbol.cmp j)) ih

theorem contractGrid (g : Multiple r d) (h : a≤r) : Multiple a d :=
  ⟨g.1,fun v hv le => g.2 v hv (by omega)⟩

theorem Layout.spell (p : Layout n d a ds xs D)
    (good : PanelPurity n d) (hn : 2≤n) (hi : i<n)
    (e : s%n=(i:ℤ)) (l : a+ds.length<n) (g : Multiple n d)
    (h : ds.length=ts.length) :
    ∃ u, OnTape n d i s (drum n d a ds) (bars n d a ds ts) (packed xs) u ∧
      projectTape n u=recital n a ts D := by
  induction p generalizing ts with
  | nil =>
    cases ts with
    | cons => simp at h
    | nil =>
      exact ⟨[],⟨copy_forwards n 0,⟨_,_,copy_fixed 0⟩,
        ⟨[],⟨rfl,rfl⟩,.nil⟩,by simp [ready]⟩,rfl⟩
  | @cons a k ds A xs cells D u f r q _ ih =>
    cases ts with
    | nil => simp at h
    | cons t ts =>
      rw [List.length_cons,List.length_cons] at h
      rw [List.length_cons] at l
      obtain ⟨v,m,vw⟩ := ih (ts:=ts) (by omega) (by omega)
      have b₀ := rectangle good q u f (by omega) (contractGrid g (by omega)) hn hi e
      rw [r] at b₀
      refine ⟨_,b₀.append (m.front (fall (a+1) t (n-1-t))),?_⟩
      have app (c z : List Record) :
          projectTape n (c++z) = projectTape n c ++ projectTape n z := by
        simp only [projectTape,List.map_append]
      rw [app,projectFront,vw,mapCells q (r:=a+1) (by rw [inflate_length,r]) i,recital,
        ←Int.natCast_succ]

theorem realRegister (make : Cutter n) (good : PanelPurity n d) (top : PanelTop n d) (fin : Drain n)
    (hn : 2≤n) (g : Multiple n d) : Register n (Layout n d) := by
  constructor
  · intro a ds xs h
    obtain ⟨D,p⟩ := h.place make d
    exact ⟨D,p,p.length⟩
  · intro a k ds A xs D l p
    cases p with
    | cons u f r q v =>
      rw [List.length_cons] at l
      exact ⟨_,_,rfl,v,top q u f r (by omega) (contractGrid g (by omega))⟩
  intro a i s ds xs ys D E pu pv f hi e l ts h P
  obtain ⟨w,t,c⟩ := pu.spell good hn hi e l g h
  obtain ⟨w',t',c'⟩ := pv.spell good hn hi e l g h
  have a₀ := t.front P
  have b₀ := t'.front P
  have z := fin (a₀.saturated b₀ hn hi e f) a₀.valid b₀.valid
  rwa [projectFront,projectFront,c,c'] at z
end Superatom.Bins
