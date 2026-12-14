import BMP.W85.U23

namespace Superatom.Layers
variable {u : Signs} {xs : List Signs} {r m : ℕ}

theorem scale_join (m : ℕ) (a b : Signs) :
    scale m (join a b)=join (scale m a) (scale m b) := by
  simp only [join,scale,Nat.mul_add,Nat.mul_sub]

theorem fixedHeight (a : Signs) (h : ∀ x ∈ xs, x.1 ≤ r ∧ height x=height a) :
    (reduce xs).1 ≤ r + xs.length*gap a := by
  induction xs with
  | nil => simp [reduce]
  | cons x xs ih =>
    obtain ⟨bound,eq⟩ := h x (by simp)
    have t := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have p := Nat.zero_le (xs.length*gap a)
    rw [List.length_cons,Nat.succ_mul,reduce]
    simp only [join]
    unfold height at eq
    unfold gap at *
    omega

theorem refinedPure (big : r<m) (len : xs.length=m)
    (coarse : reduce xs=scale m u) (fine : ∀ x ∈ xs, x.1≤r ∧ height x=height u) :
    Pure u := by
  have q := fixedHeight u fine
  rw [len,coarse] at q
  change m*u.1 ≤ r + m*gap u at q
  by_contra no
  have lo : gap u+1 ≤ u.1 := by
    unfold Pure at no
    unfold gap
    omega
  have hi := Nat.mul_le_mul_left m lo
  rw [Nat.mul_add,Nat.mul_one] at hi
  omega
end Superatom.Layers

namespace Superatom.Bins
open Stub
variable {n t w r : ℕ} {x y v a : Vec} {A B C D E F : Board}

theorem Cutting.stats (p : Cutting n t w A B C) (hn : 2≤n) {i : ℕ} (hi : i<n) :
    sig n i (framed (t+w) A)=Superatom.Layers.join (sig n i (framed t B))
      (sig n i (framed w C)) := by
  rw [←sig_append]
  exact (wiring_forwards hn t w A.length).same hi p.runs
end Superatom.Bins

namespace Superatom.Bins
open Stub
variable {n i k w t : ℕ} {x : Wire} {A B C D E F : Board}

theorem sig_frame (n i k : ℕ) (A : Board) :
    (sig n i (framed k A)).1=eps n i A-stockAt i k := by
  rw [framed,sig_cons]
  simp [Superatom.Layers.join,readSign,sig_array]
end Superatom.Bins

namespace Superatom.Layers

theorem multiple_exists (r : ℕ) : ∃ d : ℕ, Multiple r d := by
  induction r with
  | zero => exact ⟨1,by omega,fun _ _ _ => by omega⟩
  | succ r ih =>
    obtain ⟨d,u,h⟩ := ih
    refine ⟨(r+1)*d,Nat.mul_pos (by omega) u,fun v lo hi => ?_⟩
    rw [Int.natCast_mul]
    by_cases small : v≤r
    · obtain ⟨p,hp⟩ := h v lo small
      exact ⟨((r+1:ℕ):ℤ)*p,by rw [hp,Int.mul_left_comm]⟩
    · exact ⟨d,by rw [show v=((r+1:ℕ):ℤ) by omega]⟩
end Superatom.Layers

namespace Superatom.Bins
open Stub
open Superatom.Layers (scale scale_join)
variable {n k i j m t w r : ℕ} {a b d u v c h : Vec} {A B C : Board}
  {R S P Q : Link}

theorem sig_dilate (m n i : ℕ) (x : Wire) :
    sig n i (dilate m x)=scale m (sig n i x) := by
  induction x with
  | nil => simp [sig_nil,dilate,scale]
  | cons a x ih =>
    change sig n i (stretch m a::dilate m x)=_
    rw [sig_cons,sig_cons,ih,scale_join]
    have e : readSign n i (stretch m a)=scale m (readSign n i a) := by
      cases a with
      | row v => simp [readSign,stretch,rowPair,times,scale,Nat.mul_comm]
      | bank k =>
        by_cases eq : i=0 <;> simp [readSign,stretch,stockAt,scale,eq,Nat.mul_comm]
    rw [e]
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Signs reduce join height height_join)
variable {n i j k m t w x y : ℕ} {A B C D E : Board}

theorem Literal.suffix (p : Literal n (1+m) j x A) (hn : 2≤n)
    (f : bounded n A) (l : A.length<n) (q : Cutting n 1 m A B C) :
    Literal n m j x C := by
  intro t w D E e r
  have z : 1+t+w=1+m := by omega
  have u := q.base
  rw [←z] at u
  obtain ⟨X,Y,s⟩ := Cutting.exists (t:=1+t) (w:=w) hn u
  obtain ⟨L,H,h⟩ := Cutting.exists (t:=1) (w:=t) hn s.first
  have q' : Cutting n 1 (t+w) A B C := by rw [e];exact q
  obtain ⟨left,mid,_⟩ := s.associate h q' r hn l f
  have d := h.tally j
  rw [left,mid,p z s,p rfl q,Nat.add_mul,Nat.one_mul] at d
  omega

theorem array_balance (n i : ℕ) (A : Board) :
    height (sig n i (array A))=
      (tally (prev n i) (array A):ℤ)-(tally i (array A):ℤ) := by
  induction A with
  | nil => simp [array,sig_nil,height,tally]
  | cons a b ih =>
    change height (sig n i (Stub.row a::array b))=_
    rw [sig_cons,height_join,ih,tally_rows,tally_rows]
    simp only [height,readSign,rowPair]
    omega

theorem frame_balance (n i k : ℕ) (A : Board) :
    height (sig n i (framed k A))=
      (tally (prev n i) (array A):ℤ)-(tally i (array A):ℤ)+(stockAt i k:ℤ) := by
  rw [framed,sig_cons,height_join,array_balance]
  simp only [height,readSign]
  omega

theorem eps_limit (n i : ℕ) (A : Board) : eps n i A≤tally i (array A) := by
  induction A with
  | nil => exact Nat.zero_le _
  | cons a b ih =>
    rw [eps,tally_rows]
    omega

theorem uniform.zero (u : uniform n 0 A) (hi : i<n) :
    sig n i (framed 0 A)=(0,0) := by
  have z : ∀ a∈A, ∀ j<n, a j=0 := by
    intro a ha j hj
    have t := u a ha
    have e := mass_low hj a
    omega
  have e := (tally_zero A i).mpr (fun v h => z v h _ hi)
  have d := (tally_zero A (prev n i)).mpr (fun v h => z v h _ (pv hi))
  have b := frame_balance n i 0 A
  have h := eps_limit n i A
  have q := sig_frame n i 0 A
  have v : stockAt i 0=0 := by simp [stockAt]
  simp only [height] at b
  apply Prod.ext <;> dsimp only <;> omega

theorem ribbon (hn : 2≤n) (hi : i<n) (f : bounded n A) (l : A.length<n)
    (u : uniform n m A) (p : Literal n m i x A) (q : Literal n m (prev n i) y A) :
    ∃ a : List Signs, a.length=m ∧ reduce a=sig n i (framed m A) ∧
      ∀ z∈a, z.1≤A.length ∧ height z=(y:ℤ)-x+(stockAt i 1:ℤ) := by
  induction m generalizing A with
  | zero => exact ⟨[],rfl,(u.zero hi).symm,by simp⟩
  | succ m ih =>
    have e : m+1=1+m := by omega
    rw [e] at u p q ⊢
    obtain ⟨B,C,b⟩ := Cutting.exists (t:=1) (w:=m) hn u
    have len := b.sizeR
    have cl : C.length<n := by omega
    obtain ⟨a,la,red,hs⟩ := ih (b.support f).2 cl b.second
      (p.suffix hn f l b) (q.suffix hn f l b)
    refine ⟨sig n i (framed 1 B)::a,by rw [List.length_cons,la];omega,?_,?_⟩
    · rw [reduce,red,b.stats hn hi]
    intro z hz
    rcases List.mem_cons.mp hz with rfl|m'
    · constructor
      · have j := b.first.limit hi
        rw [b.sizeL] at j
        have t := eps_limit n i B
        rw [sig_frame]
        omega
      rw [frame_balance,p rfl b,q rfl b,Nat.one_mul,Nat.one_mul]
    obtain ⟨y₁,y₂⟩ := hs z m'
    exact ⟨by omega,y₂⟩
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Multiple Pure refinedPure)
variable {n i j k d t w m s : ℕ} {A B C D E G H : Board} {F : View}

theorem farey_pure_of (literal : LiteralRule) (hn : 2≤n) (hi : i<n) (u : uniform n k A)
    (f : bounded n A) (l : A.length<n) (grid : Multiple A.length d)
    (c : t+1+w=k*d) (v : Cutting n (t+1) w (inflate d A) B C)
    (q : Cutting n t 1 B D E) :
    Pure (sig n i (framed 1 E)) := by
  let m := E.length+1
  have a : Literal n m i (tally i (array E)) (inflate m E) :=
    @literal n i k d t w m A B C D E hn hi u f l grid c v q (by unfold m;omega)
  have b : Literal n m (prev n i) (tally (prev n i) (array E)) (inflate m E) :=
    @literal n (prev n i) k d t w m A B C D E hn (pv hi) u f l grid c v q (by unfold m;omega)
  have e : bounded n E := (q.support (v.support (f.inflate d)).1).2
  have g : (inflate m E).length<n := by
    rw [inflate_length,q.sizeR,v.sizeL,inflate_length]
    exact l
  have y := q.second.inflate m
  rw [Nat.one_mul] at y
  obtain ⟨xs,len,eq,h⟩ := ribbon hn hi (e.inflate m) g y a b
  have z := sig_dilate m n i (framed 1 E)
  rw [frame_dilate,Nat.one_mul] at z
  refine refinedPure (r:=E.length) (by unfold m;omega) len (eq.trans z) ?_
  intro x hx
  have o := h x hx
  rw [inflate_length] at o
  rw [frame_balance]
  exact o
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Pure Multiple join)

inductive Carve (n : ℕ) : ℕ → Board → List Board → Prop
  | endAt {A : Board} : uniform n 0 A → Carve n 0 A []
  | beginAt {k A B C xs} : Cutting n 1 k A B C → Carve n k C xs → Carve n (k+1) A (B::xs)
variable {n a b c i k m d r : ℕ} {A B C D U X : Board} {xs : List Board}

theorem Cutting.restack (p : Cutting n a (b+c) A B U) (q : Cutting n b c U C D)
    (hn : 2≤n) (f : bounded n A) (l : A.length<n) :
    ∃ Y, Cutting n (a+b) c A Y D ∧ Cutting n a b Y B C := by
  have x := p.base
  rw [←Nat.add_assoc] at x
  obtain ⟨Y,V,s⟩ := Cutting.exists (t:=a+b) (w:=c) hn x
  obtain ⟨H,J,t⟩ := Cutting.exists (t:=a) (w:=b) hn s.first
  obtain ⟨rfl,rfl,rfl⟩ := s.associate t p q hn l f
  exact ⟨_,s,t⟩

theorem Carve.exists (hn : 2≤n) (u : uniform n k A) :
    ∃ xs, Carve n k A xs := by
  induction k generalizing A with
  | zero => exact ⟨[],.endAt u⟩
  | succ k ih =>
    rw [show k+1=1+k by omega] at u
    obtain ⟨B,C,s⟩ := Cutting.exists (t:=1) (w:=k) hn u
    obtain ⟨xs,z⟩ := ih s.second
    exact ⟨B::xs,.beginAt s z⟩

theorem Carve.length (h : Carve n k A xs) : xs.length=k := by
  induction h with
  | endAt => rfl
  | beginAt _ _ ih => rw [List.length_cons,ih]

theorem Carve.heights (h : Carve n k A xs) (m : X∈xs) :
    X.length=A.length ∧ uniform n 1 X := by
  induction h with
  | endAt => cases m
  | beginAt p _ ih =>
    rcases List.mem_cons.mp m with rfl|e
    · exact ⟨p.sizeL,p.first⟩
    obtain ⟨x,y⟩ := ih e
    exact ⟨x.trans p.sizeR,y⟩

theorem Carve.locate (h : Carve n k A xs) (m : X∈xs) (hn : 2≤n)
    (f : bounded n A) (l : A.length<n) (hi : i<n) :
    ∃ (t w : ℕ) (Y Z D E : Board), t+1+w=k ∧ Cutting n (t+1) w A Y Z ∧
      Cutting n t 1 Y D E ∧ sig n i (framed 1 X)=sig n i (framed 1 E) := by
  induction h with
  | endAt => cases m
  | @beginAt k A B C xs s _ ih =>
    rcases List.mem_cons.mp m with rfl|v
    · obtain ⟨D,E,p⟩ := Cutting.exists (t:=0) (w:=1) hn s.first
      refine ⟨0,k,_,_,_,_,by omega,s,p,?_⟩
      have z := p.stats hn hi
      rw [p.first.zero hi] at z
      simpa [join] using z
    have c := s.sizeR
    obtain ⟨t,w,Y,Z,D,E,e,p,q,b⟩ := ih v (s.support f).2 (by omega)
    have sn : Cutting n 1 (t+1+w) A B C := by rw [e];exact s
    obtain ⟨U,g,k₁⟩ := sn.restack p hn f l
    obtain ⟨V,w₁,_⟩ := k₁.restack q hn (g.support f).1 (by rw [g.sizeL];exact l)
    rw [←Nat.add_assoc 1 t 1] at g
    exact ⟨1+t,w,_,_,V,_,by omega,g,w₁,b⟩

theorem Carve.pure_of (h : Carve n (k*d) (inflate d A) xs) (literal : LiteralRule)
    (u : uniform n k A) (hn : 2≤n) (f : bounded n A) (l : A.length<n)
    (grid : Multiple A.length d) (hi : i<n) (m : X∈xs) :
    Pure (sig n i (framed 1 X)) := by
  obtain ⟨_,_,_,_,_,_,eq,p,q,z⟩ :=
    h.locate m hn (f.inflate d) (by rw [inflate_length];exact l) hi
  rw [z]
  exact farey_pure_of literal hn hi u f l grid eq p q

theorem Carve.realize (literal : LiteralRule) (u : uniform n k A)
    (hn : 2≤n) (f : bounded n A) (l : A.length<n) :
    ∃ d : ℕ, Multiple A.length d ∧ ∃ xs : List Board,
      Carve n (k*d) (inflate d A) xs ∧ xs.length=k*d ∧
      ∀ X∈xs, X.length=A.length ∧ uniform n 1 X ∧
        ∀ i : ℕ, i<n → Pure (sig n i (framed 1 X)) := by
  obtain ⟨d,grid⟩ := Superatom.Layers.multiple_exists A.length
  obtain ⟨xs,h⟩ := Carve.exists hn (u.inflate d)
  refine ⟨d,grid,xs,h,h.length,?_⟩
  intro X m
  obtain ⟨he,one⟩ := h.heights m
  rw [inflate_length] at he
  refine ⟨he,one,?_⟩
  intro i hi
  exact h.pure_of literal u hn f l grid hi m
end Superatom.Bins
