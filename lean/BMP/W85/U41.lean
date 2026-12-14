import BMP.W85.U40

namespace Superatom.Tropical
variable {I J K : Type}

def subst (A : Program I J) : Expr J → Expr I
  | .zero => .zero
  | .input i => A i
  | .add a b => .add (subst A a) (subst A b)
  | .sub a b => .sub (subst A a) (subst A b)
  | .top a b => .top (subst A a) (subst A b)

def compose (A : Program I J) (B : Program J K) : Program I K := fun k => subst A (B k)

theorem subst_exact (A : Program I J) (x : Vec I) (e : Expr J) :
    eval x (subst A e) = eval (compute A x) e := by
  induction e <;> simp_all only [subst,eval,compute]

theorem compose_exact (A : Program I J) (B : Program J K) (x : Vec I) :
    compute (compose A B) x = compute B (compute A x) :=
  funext fun k => subst_exact A x (B k)
end Superatom.Tropical

namespace Superatom.Circuit
open Tropical Rows
variable {I : Type}

def Enc (f : NFun I) : Prop := ∃ t : Expr I, ∀ x, eval x t = (f x : ℤ)
variable {f g : NFun I} {a b : RFun I}

theorem enc_zero : Enc (I:=I) (fun _ => 0) := ⟨.zero,fun _ => rfl⟩

theorem enc_input (i : I) : Enc (fun x => (x i).toNat) := by
  refine ⟨.top (.input i) .zero,fun x => ?_⟩
  simp only [eval]
  omega

theorem Enc.add (h : Enc f) (q : Enc g) : Enc (fun x => f x + g x) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,q⟩ := q
  exact ⟨.add u v,fun x => by rw [eval,h,q];change (f x:ℤ)+(g x:ℤ)=((f x+g x:ℕ):ℤ);omega⟩

theorem Enc.sub (h : Enc f) (q : Enc g) : Enc (fun x => f x - g x) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,q⟩ := q
  refine ⟨.top (.sub u v) .zero,fun x => ?_⟩
  simp only [eval,h,q]
  omega

theorem Enc.inf (h : Enc f) (q : Enc g) : Enc (fun x => min (f x) (g x)) := by
  obtain ⟨u,h⟩ := h
  obtain ⟨v,q⟩ := q
  refine ⟨.sub (.add u v) (.top u v),fun x => ?_⟩
  simp only [eval,h,q]
  omega
end Superatom.Circuit

namespace Superatom.Signature
open Tropical Circuit

def EP (f : Board → Pair) : Prop :=
  Enc (fun x => (f x).1) ∧ Enc (fun x => (f x).2)
variable {d u : Board → Pair} {t : Board → ℕ}

theorem ep_pair (i j : ℕ) : EP (fun x => pair x j i) :=
  ⟨enc_input (i,j),enc_input (i,j+1)⟩

theorem EP.append_ok (h : EP d) (a : EP u) : EP (fun x => append (d x) (u x)) :=
  ⟨h.1.add (a.1.sub h.2),a.2.add (h.2.sub a.1)⟩

theorem ep_sig (j i r : ℕ) : EP (fun x => sig x j i r) := by
  induction r generalizing i with
  | zero => exact ⟨enc_zero,enc_zero⟩
  | succ r ih => exact (ih (i+1)).append_ok (ep_pair i j)

theorem EP.cap_ok (h : EP d) (a : EP u) : Enc (fun x => capacity (d x) (u x)) :=
  h.1.add (h.2.sub a.1)

theorem EP.child_ok (h : EP d) (a : EP u) (b : Enc t) :
    Enc (fun x => child (d x) (u x) (t x)) :=
  b.inf (h.cap_ok a)

theorem EP.landed_ok (h : EP d) (a : EP u) (b : Enc t) :
    EP (fun x => landed (d x) (u x) (t x)) := by
  have q := (h.2.inf a.1).add (b.sub (h.cap_ok a))
  exact ⟨q,(a.1.add a.2).sub q⟩

theorem ep_output (j i r q : ℕ) (b : Enc t) :
    EP (fun x => output x j i r (t x) q) := by
  induction r generalizing i t with
  | zero => exact ep_pair q j
  | succ r ih =>
    have h := ep_sig j (i+1) r
    have a := ep_pair i j
    by_cases s : q=i
    · simp only [output,if_pos s]
      exact h.landed_ok a b
    simp only [output,if_neg s]
    exact ih (i+1) (h.child_ok a b)

theorem spin_program (n j : ℕ) :
    ∃ R : Transform, ∀ x, compute R x=spin n j x := by
  have each (a : Coord) : ∃ e : Expr Coord, ∀ x, eval x e=spin n j x a := by
    obtain ⟨q,b⟩ := a
    have h := ep_output j 0 n q (ep_sig j 0 n).2
    by_cases lo : q<n
    · by_cases eq : b=j
      · simp only [spin,if_pos lo,if_pos eq]
        exact h.1
      by_cases next : b=j+1
      · simp only [spin,if_pos lo,if_neg eq,if_pos next]
        exact h.2
      simp only [spin,if_pos lo,if_neg eq,if_neg next]
      exact ⟨.input (q,b),fun _ => rfl⟩
    simp only [spin,if_neg lo]
    exact ⟨.input (q,b),fun _ => rfl⟩
  exact ⟨fun a => (each a).choose,fun x => funext fun a => (each a).choose_spec x⟩

noncomputable def single (n j : ℕ) : Transform := (spin_program n j).choose

theorem single_exact (n j : ℕ) (x : Board) :
    compute (single n j) x=spin n j x := (spin_program n j).choose_spec x

def identity : Transform := fun a => .input a

noncomputable def increase (n : ℕ) : ℕ → Transform
  | 0 => identity
  | p+1 => compose (increase n p) (single n p)

noncomputable def decrease (n : ℕ) : ℕ → Transform
  | 0 => identity
  | p+1 => compose (single n p) (decrease n p)

theorem up (n p : ℕ) (x : Board) :
    compute (increase n (p+1)) x=spin n p (compute (increase n p) x) := by
  rw [increase,compose_exact,single_exact]

theorem back (n p : ℕ) (x : Board) :
    compute (decrease n (p+1)) x=compute (decrease n p) (spin n p x) := by
  rw [decrease,compose_exact,single_exact]
end Superatom.Signature

namespace Superatom.Signature
open Tropical

structure Segment (n p : ℕ) : Prop where
  toRot : ∀ x, Table n x → Table n (compute (increase n p) x)
  fromRot : ∀ x, Table n x → Table n (compute (decrease n p) x)
  cancel : ∀ x, Table n x → compute (decrease n p) (compute (increase n p) x)=x
  reverse : ∀ x, Table n x → compute (increase n p) (compute (decrease n p) x)=x
  head : ∀ x, Table n x → wt (compute (decrease n p) x) 0 n=wt x p n
  small : ∀ x, Table n x → ∀ j, j<p → wt (compute (decrease n p) x) (j+1) n=wt x j n
  large : ∀ x, Table n x → ∀ j, p<j → wt (compute (decrease n p) x) j n=wt x j n
variable {n p : ℕ}

theorem Segment.empty (n : ℕ) : Segment n 0 :=
  ⟨fun _ h => h,fun _ h => h,fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ j h => False.elim ((Nat.not_lt_zero j) h),fun _ _ _ _ => rfl⟩

theorem Segment.next (s : Segment n p) (room : p+1<n) : Segment n (p+1) := by
  constructor
  · intro x h
    rw [up]
    exact spin_table (s.toRot x h) room
  · intro x h
    rw [back]
    exact s.fromRot _ (spin_table h room)
  · intro x h
    rw [up,back,spin_twice (s.toRot x h).nonneg,s.cancel _ h]
  · intro x h
    rw [back,up,s.reverse _ (spin_table h room),spin_twice h.nonneg]
  · intro x h
    rw [back,s.head _ (spin_table h room)]
    exact ((spin_correct h.nonneg n p).weight h.nonneg).1
  · intro x h j hj
    rw [back]
    by_cases e : j=p
    · subst j
      rw [s.large _ (spin_table h room) (p+1) (by omega)]
      exact ((spin_correct h.nonneg n p).weight h.nonneg).2
    rw [s.small _ (spin_table h room) j (by omega)]
    exact (spin_correct h.nonneg n p).other (by omega : j≠p ∧ j≠p+1) n
  · intro x h j hj
    rw [back,s.large _ (spin_table h room) j (by omega)]
    exact (spin_correct h.nonneg n p).other (by omega : j≠p ∧ j≠p+1) n

theorem segment (hp : p<n) : Segment n p := by
  induction p with
  | zero => exact Segment.empty n
  | succ p ih => exact (ih (by omega)).next hp

noncomputable def forward (n : ℕ) := increase n (n-1)

noncomputable def backward (n : ℕ) := decrease n (n-1)

theorem rotations (p : ℕ) : Rotation (p+1) (forward (p+1)) (backward (p+1)) := by
  have a := segment (show p<p+1 by omega)
  exact ⟨a.toRot,a.fromRot,a.cancel,a.reverse,a.head,fun x h j e => a.small x h j (by omega)⟩
end Superatom.Signature

namespace Superatom.Bins
open Tropical Signature
variable {n p j : ℕ} {x y : Tropical.Board} {d a v c u g : Bins.Vec} {B V : Bins.Board}

theorem untouched_suffix (h : Table n x) (hp : p<n) (hj : p<j) :
    bin n (compute (increase n p) x) j=bin n x j := by
  induction p with
  | zero => rfl
  | succ p ih =>
    have a := (segment (by omega : p<n)).toRot _ h
    rw [up,untouched_bin (spin_correct a.nonneg n p) (j:=j) (by omega)]
    exact ih (by omega) (by omega)

theorem rotations_stream (h : Full n x) (hp : p<n) :
    Stream n (bin n x 0) (feed n x p) (columns n (compute (increase n p) x) p)
      (bin n (compute (increase n p) x) p) := by
  induction p with
  | zero => exact .nil _
  | succ p ih =>
    have hp' : p<n := by omega
    let y := compute (increase n p) x
    have r := segment hp'
    have hy : Table n y := r.toRot _ h.toTable
    have cc : compute (decrease n p) y=x := r.cancel _ h.toTable
    have lead := r.head y hy
    have other := r.large y hy (p+1) (by omega)
    rw [cc] at lead other
    have w := first_weight h hp
    have order : wt y (p+1) n≤wt y p n := by omega
    have phi := spin_correct hy.nonneg n p
    obtain ⟨u,g⟩ := bus_of_flip phi hy.nonneg order
    rw [untouched_suffix h.toTable hp' (Nat.lt_succ_self p)] at g
    rw [up]
    have a : feed n x (p+1)=feed n x p ++ [twist n (bin n x (p+1))] := by
      simp only [feed,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    have b : columns n (spin n p y) (p+1)=columns n y p ++ [bin n (spin n p y) p] := by
      rw [←untouched_prefix phi]
      simp only [columns,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [a,b]
    exact push (ih hp') g
end Superatom.Bins

namespace Superatom.Signature.Binary
open Tropical
variable {n i j r t p q : ℕ} {x y z : Board}

theorem rotate_iff (nn : ∀ a b, 0≤x (a,b)) :
    rotate n p x y ↔ compute (decrease n p) x=y := by
  induction p generalizing x with
  | zero => exact Iff.rfl
  | succ p ih =>
    rw [rotate,back]
    constructor
    · rintro ⟨u,h,r⟩
      rw [(reflect_iff nn).mp h]
      exact (ih h.nonneg).mp r
    intro e
    have h := spin_correct nn n p
    exact ⟨_,reflected h,(ih h.nonneg).mpr e⟩
end Superatom.Signature.Binary

namespace Superatom.Bins
open Tropical Signature Signature.Binary

structure GateTurn (p : ℕ) (F G : Transform) : Prop where
  rot : Rotation (p+1) F G
  word : ∀ x y, Table (p+1) y → rotate (p+1) p y x → compute F x=y
  stream : ∀ x, Full (p+1) x → ∃ f, Stream (p+1) (bin (p+1) x 0)
    (feed (p+1) x p) (columns (p+1) (compute F x) p) f

theorem turn_exists (p : ℕ) : ∃ F G, GateTurn p F G := by
  refine ⟨Signature.forward (p+1),Signature.backward (p+1),rotations p,?_,?_⟩
  · intro x y h r
    have e : compute (Signature.backward (p+1)) y=x := (rotate_iff h.nonneg).mp r
    rw [←e,(rotations p).rev_inverse y h]
  · intro x hx
    exact ⟨_,rotations_stream hx (Nat.lt_succ_self p)⟩
end Superatom.Bins
