import BMP.W85.U30A

namespace Superatom.Signature
open Tropical
variable {x y : Board} {n j i q : ℕ}

theorem Flip.bounded (h : Flip n j x y) (hx : Table n x) (room : j+1<n)
    (a b : ℕ) (late : n≤a ∨ n≤b) : y (a,b)=0 :=
  (h.outside a b (by omega)).trans (hx.bounded a b late)

theorem Flip.mass (h : Flip n j x y) (hx : Table n x) (i : ℕ) :
    y (i,j)+y (i,j+1)=x (i,j)+x (i,j+1) := by
  by_cases e : i<n
  · have q := h.fill.cell (Nat.zero_le i) (by omega)
    have a := hx.nonneg i j
    have b := hx.nonneg i (j+1)
    have c := h.nonneg i j
    have d := h.nonneg i (j+1)
    simp only [size,pair] at q
    omega
  · rw [h.outside i j (Or.inl (by omega)),h.outside i (j+1) (Or.inl (by omega))]

theorem Flip.otherRow (h : Flip n j x y) (hx : Table n x)
    (i q : ℕ) (different : q≠j+1) : row y i q=row x i q := by
  have initial (t : ℕ) (small : t≤j) : row y i t=row x i t := by
    induction t with
    | zero => rfl
    | succ t ih => rw [row,row_step x i t,ih (by omega),h.outside i t (by omega)]
  induction q with
  | zero => rfl
  | succ q ih =>
    by_cases a : q=j+1
    · subst q
      have b := initial j le_rfl
      have c := h.mass hx i
      rw [row,row_step x i (j+1),row_step y i j,row_step x i j,b]
      omega
    · rw [row,row_step x i q,ih a,h.outside i q (by omega)]

theorem Flip.covers (h : Flip n j x y) (hx : Table n x) (room : j+1<n) (i : ℕ) :
    row x (i+1) (j+1+1) - row x i j ≤ y (i+1,j+1) ∧
    row x (i+1) (j+1+1) - row x i j ≤ y (i,j) := by
  have a := hx.interlace i j
  have b := hx.interlace i (j+1)
  rw [row_step x i j] at b
  by_cases s : i+1<n
  · have c := h.fill.adjacent (Nat.zero_le i) (by omega)
    simp only [bridge,pair] at c
    have d := h.nonneg (i+1) (j+1)
    have e := h.nonneg i j
    rw [row_step x (i+1) (j+1)] at b ⊢
    omega
  · have d := hx.bounded (i+1) (j+1) (Or.inl (by omega))
    have e := h.bounded hx room (i+1) (j+1) (Or.inl (by omega))
    have f := h.nonneg i j
    rw [row_step x (i+1) (j+1),d,e]
    omega

theorem Flip.table (h : Flip n j x y) (hx : Table n x) (room : j+1<n) : Table n y := by
  refine ⟨h.nonneg,h.bounded hx room,?_⟩
  intro i q
  have pay := h.covers hx room i
  by_cases a : q=j
  · subst q
    have m := h.mass hx (i+1)
    rw [row_step x (i+1) (j+1),row_step x (i+1) j] at pay
    rw [row_step y (i+1) j,h.otherRow hx (i+1) j (by omega),h.otherRow hx i j (by omega)]
    omega
  by_cases b : q=j+1
  · subst q
    rw [h.otherRow hx (i+1) (j+1+1) (by omega),row_step y i j,h.otherRow hx i j (by omega)]
    omega
  rw [h.otherRow hx (i+1) (q+1) (by omega),h.otherRow hx i q b]
  exact hx.interlace i q

theorem spin_table (h : Table n x) (room : j+1<n) : Table n (spin n j x) :=
  (spin_correct h.nonneg n j).table h room
end Superatom.Signature

namespace Superatom.Circuit
open Tropical Rows
variable {I : Type}

abbrev NFun (I : Type) := Vec I → ℕ

abbrev RFun (I : Type) := Vec I → Row
end Superatom.Circuit

namespace Superatom.Circuit
open Tropical Rows

def atRow (i : ℕ) : RFun Coord := fun x j => (x (i,j)).toNat
end Superatom.Circuit

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x : Board} {p n : ℕ} {F G : Transform}

def rows (n : ℕ) (x : Board) := (List.range n).map (fun i => atRow i x)

def content (n : ℕ) (x : Board) := total (rows n x)

theorem rows_last (p : ℕ) (x : Board) :
    rows (p+1) x=rows p x ++ [atRow p x] := by
  rw [rows,List.range_succ,List.map_append]
  rfl

theorem count_wt (h : Table n x) (j r : ℕ) :
    (total (rows r x) j : ℤ)=wt x j r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have := h.nonneg r j
    rw [rows_last,add_total,Int.natCast_add,ih,wt,total,total,Nat.add_zero]
    unfold atRow
    omega

theorem parts_wt (h : Table n x) (j : ℕ) :
    (content n x j : ℤ)=wt x j n := count_wt h j n

theorem content_end (h : Table n x) {j : ℕ} (hj : n≤j) :
    content n x j=0 := by
  have q (r : ℕ) : wt x j r=0 := by
    induction r with
    | zero => rfl
    | succ r ih => rw [wt,ih,h.bounded r j (Or.inr hj),Int.add_zero]
  have t := parts_wt h j
  rw [q] at t
  omega

theorem row_mono (h : Table n x) (i : ℕ) {a b : ℕ} (ab : a≤b) :
    row x i a ≤ row x i b := by
  induction b with
  | zero =>
    have : a=0 := by omega
    subst a
    exact Int.le_rfl
  | succ b ih =>
    by_cases e : a=b+1
    · exact e ▸ Int.le_rfl
    have q := ih (by omega)
    have := h.nonneg i b
    rw [row]
    omega

theorem diagonal (h : Table n x) (i : ℕ) : row x i i=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have v := row_mono h (i+1) (Nat.zero_le (i+1))
    have z : 0 ≤ row x (i+1) (i+1) := v
    have a := h.interlace i i
    rw [ih] at a
    omega

theorem no_small (h : Table n x) (i j : ℕ) (lt : j<i) : x (i,j)=0 := by
  have a := row_mono h i (show j+1≤i by omega)
  have b := row_mono h i (Nat.zero_le j)
  rw [diagonal h,row] at a
  rw [row] at b
  have := h.nonneg i j
  omega
end Superatom.Tableaux

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x y z : Board} {p n k : ℕ} {F G : Transform}

def cut (p : ℕ) (x : Board) : Board := fun a => if a.2 < p then x a else 0

theorem cut_row (p : ℕ) (x : Board) (i j : ℕ) :
    row (cut p x) i j = row x i (min j p) := by
  induction j with
  | zero => rw [Nat.zero_min];rfl
  | succ j ih =>
    rw [row,ih]
    by_cases a : j<p
    · rw [min_eq_left (by omega : j ≤ p),min_eq_left (by omega : j+1 ≤ p),row]
      exact congrArg (fun z => row x i j + z) (if_pos a)
    · rw [min_eq_right (by omega : p ≤ j),min_eq_right (by omega : p ≤ j+1)]
      change row x i p + (if j<p then x (i,j) else 0)=_
      rw [if_neg a,Int.add_zero]

theorem cut_table (h : Table (p+1) x) : Table p (cut p x) := by
  constructor
  · intro i j
    change 0 ≤ if j<p then x (i,j) else 0
    split
    · exact h.nonneg _ _
    · exact Int.le_rfl
  · intro i j e
    change (if j<p then x (i,j) else 0)=0
    split
    · exact no_small h i j (by omega)
    · rfl
  · intro i j
    rw [cut_row,cut_row]
    cases p with
    | zero => rw [Nat.min_zero,Nat.min_zero];exact Int.le_rfl
    | succ p =>
      rw [Nat.succ_min_succ]
      exact Int.le_trans (h.interlace i (min j p)) (row_mono h i (by omega))

theorem cut_wt (h : Table (p+1) x) {j : ℕ} (hj : j<p) :
    wt (cut p x) j p = wt x j (p+1) := by
  have q (r : ℕ) : wt (cut p x) j r = wt x j r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [wt,wt,ih]
      exact congrArg (fun z => wt x j r + z) (if_pos hj)
  rw [q,wt,no_small h p j hj,Int.add_zero]
end Superatom.Tableaux

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x : Board} {p k n i : ℕ} {F G : Transform}
  {μ ν : Content} {T : List Row}

def lower (μ : Content) : Content := fun j => μ (j+1)
end Superatom.Tableaux

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x : Board} {p k n : ℕ} {μ : Content} {F G : ℕ → Transform}

structure Shape (k n : ℕ) (μ : Content) : Prop where
  cap : ∀ j, j<n → μ j ≤ k
  pos : ∀ j, j<n → 0 < μ j
  weak : ∀ j, j+1<n → μ (j+1) ≤ μ j
  late : ∀ j, n≤j → μ j=0

theorem Shape.tail (h : Shape k (p+1) μ) : Shape k p (lower μ) :=
  ⟨fun j a => h.cap (j+1) (by omega),fun j a => h.pos (j+1) (by omega),
    fun j a => h.weak (j+1) (by omega),fun j a => h.late (j+1) (by omega)⟩
end Superatom.Tableaux

namespace Superatom.Rows.Insert
open scoped Classical

def put (a : Row) (x : ℕ) : Row := fun j => a j + if j=x then 1 else 0

def Late (a : Row) (x : ℕ) := ∀ j, x<j → a j=0

def Before (c : Row) (x j : ℕ) := ∃ i, x<i ∧ i<j ∧ 0<c i

def First (c : Row) (x y : ℕ) := x<y ∧ 0<c y ∧ ¬Before c x y
end Superatom.Rows.Insert

namespace Superatom.Rows.Insert
open scoped Classical

def nilRow : Row := fun _ => 0

inductive AddLetter : ℕ → List Row → List Row → Prop
  | last {x c B} : Late c x → AddLetter x (c::B) (put c x::B)
  | bump {x y c d B D} : First c x y → put d y=put c x →
      AddLetter y B D → AddLetter x (c::B) (d::D)

inductive Run : List ℕ → List Row → List Row → Prop
  | nil (B) : Run [] B B
  | cons {x w A B C} : AddLetter x A B → Run w B C → Run (x::w) A C
end Superatom.Rows.Insert

namespace Superatom.Rows.Insert

def written (a : Row) : ℕ → List ℕ
  | 0 => []
  | i+1 => written a i ++ List.replicate (a i) i

def reading (n : ℕ) : List Row → List ℕ
  | [] => []
  | u::R => reading n R ++ written u n

def bounded (n : ℕ) (B : List Row) := ∀ a∈B, ∀ j, n≤j → a j=0
end Superatom.Rows.Insert

namespace Superatom.Rows.Source
open _root_.Superatom.Rows.Insert

def pairSweep (n : ℕ) (t : Row) : List Row → List Row → Prop
  | [], C => C=[t]
  | a::B,C =>
    ∃ b R p q, pairSweep n t B (b::R) ∧
      _root_.Superatom.Rows.Insert.Run (written b n++written a n) [nilRow,nilRow] [p,q] ∧ C=p::q::R
variable {n i j : ℕ} {a t : Row} {A B C : List Row}

def trim (i : ℕ) (a : Row) : Row := fun j => a (i+j)
end Superatom.Rows.Source

namespace Superatom.Rows.Source
open _root_.Superatom.Rows.Insert

def active (n : ℕ) : List Row → List ℕ → Prop
  | _, [] => True
  | [], _::_ => False
  | _::A, [_] => total A 0=0
  | a::A,d::r::ds =>
      total A 0=0 ∧
        ∃ U, pairSweep n (trim 1 a) ((A.map (trim 1)).drop d) U ∧
          active n ((A.map (trim 1)).take d ++ U) (r::ds)
end Superatom.Rows.Source

namespace Superatom.Signature.Binary

abbrev Bits := List Bool

inductive Peel : ℕ → Bits → Bits → Prop
  | front {A} : Peel 0 (true::false::A) A
  | later {i A B x} : Peel i A B → Peel (i+1) (x::A) (x::B)

def Clean (A : Bits) := ∀ i B, ¬Peel i A B

inductive Joint : Bits → Bits → Bits → Bits → Prop
  | done (A B) : Joint A B A B
  | pair {i A B C D X Y} : Peel i A C → Peel i B D → Joint C D X Y → Joint A B X Y
variable {i j k : ℕ} {A B C D X Y U V W : Bits}

theorem Peel.after (p : Peel i A B) (q : Peel i A C) : B=C := by
  induction p generalizing C with
  | front => cases q;rfl
  | later _ ih =>
    cases q with
    | later f => exact congrArg (List.cons _) (ih f)

theorem Peel.before (p : Peel i A B) (q : Peel i C B) : A=C := by
  induction p generalizing C with
  | front => cases q;rfl
  | later _ ih =>
    cases q with
    | later f => exact congrArg (List.cons _) (ih f)

theorem Peel.braid (p : Peel i A B) (q : Peel j A C) (lt : i<j) :
    ∃ k D, j=k+2 ∧ i≤k ∧ Peel k B D ∧ Peel i C D := by
  induction p generalizing j C with
  | front =>
    cases q with
    | front => omega
    | later f =>
      cases f with
      | later g => exact ⟨_,_,rfl,Nat.zero_le _,g,.front⟩
  | @later i A B x _ ih =>
    cases q with
    | front => omega
    | later f =>
      obtain ⟨k,D,e,h,u,v⟩ := ih f (by omega)
      exact ⟨k+1,x::D,by omega,by omega,.later u,.later v⟩

theorem Peel.lift_late (p : Peel i A B) (q : Peel k B D) (le : i≤k) :
    ∃ C, Peel (k+2) A C ∧ Peel i C D := by
  induction p generalizing k D with
  | front => exact ⟨true::false::_,.later (.later q),.front⟩
  | @later i A B x _ ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases q with
      | later f =>
        obtain ⟨C,u,v⟩ := ih f (by omega)
        exact ⟨x::C,.later u,.later v⟩

theorem Peel.lift_early (p : Peel (k+2) A C) (q : Peel i C D) (le : i≤k) :
    ∃ B, Peel i A B ∧ Peel k B D := by
  induction q generalizing k A with
  | front =>
    cases p with
    | later f =>
      cases f with
      | later g => exact ⟨_,.front,g⟩
  | @later i C D x _ ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases p with
      | later f =>
        obtain ⟨B,u,v⟩ := ih f (by omega)
        exact ⟨x::B,.later u,.later v⟩

theorem Joint.extract (z : Joint A B X Y) (h : Clean X) (p : Peel i A C) :
    ∃ D, Peel i B D ∧ Joint C D X Y := by
  induction z generalizing i C with
  | done => exact False.elim (h _ _ p)
  | @pair j A B U V X Y f g z ih =>
    rcases lt_trichotomy i j with l|e|l
    · obtain ⟨k,D,r,w,u,v⟩ := p.braid f l
      subst j
      obtain ⟨W,c,t⟩ := ih h v
      obtain ⟨T,m,b⟩ := g.lift_early c w
      exact ⟨T,m,.pair u b t⟩
    · subst i
      rw [p.after f]
      exact ⟨_,g,z⟩
    obtain ⟨k,D,r,w,u,v⟩ := f.braid p l
    subst i
    obtain ⟨W,c,t⟩ := ih h u
    obtain ⟨T,m,b⟩ := g.lift_late c w
    exact ⟨T,m,.pair v b t⟩

theorem Joint.unique (z : Joint A B X Y) (h : Clean X)
    (g : Joint A C U V) (l : Clean U) (e : X=U → Y=V) : B=C := by
  induction z generalizing C with
  | done =>
    cases g with
    | done => exact e rfl
    | pair p _ _ => exact False.elim (h _ _ p)
  | pair p q _ ih =>
    obtain ⟨D,r,s⟩ := g.extract l p
    have v := ih h s e
    rw [v] at q
    exact q.before r
end Superatom.Signature.Binary
