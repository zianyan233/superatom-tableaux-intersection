import BMP.W85.U35

namespace Superatom.Rows

def recRow (q : List Row) (a : Row) := glue a q

def rectify (A : List Row) : List Row := A.foldl recRow []
variable {a b : Row} {A B : List Row}

theorem Straight.prefix (A B : List Row) (h : Straight (A++B)) : Straight A := by
  induction A with
  | nil => exact True.intro
  | cons u A ih =>
    cases A with
    | nil => exact True.intro
    | cons v A =>
      simp only [List.cons_append] at h
      exact ⟨h.1,ih h.2⟩

theorem sweep_fixed (h : Straight ((a::A)++[b])) :
    sweep b (a::A)=(a,A++[b]) := by
  induction A generalizing a with
  | nil =>
    have v : Above a b := h.1
    simp only [sweep,v.fixed.1,v.fixed.2,List.nil_append]
  | cons u A ih =>
    simp only [List.cons_append] at h
    have v : Above a u := h.1
    rw [sweep,ih h.2]
    simp only [v.fixed.1,v.fixed.2,List.cons_append]

theorem glue_fixed (h : Straight (A++[b])) : glue b A=A++[b] := by
  cases A with
  | nil => rfl
  | cons a A => rw [glue,sweep_fixed h];rfl

theorem fold_fixed (h : Straight (A++B)) : B.foldl recRow A=A++B := by
  induction B generalizing A with
  | nil => simp
  | cons b B ih =>
    have w : Straight ((A++[b])++B) := by
      simpa only [List.append_assoc,List.singleton_append] using h
    rw [List.foldl_cons,recRow,glue_fixed (Straight.prefix _ _ w),ih w,
      List.append_assoc,List.singleton_append]

theorem rectify_fixed (h : Straight A) : rectify A=A := by
  exact fold_fixed (A:=[]) (B:=A) h

theorem rectify_last (A : List Row) (b : Row) : rectify (A++[b])=glue b (rectify A) := by
  rw [rectify,List.foldl_append]
  rfl
end Superatom.Rows

namespace Superatom.Rows

def inc (a : Row) : Row
  | 0 => 0
  | j+1 => a j

theorem inc_count (a : Row) (j : ℕ) : count (inc a) (j+1)=count a j := by
  induction j with
  | zero => rfl
  | succ j h => rw [count,h,inc,count]

theorem inc_bumped (a b : Row) (j : ℕ) :
    bumped (inc a) (inc b) (j+1)=bumped a b j := by
  induction j with
  | zero => rfl
  | succ j h => rw [bumped,h,inc_count,inc,bumped]

theorem inc_below (a b : Row) : below (inc a) (inc b)=inc (below a b) := by
  funext j
  cases j with
  | zero => rfl
  | succ j => rw [below,inc_bumped,inc_bumped,inc];rfl

theorem inc_cover (a b : Row) : cover (inc a) (inc b)=inc (cover a b) := by
  funext j
  cases j with
  | zero => rfl
  | succ j => rw [cover,inc_below,inc,inc,inc,inc];rfl

theorem inc_sweep (a : Row) (A : List Row) :
    sweep (inc a) (A.map inc)=(inc (sweep a A).1, (sweep a A).2.map inc) := by
  induction A with
  | nil => rfl
  | cons u A h =>
    simp only [List.map_cons,sweep,h,inc_below,inc_cover]

theorem inc_glue (a : Row) (A : List Row) :
    glue (inc a) (A.map inc)=(glue a A).map inc := by
  simp only [glue,inc_sweep,List.map_cons]

theorem inc_erase (a : Row) (i : ℕ) : erase (i+1) (inc a)=inc (erase i a) := by
  funext j
  cases j with
  | zero => simp [erase,inc]
  | succ j => simp [erase,inc]

theorem inc_total (A : List Row) : total (A.map inc)=inc (total A) := by
  funext j
  induction A with
  | nil => cases j <;> rfl
  | cons u A h =>
    rw [List.map_cons,total,h]
    cases j <;> rfl

theorem inc_fold (A B : List Row) :
    (B.map inc).foldl recRow (A.map inc)=(B.foldl recRow A).map inc := by
  induction B generalizing A with
  | nil => rfl
  | cons b B ih =>
    simp only [List.map_cons,List.foldl_cons,recRow,inc_glue,ih]

theorem inc_rectify (A : List Row) : rectify (A.map inc)=(rectify A).map inc :=
  inc_fold [] A

theorem inc_test (μ : Content) (i : ℕ) (T : List Row) (ds : List ℕ) :
    Test (inc μ) (i+1) (T.map inc) ds ↔ Test μ i T ds := by
  induction ds generalizing i T with
  | nil => exact Iff.rfl
  | cons d rest ih =>
    cases T with
    | nil => exact Iff.rfl
    | cons u T =>
      rw [List.map_cons,Test,Test,inc,inc,inc_erase,←List.map_take,←List.map_drop,
        inc_glue,←List.map_append,ih]
end Superatom.Rows

namespace Superatom.Rows
variable {n : ℕ} {h : Schedule} {μ : Content} {B : List Row} {u : Row}

theorem first_full (st : Straight (u::B)) : total (u::B) 0=u 0 := by
  induction B generalizing u with
  | nil => rfl
  | cons v B ih =>
    have h := st.1 0
    simp only [count] at h
    rw [total,ih st.tail]
    omega

theorem first_removal (tail : List ℕ) (st : Straight (u::B)) (bal : total (u::B) 0=μ 0) :
    Test μ 0 (u::B) (0::tail) ↔ Test μ 1 (glue (erase 0 u) B) tail := by
  rw [first_full st] at bal
  exact ⟨fun z => z.2,fun z => ⟨bal,z⟩⟩
end Superatom.Rows

namespace Superatom.Bins
open Signature Tropical

def bin (n : ℕ) (x : Tropical.Board) (j : ℕ) : Vec :=
  fun i => if i<n then (x (i,j)).toNat else 0

def twist (n : ℕ) (a : Vec) : Vec :=
  fun i => if i<n then a (nxt n i) else 0
end Superatom.Bins

namespace Superatom.Circuit
open Tropical Rows
variable {I : Type}
variable {f g : NFun I} {a b : RFun I}

abbrev Family (I : Type) := List (RFun I)

def read (A : Family I) (x : Vec I) : List Row := A.map (fun a => a x)
end Superatom.Circuit

namespace Superatom.Bins
open Tropical Signature

def columns (n : ℕ) (x : Tropical.Board) (p : ℕ) : Bins.Board :=
  (List.range p).map (bin n x)

def feed (n : ℕ) (x : Tropical.Board) (p : ℕ) : Bins.Board :=
  (List.range p).map (fun j => twist n (bin n x (j+1)))
end Superatom.Bins

namespace Superatom.Circuit
open Tropical Rows
variable {I : Type} {u : RFun I} {R A B : Family I}

def masked (i : ℕ) (u : RFun I) : RFun I := fun x => Rows.erase i (u x)
end Superatom.Circuit

namespace Superatom.Circuit
open Tropical Rows

def restRows (n : ℕ) : Family Coord := (List.range (n-1)).map (fun i => atRow (i+1))

def topRow : RFun Coord := masked 0 (atRow 0)
end Superatom.Circuit

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x : Board} {p n : ℕ} {F G : Transform}

theorem rows_head (p : ℕ) (x : Board) :
    rows (p+1) x=atRow 0 x :: read (restRows (p+1)) x := by
  rw [rows,List.range_succ_eq_map,List.map_cons,List.map_map,restRows,Circuit.read,List.map_map]
  rfl
end Superatom.Tableaux

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x : Board} {p k n i : ℕ} {F G : Transform}
  {μ ν : Content} {T : List Row}

theorem test_agree (i : ℕ) (eq : ∀ j, i≤j → μ j=ν j)
    (R : List Row) (ds : List ℕ) : Test μ i R ds ↔ Test ν i R ds := by
  induction ds generalizing i R with
  | nil => exact Iff.rfl
  | cons d ds ih =>
    cases R with
    | nil => exact Iff.rfl
    | cons u R =>
      rw [Test,Test,eq _ le_rfl]
      exact and_congr_right fun _ => ih _ (fun j h => eq j (by omega)) _

theorem schedule_len (k : ℕ) (μ : Content) (i p : ℕ) :
    (schedule k μ i p).length=p := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih => rw [schedule,List.length_cons,ih]

theorem schedule_shift (k i p : ℕ) (eq : ∀ j, ν j=μ (j+1)) :
    schedule k μ (i+1) p = schedule k ν i p := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih => rw [schedule,schedule,eq,ih]
end Superatom.Tableaux

namespace Superatom.Bins
open Rows Circuit Tableaux Tropical

def rowOf (B : Bins.Board) (i : ℕ) : Row := fun j => (B[j]?.getD blank) i

def sheet (n : ℕ) (B : Bins.Board) : List Row :=
  (List.range n).map (rowOf B)

def record (n : ℕ) (B : Bins.Board) := rectify (sheet n B)

def passes (n : ℕ) (ds : List ℕ) (B : Bins.Board) :=
  Test (total (record n B)) 0 (record n B) ds
variable {n p i j : ℕ} {x : Tropical.Board}

theorem at_letter (f : ℕ → Bins.Vec) (p i j : ℕ) :
    rowOf ((List.range p).map f) i j=if j<p then f j i else 0 := by
  rw [rowOf,List.getElem?_map]
  by_cases q : j<p
  · rw [List.getElem?_range q,if_pos q];rfl
  · rw [List.getElem?_eq_none (by rw [List.length_range];omega : (List.range p).length ≤ j),if_neg q]
    rfl

theorem feed_cell (h : Table (p+1) x) (hi : i<p+1) (j : ℕ) :
    rowOf (feed (p+1) x p) i j=atRow (nxt (p+1) i) x (j+1) := by
  rw [feed,at_letter]
  by_cases q : j<p
  · simp only [if_pos q,twist,if_pos hi,bin,if_pos (nx hi),atRow]
  simp only [if_neg q,atRow,h.bounded _ (j+1) (Or.inr (by omega)),Int.toNat_zero]

theorem k_sheet (h : Table (p+1) x) :
    (sheet (p+1) (feed (p+1) x p)).map inc=
      read (restRows (p+1)) x ++ [topRow x] := by
  simp only [sheet,List.range_succ,List.map_append,List.map_map,List.map_cons,List.map_nil,
    Circuit.read,restRows,Nat.add_sub_cancel]
  apply joinEq List.append
  · apply List.map_congr_left
    intro i hi
    have q := List.mem_range.mp hi
    funext j
    change inc (rowOf (feed (p+1) x p) i) j=atRow (i+1) x j
    cases j with
    | zero =>
      simp only [inc,atRow,no_small h (i+1) 0 (by omega),Int.toNat_zero]
    | succ j =>
      rw [inc,feed_cell h (by omega),nxt,if_pos (by omega : i+1<p+1)]
  · apply congrArg (fun a => [a])
    funext j
    change inc (rowOf (feed (p+1) x p) p) j=Rows.erase 0 (atRow 0 x) j
    cases j with
    | zero => rfl
    | succ j =>
      rw [inc,feed_cell h (by omega),nxt,if_neg (by omega : ¬p+1<p+1),
        Rows.erase,if_neg (by omega : j+1≠0)]
end Superatom.Bins

namespace Superatom.Bins
open Tableaux Tropical Rows

inductive Bounded : List ℕ → Prop
  | nil : Bounded []
  | step {d ds} : d≤List.length ds → Bounded ds → Bounded (d::ds)
variable {p n i : ℕ} {μ : Content} {h : Schedule} {f : ℤ} {T : List Row}
  {b : Bool} {x : Tropical.Board}

theorem Bounded.pad {ds : List ℕ} (good : Bounded ds) (room : ds.length≤T.length) :
    Test μ i (T++Rows.pad 1) ds ↔ Test μ i T ds := by
  induction good generalizing T i with
  | nil => exact Iff.rfl
  | @step d ds h _ ih =>
    cases T with
    | nil => simp at room
    | cons a T =>
      simp only [List.length_cons] at room
      rw [List.cons_append,Test,Test]
      change a i=μ i ∧ Test μ (i+1) (after a (T++Rows.pad 1) d i) _ ↔
        a i=μ i ∧ Test μ (i+1) (after a T d i) _
      rw [after_pad _ _ d _ _ (by omega)]
      exact and_congr_right fun _ => ih (by rw [after_len];omega)
end Superatom.Bins

namespace Superatom.Bins
open Tableaux Tropical Rows Circuit
variable {n p k : ℕ} {x : Tropical.Board} {μ : Content} {ms ds : List ℕ}

theorem schedule_bound (k : ℕ) (μ : Content) (i p : ℕ) :
    Bounded (schedule k μ i p) := by
  induction p generalizing i with
  | zero => exact .nil
  | succ p ih =>
    exact .step (by rw [schedule_len];exact min_le_left _ _) (ih (i+1))

theorem down_bound (d : ℕ) (b : Bounded ds) :
    Bounded (countdown d ++ ds) ∧ (countdown d ++ ds).length=d+ds.length := by
  induction d with
  | zero => simpa only [countdown,List.nil_append,Nat.zero_add] using And.intro b (Eq.refl ds.length)
  | succ d ih =>
    rw [countdown,List.cons_append,List.length_cons]
    exact ⟨.step (by rw [ih.2];omega) ih.1,by rw [ih.2];omega⟩

theorem blocks_bound (ms : List ℕ) :
    Bounded (splitSchedule ms) ∧ (splitSchedule ms).length=ms.sum := by
  induction ms with
  | nil => exact ⟨.nil,rfl⟩
  | cons m ms ih =>
    have q := down_bound m ih.1
    rw [splitSchedule,List.sum_cons,←ih.2]
    exact q

theorem sheet_whole (h : Table n x) : sheet (n+1) (columns (n+1) x n)=rows (n+1) x := by
  rw [sheet,columns,rows]
  apply List.map_congr_left
  intro i hi
  have q := List.mem_range.mp hi
  funext j
  rw [at_letter]
  by_cases e : j<n
  · simp only [if_pos e,bin,if_pos q,atRow]
  simp only [if_neg e,atRow,h.bounded i j (.inr (by omega)),Int.toNat_zero]

theorem record_whole (h : Table n x) :
    record (n+1) (columns (n+1) x n)=rows n x ++ pad 1 := by
  have a : _root_.Superatom.Rows.Straight (rows (n+1) x) := by
    simpa only [rows,Nat.zero_add] using all_straight h (n+1) 0
  have b : atRow n x=blank := by
    funext j
    simp only [atRow,h.bounded _ _ (Or.inl (Nat.le_refl n)),Int.toNat_zero,blank]
  rw [record,sheet_whole h,rectify_fixed a,rows_last,b]
  rfl

theorem bounded_test (h : Table n x) (e : content n x=μ)
    (b : Bounded ds) (len : ds.length=n) :
    Test μ 0 (rows n x) ds ↔ passes (n+1) ds (columns (n+1) x n) := by
  have a : total (rows n x ++ pad 1)=μ := by
    funext j
    rw [add_total]
    change total (rows n x) j+(0+0)=μ j
    exact congrFun e j
  rw [passes,record_whole h,a]
  exact (b.pad (by rw [len,rows_size])).symm

theorem columns_test (k : ℕ) (h : Table n x) (e : content n x=μ) :
    Kat k n x ↔ passes (n+1) (schedule k μ 0 n) (columns (n+1) x n) := by
  rw [Kat,e]
  exact bounded_test h e (schedule_bound k μ 0 n) (schedule_len k μ 0 n)

theorem block_columns (h : Table n x) (e : content n x=μ) (l : ms.sum=n) :
    Test μ 0 (rows n x) (splitSchedule ms) ↔
      passes (n+1) (splitSchedule ms) (columns (n+1) x n) :=
  bounded_test h e (blocks_bound ms).1 ((blocks_bound ms).2.trans l)

theorem feed_raw (h : Table (p+1) x) :
    (record (p+1) (feed (p+1) x p)).map inc =
      glue (Rows.erase 0 (atRow 0 x)) (read (restRows (p+1)) x) := by
  have st := straight h
  rw [rows_head] at st
  rw [record,←inc_rectify,k_sheet h,rectify_last,rectify_fixed st.tail]
  rfl

theorem feed_test (h : Table (p+1) x) (e : content (p+1) x=μ) (ds : List ℕ) :
    Test μ 0 (rows (p+1) x) (0::ds) ↔ passes (p+1) ds (feed (p+1) x p) := by
  have st := straight h
  have a := congrArg total (feed_raw h)
  rw [inc_total] at a
  have good : total (rows (p+1) x)=μ := e
  rw [rows_head] at good st ⊢
  rw [first_removal ds st (congrFun good 0),passes,←inc_test _ 0,feed_raw h,a]
  apply test_agree
  intro j hj
  rw [←good,glue_total,total,Rows.erase,if_neg (by omega : j≠0)]
end Superatom.Bins

namespace Superatom.Tableaux.Paper
open Tropical Rows Signature.Binary
open Bins (passes feed columns)

def GridMeet (k : ℕ) : Prop :=
  ∀ {p : ℕ} {μ : Content} {x : Board} {ms : List ℕ},
    Shape k (p+1) μ → Table (p+1) x → content (p+1) x=μ →
    Split k μ 0 (p+1) ms →
    (passes (p+2) (schedule k μ 0 (p+1)) (columns (p+2) x (p+1)) ↔
      passes (p+2) (splitSchedule ms) (columns (p+2) x (p+1)) ∧
      passes (p+1) (schedule k (lower μ) 0 p) (feed (p+1) x p))

def CarrierAtBlocks (k : ℕ) : Prop :=
  ∀ {p : ℕ} {μ : Content} {x y z : Board} {ms : List ℕ},
    Shape k (p+1) μ → Table (p+1) x → content (p+1) x=μ →
    Table p z → content p z=lower μ → Horizontal p (μ 0) z y →
    rotate (p+1) p y x → Split k μ 0 (p+1) ms →
    passes (p+2) (splitSchedule ms) (columns (p+2) x (p+1)) →
    (passes (p+1) (schedule k (lower μ) 0 p) (feed (p+1) x p) ↔
      passes (p+1) (schedule k (lower μ) 0 p) (columns (p+1) z p))

def RowMeet (k : ℕ) : Prop :=
  ∀ {p : ℕ} {μ : Content} {x : Board} {ms : List ℕ},
    Shape k (p+1) μ → Table (p+1) x → content (p+1) x=μ →
    Split k μ 0 (p+1) ms →
    (Test μ 0 (rows (p+1) x) (schedule k μ 0 (p+1)) ↔
      Test μ 0 (rows (p+1) x) (splitSchedule ms) ∧
      Test μ 0 (rows (p+1) x) (0::schedule k μ 1 p))

theorem meet_records (k : ℕ) : GridMeet k ↔ RowMeet k := by
  have same {p : ℕ} {μ : Content} {x : Board} (t : Table (p+1) x) (c : content (p+1) x=μ) :
      Test μ 0 (rows (p+1) x) (schedule k μ 0 (p+1)) ↔
        passes (p+2) (schedule k μ 0 (p+1)) (columns (p+2) x (p+1)) :=
    Bins.bounded_test t c (Bins.schedule_bound k μ 0 (p+1)) (schedule_len k μ 0 (p+1))
  constructor
  · intro h p μ x ms s t c b
    rw [same t c,Bins.block_columns t c b.sum_eq,Bins.feed_test t c,
      schedule_shift k 0 p (ν:=lower μ) (μ:=μ) (fun _ => rfl)]
    exact h s t c b
  intro h p μ x ms s t c b
  have q := h s t c b
  rwa [same t c,Bins.block_columns t c b.sum_eq,Bins.feed_test t c,
    schedule_shift k 0 p (ν:=lower μ) (μ:=μ) (fun _ => rfl)] at q

theorem guarded_carrier (k : ℕ) (meet : GridMeet k) :
    PanelLaw k ↔ CarrierAtBlocks k := by
  constructor
  · intro h p μ x y z ms s t c u f g r b a
    have q := h s t c u f g r b
    rw [Bins.columns_test k t c,Bins.block_columns t c b.sum_eq,
      Bins.columns_test k u f] at q
    have eq := (meet s t c b).symm.trans q
    exact ⟨fun e => (eq.mp ⟨a,e⟩).2,fun e => (eq.mpr ⟨a,e⟩).2⟩
  intro h p μ x y z ms s t c u f g r b
  rw [Bins.columns_test k t c,Bins.block_columns t c b.sum_eq,
    Bins.columns_test k u f]
  exact (meet s t c b).trans (and_congr_right (h s t c u f g r b))
end Superatom.Tableaux.Paper
