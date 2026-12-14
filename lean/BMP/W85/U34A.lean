import BMP.W85.U33

namespace Superatom.Rows

def countdown : ℕ → List ℕ
  | 0 => []
  | m+1 => m :: countdown m

def rebuild : ℕ → List Row → List Row → List Row
  | _, [], B => B
  | i, u::A, B => rebuild (i+1) A (glue (erase i u) B)

theorem Straight.tail {u : Row} {B : List Row} (h : Straight (u::B)) : Straight B := by
  cases B with
  | nil => exact True.intro
  | cons v rest => exact h.2

theorem Straight.suffix (A B : List Row) (h : Straight (A++B)) : Straight B := by
  induction A with
  | nil => exact h
  | cons u rest ih => exact ih (Straight.tail h)

theorem rebuild_straight (i : ℕ) (A B : List Row) (h : Straight B) :
    Straight (rebuild i A B) := by
  induction A generalizing i B with
  | nil => exact h
  | cons u rest ih => exact ih (i+1) _ (sweep_straight (erase i u) B h)

theorem block_test (μ : Content) (i : ℕ) (A B : List Row) (tail : List ℕ) :
    Test μ i (A++B) (countdown A.length ++ tail) ↔
      Checks μ i A ∧ Test μ (i+A.length) (rebuild i A B) tail := by
  induction A generalizing i B with
  | nil => simp [countdown,Checks,rebuild]
  | cons u rest ih =>
    simp only [List.cons_append,List.length_cons,countdown,Test,Checks,rebuild,
      List.take_left,List.drop_left]
    rw [ih,show i+1+rest.length=i+(rest.length+1) by omega,and_assoc]

def splitSchedule : List ℕ → List ℕ
  | [] => []
  | m::ms => countdown m ++ splitSchedule ms

def Filter (μ : Content) : ℕ → List Row → List ℕ → Prop
  | _, _, [] => True
  | i, R, m::ms =>
    let A := R.take m
    let B := R.drop m
    Checks μ i A ∧ Filter μ (i+m) (rebuild i A B) ms

theorem rebuild_length (i : ℕ) (A B : List Row) :
    (rebuild i A B).length = A.length+B.length := by
  induction A generalizing i B with
  | nil => simp [rebuild]
  | cons u rest ih =>
    rw [rebuild,ih,glue_length,List.length_cons]
    omega

theorem split_equiv (μ : Content) (i : ℕ) (R : List Row) (ms : List ℕ)
    (enough : ms.sum ≤ R.length) :
    Test μ i R (splitSchedule ms) ↔ Filter μ i R ms := by
  induction ms generalizing i R with
  | nil => exact Iff.rfl
  | cons m ms ih =>
    rw [List.sum_cons] at enough
    let A := R.take m
    let B := R.drop m
    have e : A.length=m := by unfold A; rw [List.length_take,min_eq_left (by omega)]
    have z : A++B=R := List.take_append_drop _ _
    have cap : ms.sum ≤ (rebuild i A B).length := by
      have k := congrArg List.length z
      rw [List.length_append] at k
      rw [rebuild_length,k]
      omega
    have f := block_test μ i A B (splitSchedule ms)
    rw [z,e,ih (i+m) _ cap] at f
    exact f

theorem untouched (i j : ℕ) (A B : List Row) (late : i+A.length ≤ j) :
    total (rebuild i A B) j = total (A++B) j := by
  induction A generalizing i B with
  | nil => rfl
  | cons u rest ih =>
    rw [List.length_cons] at late
    rw [rebuild,ih _ _ (by omega)]
    have join (X Y : List Row) : total (X++Y) j = total X j + total Y j := by
      induction X with
      | nil => simp [total]
      | cons a xs h => rw [List.cons_append,total,h,total];omega
    rw [join,glue_total,erase,if_neg (by omega),List.cons_append,total,join]
    omega
end Superatom.Rows

namespace Superatom.Rows

def Yamanouchi (μ : Content) : ℕ → List Row → Prop
  | _, [] => True
  | i, u::rest => count u i = 0 ∧ u i = μ i ∧ Yamanouchi μ (i+1) rest

def Restricted (μ : Content) : ℕ → List Row → List ℕ → Prop
  | _, R, [] => ∀ j, total R j = 0
  | i, R, m::ms =>
    let A := R.take m
    let B := R.drop m
    Yamanouchi μ i A ∧ Restricted μ (i+m) (rebuild i A B) ms
variable {μ : Content} {i : ℕ} {u : Row} {A B : List Row}

theorem Remaining.head (h : Remaining μ i (u::B)) : count u i = 0 := by
  have aux (k : ℕ) (le : k ≤ i) : count u k = 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have e := h k
      rw [total,if_pos (by omega)] at e
      rw [count,ih (by omega)]
      omega
  exact aux i le_rfl

theorem Remaining.after (h : Remaining μ i (A++B)) (ck : Checks μ i A) :
    Remaining μ (i+A.length) (rebuild i A B) := by
  induction A generalizing i B with
  | nil => simpa [rebuild] using h
  | cons u rest ih =>
    rw [List.length_cons,show i+(rest.length+1)=i+1+rest.length by omega,rebuild]
    exact ih (h.peel ck.1) ck.2

theorem yama_equiv (straight : Straight (A++B)) (h : Remaining μ i (A++B)) :
    Checks μ i A ↔ Yamanouchi μ i A := by
  have aux (R : List Row) (z : Straight R) (a : ℕ)
      (p : ∀ t T, R=t::T → count t a=0) :
      Checks μ a R ↔ Yamanouchi μ a R := by
    induction R generalizing a with
    | nil => exact Iff.rfl
    | cons t rest ih =>
      have init := p _ _ rfl
      have next : ∀ v V, rest=v::V → count v (a+1)=0 := by
        rintro v V rfl
        have e := z.1 a
        omega
      rw [Checks,Yamanouchi,ih z.tail (a+1) next]
      exact ⟨fun q => ⟨init,q⟩,fun q => q.2⟩
  have top : Straight A := by
    have take_left (X Y : List Row) (s : Straight (X++Y)) : Straight X := by
      induction X with
      | nil => exact True.intro
      | cons t rest ih =>
        cases rest with
        | nil => exact True.intro
        | cons v vs => exact ⟨s.1,ih s.tail⟩
    exact take_left A B straight
  apply aux A top i
  rintro t T rfl
  exact Remaining.head h

theorem filter_equiv (μ : Content) (i : ℕ) (R : List Row) (ms : List ℕ)
    (enough : ms.sum ≤ R.length) (endOfContent : ∀ j, i + ms.sum ≤ j → μ j = 0)
    (straight : Straight R) (balance : Remaining μ i R) :
    Filter μ i R ms ↔ Restricted μ i R ms := by
  induction ms generalizing i R with
  | nil =>
    refine ⟨fun _ j => ?_,fun _ => True.intro⟩
    rw [balance j]
    split
    · rfl
    · exact endOfContent _ (by simpa using (show i ≤ j by omega))
  | cons m ms ih =>
    rw [List.sum_cons] at enough endOfContent
    let A := R.take m
    let B := R.drop m
    have e : A.length=m := by unfold A; rw [List.length_take,min_eq_left (by omega)]
    have z : A++B=R := List.take_append_drop _ _
    have s : Straight (A++B) := z.symm ▸ straight
    have t : Remaining μ i (A++B) := z.symm ▸ balance
    have q := yama_equiv s t
    have rest (ck : Checks μ i A) : Filter μ (i+m) (rebuild i A B) ms ↔
        Restricted μ (i+m) (rebuild i A B) ms := by
      have size := congrArg List.length z
      rw [List.length_append] at size
      have rem := t.after ck
      rw [e] at rem
      apply ih (i+m) (rebuild i A B) _ _ (rebuild_straight i A B (Straight.suffix A B s)) rem
      · rw [rebuild_length,size]
        omega
      · exact fun j hj => endOfContent j (by omega)
    exact ⟨fun a => ⟨q.mp a.1,(rest a.1).mp a.2⟩,
      fun a => ⟨q.mpr a.1,(rest (q.mpr a.1)).mpr a.2⟩⟩

theorem split_filter (μ : Content) (R : List Row) (ms : List ℕ)
    (enough : ms.sum ≤ R.length) (endOfContent : ∀ j, ms.sum ≤ j → μ j = 0)
    (straight : Straight R) (balance : ∀ j, total R j = μ j) :
    Test μ 0 R (splitSchedule ms) ↔ Restricted μ 0 R ms := by
  rw [split_equiv μ 0 R ms enough]
  exact filter_equiv μ 0 R ms enough (by simpa) straight (by intro j;simp [balance])
end Superatom.Rows

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x : Board} {p n : ℕ} {F G : Transform}

theorem row_count (h : Table n x) (i j : ℕ) :
    (_root_.Superatom.Rows.count (atRow i x) j : ℤ)=row x i j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have := h.nonneg i j
    rw [_root_.Superatom.Rows.count,Int.natCast_add,ih,row]
    unfold atRow
    omega

theorem all_straight (h : Table n x) (r i : ℕ) :
    _root_.Superatom.Rows.Straight ((List.range r).map (fun t => atRow (i+t) x)) := by
  induction r generalizing i with
  | zero => exact True.intro
  | succ r ih =>
    have c (j q : ℕ) : (List.range (q+1)).map (fun t => atRow (j+t) x) =
        atRow j x :: (List.range q).map (fun t => atRow (j+1+t) x) := by
      rw [List.range_succ_eq_map,List.map_cons,List.map_map]
      apply congrArg (List.cons (atRow j x))
      apply congrArg (fun f => List.map f (List.range q))
      funext t
      exact congrArg (fun u => atRow u x) (show j+t.succ=j+1+t by omega)
    rw [c]
    have e := ih (i+1)
    cases r with
    | zero => exact True.intro
    | succ r =>
      rw [c] at e ⊢
      refine ⟨?_,e⟩
      intro j
      have a := h.interlace i j
      rw [←row_count h,←row_count h] at a
      omega

theorem straight (h : Table n x) : _root_.Superatom.Rows.Straight (rows n x) := by
  simpa only [rows,Nat.zero_add] using all_straight h n 0
end Superatom.Tableaux

namespace Superatom.Rows.Insert
variable {x y z n : ℕ} {a b c : Row} {w : List ℕ}

theorem raised_here (a : Row) (i : ℕ) : 0<put a i i := by
  rw [put_read,if_pos rfl]
  omega

theorem past (h : Late a x) (q : 0<a y) : y≤x := by
  by_contra d
  rw [h _ (by omega)] at q
  omega

theorem commute (a : Row) (x y : ℕ) : put (put a x) y=put (put a y) x := by
  funext j
  simp only [put_read]
  omega

theorem transfer_stop (e : put b y=put a x) (small : ∀ j, n≤j → a j=0)
    (lt : x<n) : ∀ j, n≤j → b j=0 := by
  intro j h
  have f := congrFun e j
  rw [put_read b y j,put_read a x j,small j h,if_neg (by omega : j≠x)] at f
  omega

theorem Asc.terminal (s : Asc w a) (q : 0<a y) :
    ∃ p z, w=p++[z] ∧ y≤z ∧ 0<a z := by
  cases s with
  | empty => rw [nil_read] at q;omega
  | @snoc w a z _ l =>
    refine ⟨w,z,rfl,?_,raised_here _ _⟩
    by_cases eq : y=z
    · exact le_of_eq eq
    rw [put_read,if_neg eq,Nat.add_zero] at q
    exact past l q

theorem Asc.move_left (s : Asc w a) (l : Late a x) (lt : x<y) :
    Knuth (w++[y,x]) (y::(w++[x])) := by
  induction s generalizing x with
  | empty => exact .same _
  | @snoc w a z _ h ih =>
    have le : z≤x := past l (raised_here _ _)
    have k : Knuth (w++[z,y,x]) (y::(w++[z,x])) := by
      apply (Knuth.left w (Knuth.low le lt)).chain
      simpa only [List.append_assoc,List.cons_append,List.nil_append] using
        (ih h (by omega)).right [x]
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using k

theorem Asc.bump (s : Asc w a) (f : First a x y) :
    ∃ v b, Asc v b ∧ put b y=put a x ∧ Knuth (w++[x]) (y::v) := by
  induction s with
  | empty =>
    have h := f.2.1
    rw [nil_read] at h
    omega
  | @snoc w a z s l ih =>
    have xy := f.1
    by_cases prev : 0<a y
    · have old : First a x y := by
        refine ⟨xy,prev,?_⟩
        rintro ⟨j,g,t,u⟩
        exact f.2.2 ⟨j,g,t,by rw [put_read];omega⟩
      obtain ⟨v,b,t,e,k⟩ := ih old
      have yz := past l prev
      have tail : Late b z := fun j h =>
        transfer_stop (n:=z+1) e (fun i a => l i (by omega)) (by omega) j (by omega)
      refine ⟨v++[z],put b z,.snoc t tail,?_,?_⟩
      · rw [commute b z y,e,commute a x z]
      obtain ⟨p,u,eq,yu,pu⟩ := s.terminal prev
      have uz := past l pu
      have q : Knuth ((w++[z])++[x]) ((w++[x])++[z]) := by
        rw [eq]
        simpa only [List.append_assoc,List.cons_append,List.nil_append] using
          Knuth.left p (Knuth.high (show x<u by omega) uz)
      exact q.chain (k.right [z])
    have yz : y=z := by
      by_contra d
      have q := f.2.1
      rw [put_read,if_neg d,Nat.add_zero] at q
      exact prev q
    subst z
    have earlier : Late a x := by
      intro i h
      rcases lt_trichotomy i y with g|g|g
      · by_contra d
        exact f.2.2 ⟨i,h,g,by rw [put_read];omega⟩
      · subst i;omega
      exact l i g
    refine ⟨w++[x],put a x,.snoc s earlier,commute _ _ _,?_⟩
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using s.move_left earlier xy
end Superatom.Rows.Insert
