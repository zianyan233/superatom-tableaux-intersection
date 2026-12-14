import BMP.W85.U41

namespace Superatom.Tropical
variable {I J K : Type}

def Pass (A : Program I J) (x : Vec I) := ∀ j, compute A x j = 0

def ray (x e : Vec I) (m : ℤ) : Vec I := fun i => m*x i + e i

theorem compare_ray {u v a b m : ℤ} (lt : u < v) (hm : 0 ≤ m) (big : a-b ≤ m) :
    m*u+a ≤ m*v+b := by
  have q := Int.mul_le_mul_of_nonneg_left (show 1 ≤ v-u by omega) hm
  rw [Int.mul_sub,Int.mul_one] at q
  omega

theorem stable_max (u v a b : ℤ) :
    ∃ k c : ℤ, ∀ m : ℤ, k ≤ m → max (m*u+a) (m*v+b)=m*max u v+c := by
  rcases Int.lt_trichotomy u v with e|e|e
  · refine ⟨max 0 (a-b),b,fun m big => ?_⟩
    rw [Int.max_eq_right (Int.le_of_lt e),Int.max_eq_right (compare_ray (a:=a) (b:=b) (m:=m) e (by omega) (by omega))]
  · subst v
    exact ⟨0,max a b,fun _ _ => by rw [Int.max_self]; omega⟩
  · refine ⟨max 0 (b-a),a,fun m big => ?_⟩
    rw [Int.max_eq_left (Int.le_of_lt e),Int.max_eq_left (compare_ray (a:=b) (b:=a) (m:=m) e (by omega) (by omega))]

theorem stable (t : Expr I) (x e : Vec I) :
    ∃ k c : ℤ, ∀ m : ℤ, k ≤ m → eval (ray x e m) t=m*eval x t+c := by
  induction t with
  | zero => exact ⟨0,0,fun _ _ => by simp [eval]⟩
  | input i => exact ⟨0,e i,fun _ _ => rfl⟩
  | add a b ia ib =>
    obtain ⟨p,A,h⟩ := ia
    obtain ⟨q,B,g⟩ := ib
    refine ⟨max p q,A+B,fun m hm => ?_⟩
    rw [eval,h m (by omega),g m (by omega),eval,Int.mul_add]
    omega
  | sub a b ia ib =>
    obtain ⟨p,A,h⟩ := ia
    obtain ⟨q,B,g⟩ := ib
    refine ⟨max p q,A-B,fun m hm => ?_⟩
    rw [eval,h m (by omega),g m (by omega),eval,Int.mul_sub]
    omega
  | top a b ia ib =>
    obtain ⟨p,A,h⟩ := ia
    obtain ⟨q,B,g⟩ := ib
    obtain ⟨r,C,mx⟩ := stable_max (eval x a) (eval x b) A B
    refine ⟨max r (max p q),C,fun m hm => ?_⟩
    rw [eval,h m (by omega),g m (by omega),eval,mx m (by omega)]

theorem ray_closed (A : Program I J) (x e : Vec I)
    (all : ∀ m : ℤ, 0 < m → Pass A (ray x e m)) : Pass A x := by
  intro j
  obtain ⟨k,c,q⟩ := stable (A j) x e
  let m := max 1 k
  have a := all m (by unfold m;omega) j
  have b := all (m+1) (by unfold m;omega) j
  unfold compute at a b ⊢
  rw [q m (by unfold m;omega)] at a
  rw [q _ (by unfold m;omega),Int.add_mul,Int.one_mul] at b
  omega

theorem homogeneous (t : Expr I) (x : Vec I) (m : ℤ) (hm : 0 ≤ m) :
    eval (fun i => m*x i) t = m*eval x t := by
  induction t with
  | zero => simp [eval]
  | input i => rfl
  | add a b ia ib => rw [eval,ia,ib,eval,Int.mul_add]
  | sub a b ia ib => rw [eval,ia,ib,eval,Int.mul_sub]
  | top a b ia ib =>
    rw [eval,ia,ib,eval]
    rcases Int.le_total (eval x a) (eval x b) with e|e
    · rw [Int.max_eq_right e,Int.max_eq_right (Int.mul_le_mul_of_nonneg_left e hm)]
    · rw [Int.max_eq_left e,Int.max_eq_left (Int.mul_le_mul_of_nonneg_left e hm)]

def unit [DecidableEq I] (a : I) : Vec I := fun i => if i=a then 1 else 0

def erase [DecidableEq I] (a : I) : Program I I := fun i => if i=a then .zero else .input i

theorem pass_compose (A : Program I J) (B : Program J K) (x : Vec I) :
    Pass (compose A B) x ↔ Pass B (compute A x) := by
  unfold Pass
  rw [compose_exact]

theorem erase_pass [DecidableEq I] (a : I) (A : Program I J) (x : Vec I)
    (m : ℤ) (hm : 0 < m) (h : Pass (compose (erase a) A) x) :
    Pass (compose (erase a) A) (ray x (unit a) m) := by
  rw [pass_compose] at h ⊢
  have t : compute (erase a) (ray x (unit a) m) = fun i => m*compute (erase a) x i := by
    funext i
    by_cases e : i=a <;> simp [compute,erase,e,eval,ray,unit]
  rw [t]
  intro j
  unfold compute
  rw [homogeneous _ _ _ (Int.le_of_lt hm)]
  have eq := h j
  unfold compute at eq
  rw [eq,Int.mul_zero]
end Superatom.Tropical

namespace Superatom.Tropical

def bump (x : Board) (a : ℕ) (m : ℤ) : Board := ray x (unit (0,a)) m
variable {x y : Board} {n a : ℕ} {m : ℤ}

theorem row_bump (x : Board) (a r j : ℕ) (m : ℤ) :
    row (bump x a m) r j = m*row x r j + if r=0 ∧ a<j then 1 else 0 := by
  induction j with
  | zero => simp [row]
  | succ j ih =>
    rw [row,ih,row,Int.mul_add]
    simp only [bump,ray,unit,Prod.mk.injEq]
    split <;> split <;> split <;> omega

theorem wt_bump (x : Board) (a j n : ℕ) (m : ℤ) :
    wt (bump x a m) j n = m*wt x j n + if 0<n ∧ j=a then 1 else 0 := by
  induction n with
  | zero => simp [wt]
  | succ r ih =>
    rw [wt,ih,wt,Int.mul_add]
    simp only [bump,ray,unit,Prod.mk.injEq]
    split <;> split <;> split <;> omega

theorem Table.insert (h : Table n x) (ha : a < n) (hm : 0 < m) :
    Table n (bump x a m) := by
  constructor
  · intro i j
    have q := Int.mul_nonneg (Int.le_of_lt hm) (h.nonneg i j)
    simp only [bump,ray,unit]
    split <;> omega
  · intro i j e
    have ne : (i,j) ≠ (0,a) := by intro ep; cases ep; omega
    simp [bump,ray,unit,ne,h.bounded i j e]
  · intro i j
    have q := Int.mul_le_mul_of_nonneg_left (h.interlace i j) (Int.le_of_lt hm)
    rw [row_bump,row_bump,if_neg (by omega : ¬(i+1=0 ∧ a<j+1))]
    split <;> omega

def Dist (n : ℕ) (x y : Board) (m : ℤ) :=
  ∀ j, j<n → wt y j n = m*wt x j n + if j=0 then 1 else 0

theorem Dist.first (h : Dist n x y m) (hn : 2 ≤ n) (hx : Full n x) (hm : 0 < m) :
    wt y 1 n < wt y 0 n := by
  have a := h 0 (by omega)
  have b := h 1 (by omega)
  have t : m*wt x 1 n ≤ m*wt x 0 n := Int.mul_le_mul_of_nonneg_left (hx.weak 0 (by omega)) (Int.le_of_lt hm)
  rw [if_pos (rfl : (0:ℕ)=0)] at a; rw [if_neg (by omega : (1:ℕ)≠0)] at b
  omega

theorem Dist.full (h : Dist n x y m) (hx : Full n x) (hy : Table n y)
    (hm : 0 < m) : Full n y := by
  refine ⟨hy,?_,?_⟩
  · intro j hj
    have p := Int.mul_pos hm (hx.positive j hj)
    rw [h j hj]
    split <;> omega
  · intro j hj
    have p := Int.mul_le_mul_of_nonneg_left (hx.weak j hj) (Int.le_of_lt hm)
    rw [h (j+1) hj,h j (by omega),if_neg (by omega : j+1 ≠ 0)]
    split <;> omega

theorem direct_dist (x : Board) (m : ℤ) (hn : 0 < n) : Dist n x (bump x 0 m) m := by
  intro j _
  rw [wt_bump]
  simp only [hn,true_and]

theorem Rotation.dist {F G : Transform} (h : Rotation n F G) (hn : 0 < n)
    (hx : Table n x) (hm : 0 < m) :
    Dist n x (compute G (bump (compute F x) (n-1) m)) m := by
  have hy := h.forward x hx
  have expanded := hy.insert (by omega : n-1 < n) hm
  intro j hj
  cases j with
  | zero =>
    have old := h.cycle_head _ hy
    rw [h.inverse _ hx] at old
    rw [h.cycle_head _ expanded,wt_bump,←old,if_pos ⟨hn,rfl⟩,if_pos rfl]
  | succ j =>
    have old := h.cycle_tail _ hy j hj
    rw [h.inverse _ hx] at old
    rw [h.cycle_tail _ expanded j hj,wt_bump,←old,if_neg (by omega : ¬ (0<n ∧ j=n-1)),
      if_neg (by omega : j+1 ≠ 0)]
end Superatom.Tropical

namespace Superatom.Tropical
variable {J K : Type} {n : ℕ} {x : Board} {F G : Transform}

def firstTest (A : Program Coord J) := compose (erase (0,0)) A

def finalTest (n : ℕ) (B : Program Coord K) := compose (erase (0,n-1)) B

theorem remove_strict (hn : 2 ≤ n) (rotation : Rotation n F G)
    (A : Program Coord J) (B : Program Coord K)
    (strict : ∀ y, Full n y → wt y 1 n < wt y 0 n →
      (Pass (firstTest A) y ↔ Pass (finalTest n B) (compute F y)))
    (hx : Full n x) :
    Pass (firstTest A) x ↔ Pass (finalTest n B) (compute F x) := by
  constructor
  · intro keep
    rw [← pass_compose]
    apply ray_closed _ _ (unit (0,0))
    intro m hm
    let y := bump x 0 m
    have q := direct_dist x m (by omega : 0 < n)
    have hy := q.full hx (hx.toTable.insert (by omega) hm) hm
    have p : Pass (firstTest A) y := erase_pass (0,0) A x m hm keep
    rw [pass_compose]
    exact (strict y hy (q.first hn hx hm)).mp p
  · intro keep
    have hx' := rotation.forward x hx.toTable
    have back : Pass (compose G (firstTest A)) (compute F x) := by
      apply ray_closed _ _ (unit (0,n-1))
      intro m hm
      let t := bump (compute F x) (n-1) m
      let y := compute G t
      have good : Table n t := hx'.insert (by omega) hm
      have q := rotation.dist (by omega) hx.toTable hm
      have hy : Full n y := q.full hx (rotation.backward _ good) hm
      have p : Pass (finalTest n B) t := erase_pass (0,n-1) B (compute F x) m hm keep
      rw [pass_compose]
      apply (strict y hy (q.first hn hx hm)).mpr
      unfold y
      rw [rotation.rev_inverse _ good]
      exact p
    rw [pass_compose,rotation.inverse _ hx.toTable] at back
    exact back
end Superatom.Tropical

namespace Superatom.Circuit
open Tropical Rows
variable {I : Type}

def HasRow (u : RFun I) := ∀ j, Enc (fun x => u x j)
variable {f g : NFun I} {a b : RFun I}

theorem HasRow.cumulative (ha : HasRow a) (j : ℕ) : Enc (fun x => Rows.count (a x) j) := by
  induction j with
  | zero => exact enc_zero
  | succ j ih => exact ih.add (ha j)

theorem HasRow.bumped (ha : HasRow a) (hb : HasRow b) (j : ℕ) :
    Enc (fun x => Rows.bumped (a x) (b x) j) := by
  induction j with
  | zero => exact enc_zero
  | succ j ih => exact (ih.add (hb j)).inf (ha.cumulative j)

theorem HasRow.below (ha : HasRow a) (hb : HasRow b) :
    HasRow (fun x => Rows.below (a x) (b x)) :=
  fun j => (ha.bumped hb (j+1)).sub (ha.bumped hb j)

theorem HasRow.cover (ha : HasRow a) (hb : HasRow b) :
    HasRow (fun x => Rows.cover (a x) (b x)) :=
  fun j => ((ha j).add (hb j)).sub (ha.below hb j)

def Has (A : Family I) := ∀ u ∈ A, HasRow u
variable {A B : Family I}

theorem has_nil : Has ([] : Family I) := fun _ h => by cases h

theorem Has.head (h : Has (a::A)) : HasRow a := h a (List.mem_cons_self ..)

theorem Has.tail (h : Has (a::A)) : Has A := fun u m => h u (List.mem_cons_of_mem a m)

theorem Has.cons (h : Has A) (ha : HasRow a) : Has (a::A) := by
  intro u e
  rcases List.mem_cons.mp e with e|e
  · exact e.symm ▸ ha
  · exact h u e

def swept (a : RFun I) : Family I → RFun I × Family I
  | [] => (a,[])
  | u::A =>
    let p := swept a A
    ((fun x => Rows.cover (u x) (p.1 x)), (fun x => Rows.below (u x) (p.1 x))::p.2)

def join (a : RFun I) (A : Family I) := (swept a A).1 :: (swept a A).2

theorem Has.swept_ok (h : Has A) (ha : HasRow a) :
    HasRow (swept a A).1 ∧ Has (swept a A).2 := by
  induction A with
  | nil => exact ⟨ha,has_nil⟩
  | cons u A ih =>
    obtain ⟨hc,hb⟩ := ih h.tail
    exact ⟨h.head.cover hc,hb.cons (h.head.below hc)⟩

theorem Has.join_ok (h : Has A) (ha : HasRow a) : Has (join a A) := by
  obtain ⟨b,c⟩ := h.swept_ok ha
  exact c.cons b

theorem swept_exact (A : Family I) (a : RFun I) (x : Vec I) :
    _root_.Superatom.Rows.sweep (a x) (read A x) = ((swept a A).1 x,read (swept a A).2 x) := by
  induction A with
  | nil => rfl
  | cons v A ih =>
    change _root_.Superatom.Rows.sweep (a x) (v x::read A x) = _
    rw [_root_.Superatom.Rows.sweep,ih]
    rfl

theorem join_exact (A : Family I) (a : RFun I) (x : Vec I) :
    read (join a A) x = glue (a x) (read A x) := by
  rw [glue,swept_exact]
  rfl
end Superatom.Circuit

namespace Superatom.Circuit
open Tropical Rows
variable {I : Type} {u : RFun I} {R A B : Family I}

theorem HasRow.masked_ok (h : HasRow u) (i : ℕ) : HasRow (masked i u) := by
  intro j
  by_cases eq : j=i
  · simp only [masked,Rows.erase,if_pos eq]
    exact enc_zero
  · simp only [masked,Rows.erase,if_neg eq]
    exact h j

theorem Has.append (a : Has A) (b : Has B) : Has (A++B) := by
  intro u e
  rcases List.mem_append.mp e with m|m
  · exact a u m
  · exact b u m

theorem Has.take (h : Has R) (d : ℕ) : Has (R.take d) :=
  fun a m => h a (List.mem_of_mem_take m)

theorem Has.drop (h : Has R) (d : ℕ) : Has (R.drop d) :=
  fun a m => h a (List.mem_of_mem_drop m)

def post (u : RFun I) (R : Family I) (d i : ℕ) :=
  R.take d ++ join (masked i u) (R.drop d)

theorem Has.post_ok (h : Has (u::R)) (d i : ℕ) : Has (post u R d i) :=
  (h.tail.take d).append ((h.tail.drop d).join_ok (h.head.masked_ok i))

theorem post_exact (u : RFun I) (R : Family I) (d i : ℕ) (x : Vec I) :
    read (post u R d i) x = after (u x) (read R x) d i := by
  have cat (P Q : Family I) : read (P++Q) x = read P x ++ read Q x := List.map_append
  rw [post,cat,join_exact,after]
  simp only [read,List.map_take,List.map_drop,masked]

theorem post_len (u : RFun I) (R : Family I) (d i : ℕ) :
    (post u R d i).length=R.length+1 := by
  have e := congrArg List.length (post_exact u R d i (fun _ => 0))
  rw [after_len] at e
  simpa only [read,List.length_map] using e

theorem Has.totals (h : Has A) (j : ℕ) : Enc (fun x => total (read A x) j) := by
  induction A with
  | nil => exact enc_zero
  | cons u A ih => exact (h.head j).add (ih h.tail)

theorem checker (M : ℕ → NFun I) (enc : ∀ j, Enc (M j)) (i : ℕ)
    (A : Family I) (h : Has A) (ds : List ℕ) (fuel : ds.length ≤ A.length) :
    ∃ f : NFun I, Enc f ∧ ∀ x, f x = 0 ↔ Test (fun j => M j x) i (read A x) ds := by
  induction ds generalizing i A with
  | nil => exact ⟨_,enc_zero,fun _ => ⟨fun _ => True.intro,fun _ => rfl⟩⟩
  | cons d ds ih =>
    cases A with
    | nil => simp at fuel
    | cons u R =>
      obtain ⟨f,ef,b⟩ := ih (i+1) (post u R d i) (h.post_ok d i)
        (by rw [post_len];simp at fuel;omega)
      have z := (((h.head i).sub (enc i)).add ((enc i).sub (h.head i))).add ef
      refine ⟨_,z,fun x => ?_⟩
      change (u x i-M i x)+(M i x-u x i)+f x=0 ↔
        (u x i=M i x ∧ Test (fun j => M j x) (i+1) (after (u x) (read R x) d i) ds)
      rw [← post_exact,← b]
      omega

def nativeTest (A : Family I) (i : ℕ) (ds : List ℕ) (x : Vec I) :=
  Test (total (read A x)) i (read A x) ds

theorem circuit (i : ℕ) (R : Family I) (h : Has R) (ds : List ℕ)
    (fuel : ds.length ≤ R.length) :
    ∃ P : Program I Unit, ∀ x, Pass P x ↔ nativeTest R i ds x := by
  obtain ⟨f,⟨t,ht⟩,run⟩ := checker (fun j x => total (read R x) j) h.totals i R h ds fuel
  refine ⟨fun _ => t,fun x => ?_⟩
  have q : f x=0 ↔ nativeTest R i ds x := run x
  rw [← q]
  constructor
  · intro p
    have z := p ()
    change eval x t = 0 at z
    rw [ht] at z
    omega
  · intro p _
    change eval x t=0
    exact (ht x).trans (congrArg (fun a : ℕ => (a:ℤ)) p)
end Superatom.Circuit

namespace Superatom.Circuit
open Tropical Rows

def kRows (n : ℕ) : Family Coord := join topRow (restRows n)

def dRows (n : ℕ) : Family Coord :=
  (List.range n).map (fun i => masked (n-1) (atRow i))

def kTest (n : ℕ) (ds : List ℕ) := nativeTest (kRows n) 1 ds

def dTest (n : ℕ) (ds : List ℕ) := nativeTest (dRows n) 0 ds

theorem atRow_ok (i : ℕ) : HasRow (atRow i) := fun j => enc_input (i,j)

theorem kRows_ok (n : ℕ) : Has (kRows n) := by
  have h : Has (restRows n) := by
    intro u e
    obtain ⟨i,_,q⟩ := List.mem_map.mp e
    subst u
    exact atRow_ok _
  exact h.join_ok ((atRow_ok 0).masked_ok 0)

theorem kRows_length (n : ℕ) (hn : 1≤n) : (kRows n).length=n := by
  have e := congrArg List.length (join_exact (restRows n) topRow (fun _ => 0))
  rw [glue_length] at e
  simp only [read,List.length_map,restRows,List.length_range] at e
  unfold kRows restRows
  omega

theorem dRows_ok (n : ℕ) : Has (dRows n) := by
  intro u e
  obtain ⟨i,_,q⟩ := List.mem_map.mp e
  subst u
  exact (atRow_ok _).masked_ok _

theorem dRows_length (n : ℕ) : (dRows n).length=n := by
  simp only [dRows,List.length_map,List.length_range]

def wipe (a : ℕ) (x : Board) := compute (Tropical.erase (0,a)) x

theorem atRow_wipe (a : ℕ) (x : Board) (i j : ℕ) (ne : i ≠ 0 ∨ j≠a) :
    atRow i (wipe a x) j = atRow i x j := by
  have p : (i,j) ≠ (0,a) := by simp only [ne_eq,Prod.mk.injEq];omega
  simp only [wipe,atRow,compute,Tropical.erase,if_neg p,eval]

theorem masked_wipe (a : ℕ) (x : Board) (i : ℕ) :
    masked a (atRow i) (wipe a x) = masked a (atRow i) x := by
  funext j
  by_cases e : j=a
  · simp only [masked,Rows.erase,if_pos e]
  · simp only [masked,Rows.erase,if_neg e,atRow_wipe a x i j (Or.inr e)]

theorem kRows_wipe (n : ℕ) (x : Board) :
    read (kRows n) (wipe 0 x) = read (kRows n) x := by
  have h : read (restRows n) (wipe 0 x) = read (restRows n) x := by
    simp only [read,restRows,List.map_map]
    apply congrArg (fun f => List.map f (List.range (n-1)))
    funext i j
    exact atRow_wipe 0 x (i+1) j (Or.inl (by omega))
  rw [kRows,join_exact,join_exact,topRow,h,masked_wipe]

theorem dRows_wipe (n : ℕ) (x : Board) :
    read (dRows n) (wipe (n-1) x) = read (dRows n) x := by
  simp only [read,dRows,List.map_map]
  apply congrArg (fun f => List.map f (List.range n))
  exact funext fun i => masked_wipe (n-1) x i

theorem kProgram (n : ℕ) (hn : 1≤n) (ds : List ℕ) (fuel : ds.length ≤ n) :
    ∃ P : Program Coord Unit, ∀ x, Pass (firstTest P) x ↔ kTest n ds x := by
  obtain ⟨P,a⟩ := circuit 1 _ (kRows_ok n) ds (by rw [kRows_length n hn]; exact fuel)
  refine ⟨P,fun x => ?_⟩
  rw [firstTest,pass_compose,a]
  change nativeTest (kRows n) 1 ds (wipe 0 x) ↔ nativeTest (kRows n) 1 ds x
  unfold nativeTest
  rw [kRows_wipe]

theorem dProgram (n : ℕ) (ds : List ℕ) (fuel : ds.length ≤ n) :
    ∃ P : Program Coord Unit, ∀ x, Pass (finalTest n P) x ↔ dTest n ds x := by
  obtain ⟨P,a⟩ := circuit 0 _ (dRows_ok n) ds (by rw [dRows_length]; exact fuel)
  refine ⟨P,fun x => ?_⟩
  rw [finalTest,pass_compose,a]
  change nativeTest (dRows n) 0 ds (wipe (n-1) x) ↔ nativeTest (dRows n) 0 ds x
  unfold nativeTest
  rw [dRows_wipe]

theorem tail_carrier {n : ℕ} (hn : 2≤n) {F G : Transform}
    (rotation : Rotation n F G) (ds : List ℕ) (fuel : ds.length ≤ n)
    (strict : ∀ y, Full n y → wt y 1 n < wt y 0 n →
      (kTest n ds y ↔ dTest n ds (compute F y)))
    (x : Board) (hx : Full n x) :
    kTest n ds x ↔ dTest n ds (compute F x) := by
  obtain ⟨A,a⟩ := kProgram n (by omega) ds fuel
  obtain ⟨B,b⟩ := dProgram n ds fuel
  have q := remove_strict hn rotation A B
    (fun y h lt => (a y).trans ((strict y h lt).trans (b _).symm)) hx
  exact (a x).symm.trans (q.trans (b _))
end Superatom.Circuit

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x y z : Board} {p n k : ℕ} {F G : Transform}

theorem dRows_exact (h : Table (p+1) x) :
    read (dRows (p+1)) x = rows p (cut p x) ++ pad 1 := by
  have a (i : ℕ) : masked p (atRow i) x = atRow i (cut p x) := by
    funext j
    change (if j=p then 0 else (x (i,j)).toNat)=
      (if j<p then x (i,j) else 0).toNat
    by_cases s : j<p
    · rw [if_neg (by omega : j≠p),if_pos s]
    rw [if_neg s]
    by_cases t : j=p
    · rw [if_pos t];rfl
    rw [if_neg t,h.bounded _ _ (Or.inr (by omega : p+1 ≤ j))]
  have b : atRow p (cut p x)=blank := by
    funext j
    rw [atRow,(cut_table h).bounded _ _ (Or.inl le_rfl)]
    rfl
  have r : read (dRows (p+1)) x = rows (p+1) (cut p x) := by
    rw [Circuit.read,dRows,List.map_map,rows]
    apply congrArg (fun f => List.map f (List.range (p+1)))
    exact funext a
  rw [r,rows_last,b]
  rfl
end Superatom.Tableaux

namespace Superatom.Bins
open Rows Circuit Tableaux Tropical
variable {n p i j : ℕ} {x : Tropical.Board}

theorem d_sheet (h : Table (p+1) x) :
    sheet (p+1) (columns (p+1) x p)=read (dRows (p+1)) x := by
  simp only [sheet,columns,dRows,Circuit.read,List.map_map,Nat.add_sub_cancel]
  apply List.map_congr_left
  intro i hi
  have q := List.mem_range.mp hi
  funext j
  change rowOf _ i j=Rows.erase p (atRow i x) j
  rw [at_letter]
  by_cases e : j<p
  · simp only [if_pos e,bin,if_pos q,Rows.erase,if_neg (by omega : j≠p),atRow]
  by_cases f : j=p
  · rw [if_neg e,Rows.erase,if_pos f]
  simp only [if_neg e,Rows.erase,if_neg f,atRow,h.bounded i j (Or.inr (by omega)),Int.toNat_zero]

theorem d_straight (h : Table (p+1) x) :
    _root_.Superatom.Rows.Straight (read (dRows (p+1)) x) := by
  have eq : read (dRows (p+1)) x=rows (p+1) (cut p x) := by
    rw [dRows_exact h,rows_last]
    have z : atRow p (cut p x)=blank := by
      funext j
      simp only [atRow,(cut_table h).bounded p j (Or.inl le_rfl),Int.toNat_zero,blank]
    rw [z]
    rfl
  rw [eq]
  simpa only [rows,Nat.zero_add] using all_straight (cut_table h) (p+1) 0

theorem d_record (h : Table (p+1) x) :
    record (p+1) (columns (p+1) x p)=read (dRows (p+1)) x := by
  rw [record,d_sheet h,rectify_fixed (d_straight h)]

theorem k_record (h : Table (p+1) x) :
    (record (p+1) (feed (p+1) x p)).map inc=read (kRows (p+1)) x := by
  have q := straight h
  rw [rows_head] at q
  rw [record,←inc_rectify,k_sheet h,rectify_last,rectify_fixed q.tail,kRows,join_exact]

theorem record_test (h : Table (p+1) x) (ds : List ℕ) :
    (kTest (p+1) ds x ↔ passes (p+1) ds (feed (p+1) x p)) ∧
    (dTest (p+1) ds x ↔ passes (p+1) ds (columns (p+1) x p)) := by
  constructor
  · rw [kTest,nativeTest,←k_record h,inc_total]
    exact inc_test _ 0 _ _
  · rw [passes,d_record h];exact Iff.rfl
end Superatom.Bins

namespace Superatom.Bins
open Tropical Signature Signature.Binary
open Circuit Tableaux Tableaux.Paper Rows

def RayLifting : Prop :=
  ∀ (n : ℕ), 2≤n → ∀ (F G : Transform), Rotation n F G →
    ∀ ds : List ℕ, ds.length≤n →
      (∀ y, Full n y → wt y 1 n < wt y 0 n →
        (kTest n ds y ↔ dTest n ds (compute F y))) →
      ∀ x, Full n x → (kTest n ds x ↔ dTest n ds (compute F x))

def StrictMoves : Prop :=
  ∀ (p : ℕ), 1≤p → ∀ (F G : Transform), Rotation (p+1) F G →
    ∀ x, Full (p+1) x → wt x 1 (p+1)<wt x 0 (p+1) →
    ∀ f, Stream (p+1) (bin (p+1) x 0) (feed (p+1) x p)
      (columns (p+1) (compute F x) p) f →
    ∀ ts : List ℕ, Bounded ts → ts.length=p →
      (passes (p+1) ts (feed (p+1) x p) ↔
       passes (p+1) ts (columns (p+1) (compute F x) p))

theorem weak_transfer (rays : RayLifting) (strict : StrictMoves)
    {p : ℕ} (hp : 1≤p) {F G : Transform} (turn : GateTurn p F G)
    {ts : List ℕ} (b : Bounded ts) (len : ts.length=p)
    {x : Tropical.Board} (hx : Full (p+1) x) :
    passes (p+1) ts (feed (p+1) x p) ↔
      passes (p+1) ts (columns (p+1) (compute F x) p) := by
  rw [←(record_test hx.toTable ts).1,←(record_test (turn.rot.forward x hx.toTable) ts).2]
  refine rays (p+1) (by omega) F G turn.rot ts (by omega) ?_ x hx
  intro y hy lt
  obtain ⟨f,s⟩ := turn.stream y hy
  rw [(record_test hy.toTable ts).1,(record_test (turn.rot.forward y hy.toTable) ts).2]
  exact strict p hp F G turn.rot y hy lt f s ts b len

theorem no_block_guard (rays : RayLifting) (strict : StrictMoves)
    (turns : ∀ p, ∃ F G, GateTurn p F G) {p k : ℕ} {μ : Content}
    {x y z : Tropical.Board}
    (shape : Shape k (p+1) μ) (t : Table (p+1) x) (e : content (p+1) x=μ)
    (v : Table p z) (h : Horizontal p (μ 0) z y) (r : rotate (p+1) p y x)
    {ts : List ℕ} (b : Bounded ts) (len : ts.length=p) :
    passes (p+1) ts (feed (p+1) x p) ↔ passes (p+1) ts (columns (p+1) z p) := by
  by_cases hp : 1≤p
  · obtain ⟨F,G,turn⟩ := turns p
    have hy := ((horizontal_iff v).mp h).1
    have a := weak_transfer rays strict hp turn b len (shape.full t e)
    rw [turn.word x y hy r,←intact_columns p y,h.base] at a
    exact a
  have zlen : ts.length=0 := by omega
  have empty : ts=[] := List.length_eq_zero_iff.mp zlen
  subst ts
  exact Iff.rfl

theorem actual_blocks (rays : RayLifting) (strict : StrictMoves)
    (turns : ∀ p, ∃ F G, GateTurn p F G) (k : ℕ) : CarrierAtBlocks k := by
  intro p μ x y z ms shape t e v _ h r _ _
  exact no_block_guard rays strict turns shape t e v h r
    (schedule_bound k (lower μ) 0 p) (schedule_len k (lower μ) 0 p)
end Superatom.Bins

namespace Superatom.Bins
open Tropical Circuit Tableaux.Paper

theorem actual_rays : RayLifting := by
  intro n hn F G rot ds bound strict x hx
  exact tail_carrier hn rot ds bound strict x hx

theorem moves_to_blocks (steps : StrictMoves)
    (turns : ∀ p, ∃ F G, GateTurn p F G) (k : ℕ) : CarrierAtBlocks k :=
  actual_blocks actual_rays steps turns k
end Superatom.Bins
