import BMP.W85.U32B

namespace Superatom.Rows.Insert

def walk : List Row → List Row → List Row
  | [],T => T
  | a::A,T => batch a (walk A T)
variable {n x : ℕ} {a : Row} {w v : List ℕ} {A B C : List Row}

theorem actual (a : Row) (n : ℕ) (stop : ∀ j, n≤j → a j=0) :
    Asc (written a n) a := by
  let front (i : ℕ) : Row := fun j => if j<i then a j else 0
  have ascend (i : ℕ) : Asc (written a i) (front i) := by
    induction i with
    | zero =>
      have e : front 0=nilRow := by funext j; simp [front,nilRow]
      rw [e]
      exact .empty
    | succ i ih =>
      let more (m : ℕ) : Row := fun j => if j=i then m else front i j
      have step (m : ℕ) : Asc (written a i ++ List.replicate m i) (more m) := by
        induction m with
        | zero =>
          have eq : more 0=front i := by
            funext j
            by_cases e : j=i
            · subst j; simp [more,front]
            simp only [more,if_neg e]
          rw [eq,List.replicate_zero,List.append_nil]
          exact ih
        | succ m old =>
          have late : Late (more m) i := by
            intro j h
            simp only [more,front,if_neg (by omega : j≠i),if_neg (by omega : ¬j<i)]
          have e : more (m+1)=put (more m) i := by
            funext j
            by_cases g : j=i <;> simp [more,put,g]
          rw [List.replicate_succ',←List.append_assoc,e]
          exact .snoc old late
      have fine : front (i+1)=more (a i) := by
        funext j
        by_cases e : j=i
        · subst j; simp [front,more]
        simp only [more,front,if_neg e,show (j<i+1)↔(j<i) by omega]
      rw [written,fine]
      exact step _
  have e : front n=a := by
    funext j
    by_cases l : j<n
    · simp only [front,if_pos l]
    simp only [front,if_neg l,stop j (by omega)]
  have q := ascend n
  rw [e] at q
  exact q

theorem AddLetter.pad (p : AddLetter x A B) :
    AddLetter x (A++[nilRow]) (B++[nilRow]) := by
  induction p with
  | last h => exact .last h
  | bump f e _ ih => exact .bump f e ih

theorem Run.pad (p : Run w A B) : Run w (A++[nilRow]) (B++[nilRow]) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons h.pad ih

theorem Run.thenRun (p : Run w A B) (q : Run v B C) : Run (w++v) A C := by
  induction p with
  | nil => exact q
  | cons h _ ih => exact .cons h (ih q)

theorem read_run (small : bounded n B) (T : List Row) :
    Run (reading n B) (T++List.replicate B.length nilRow) (walk B T) := by
  induction B with
  | nil => simp only [reading,walk,List.length_nil,List.replicate_zero,List.append_nil];exact .nil _
  | cons u B ih =>
    have cap : bounded n B := fun a h => small a (List.mem_cons.mpr (.inr h))
    have first := (ih cap).pad
    have rest := line_run (actual u n (small u (by simp))) (walk B T)
    rw [reading,walk,List.length_cons,List.replicate_succ',←List.append_assoc]
    exact first.thenRun rest

theorem batch_fixed (h : Straight (a::B)) : batch a B=a::B := by
  induction B generalizing a with
  | nil => rfl
  | cons b B ih =>
    obtain ⟨t,l⟩ := h.1.fixed
    rw [batch,t,l,ih h.2]

theorem walk_single (a : Row) (z : Straight B) : walk B [a]=glue a B := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have tail : Straight B := by
      cases B with
      | nil => exact True.intro
      | cons => exact z.2
    have f := sweep_straight a (b::B) z
    have lower : Straight (below b (sweep a B).1 :: (sweep a B).2) := f.2
    rw [walk,ih tail]
    change batch b ((sweep a B).1 :: (sweep a B).2) =
      cover b (sweep a B).1 :: below b (sweep a B).1 :: (sweep a B).2
    rw [batch,batch_fixed lower]

theorem glue_iff (cap : ∀ j, n≤j → a j=0) (small : bounded n B) (z : Straight B) :
    Run (written a n ++ reading n B) (List.replicate (B.length+1) nilRow) C ↔ C=glue a B := by
  have start : Run (written a n) (List.replicate (B.length+1) nilRow)
      ([a]++List.replicate B.length nilRow) := by
    have aux (d : ℕ) : Run (written a n) (List.replicate (d+1) nilRow)
        ([a]++List.replicate d nilRow) := by
      induction d with
      | zero => exact line_run (actual a n cap) []
      | succ d ih =>
        have f := ih.pad
        rw [List.append_assoc,←List.replicate_succ',←List.replicate_succ'] at f
        exact f
    exact aux _
  have trace := start.thenRun (read_run small [a])
  rw [walk_single a z] at trace
  exact ⟨fun w => trace.functional w,fun e => e.symm ▸ trace⟩
end Superatom.Rows.Insert

namespace Superatom.Rows.Source
open _root_.Superatom.Rows.Insert
variable {n i j : ℕ} {a t : Row} {A B C : List Row}

theorem empty_iff : total A j=0 ↔ ∀ u∈A, u j=0 := by
  induction A with
  | nil => simp [total]
  | cons a A ih =>
    rw [total,Nat.add_eq_zero_iff,ih]
    exact ⟨fun ⟨e,f⟩ u h => by
      rcases List.mem_cons.mp h with rfl|v
      · exact e
      exact f u v,
      fun h => ⟨h a (by simp),fun u t => h u (List.mem_cons.mpr (.inr t))⟩⟩

theorem glue_bounded (cap : ∀ j, n≤j → t j=0) (small : bounded n A) :
    bounded n (glue t A) := by
  intro a h j hj
  have z : total A j=0 := empty_iff.mpr (fun u e => small u e j hj)
  exact empty_iff.mp (by rw [glue_total,cap j hj,z] : total (glue t A) j=0) a h

theorem pair_iff (cap : ∀ j, n≤j → t j=0) (small : bounded n A) :
    pairSweep n t A C ↔ C=glue t A := by
  induction A generalizing C with
  | nil => exact Iff.rfl
  | cons a A ih =>
    have rest : bounded n A := fun r e => small r (List.mem_cons.mpr (.inr e))
    let b := (sweep t A).1
    let S := (sweep t A).2
    have sm : ∀ j, n≤j → b j=0 := glue_bounded cap rest b (List.mem_cons.mpr (.inl rfl))
    have upper : bounded n [a] := by
      intro u h
      have e : u=a := List.mem_singleton.mp h
      subst u
      exact small a (List.mem_cons.mpr (.inl rfl))
    have step (p q : Row) : _root_.Superatom.Rows.Insert.Run (written b n++written a n) [nilRow,nilRow] [p,q] ↔
        [p,q]=[cover a b,below a b] := glue_iff sm upper True.intro
    constructor
    · rintro ⟨v,V,p,q,f,g,h⟩
      have e : v::V=b::S := (ih rest).mp f
      obtain ⟨ev,eV⟩ := List.cons.inj e
      subst v
      subst V
      obtain ⟨ep,eq⟩ := List.cons.inj ((step p q).mp g)
      exact h.trans (joinEq List.cons ep (congrArg (fun y => y::S) (List.cons.inj eq).1))
    rintro rfl
    exact ⟨b,S,cover a b,below a b,(ih rest).mpr rfl,(step _ _).mpr rfl,rfl⟩

theorem trimmed_count (h : count a i=0) (j : ℕ) : count (trim i a) j=count a (i+j) := by
  induction j with
  | zero => exact h.symm
  | succ j ih =>
    rw [count_step,ih,Nat.add_succ,count_step a (i+j)]
    rfl

theorem trimmed_bump (h : count a i=0) (b : Row) (j : ℕ) :
    bumped (trim i a) (trim i b) j=bumped a b (i+j) := by
  induction j with
  | zero => exact (Nat.eq_zero_of_le_zero (le_trans (bumped_le a b i) (show count a i ≤ 0 by omega))).symm
  | succ j ih =>
    rw [bumped,ih,trimmed_count h,Nat.add_succ,bumped]
    rfl

theorem trimmed_pair (h : count a i=0) (b : Row) :
    cover (trim i a) (trim i b)=trim i (cover a b) ∧
    below (trim i a) (trim i b)=trim i (below a b) := by
  have l : below (trim i a) (trim i b)=trim i (below a b) := by
    funext j
    rw [below,trimmed_bump h,trimmed_bump h,Nat.add_succ]
    rfl
  refine ⟨?_,l⟩
  funext j
  rw [cover,l]
  rfl

theorem trimmed_sweep (small : ∀ u∈A, count u i=0) (t : Row) :
    sweep (trim i t) (A.map (trim i)) =
      (trim i (sweep t A).1,(sweep t A).2.map (trim i)) := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    have rest := ih (fun u h => small u (List.mem_cons.mpr (.inr h)))
    obtain ⟨p,q⟩ := trimmed_pair (small a (by simp)) (sweep t A).1
    simp only [List.map_cons,sweep,rest,p,q]

theorem trimmed_glue (small : ∀ u∈A, count u i=0) (t : Row) :
    glue (trim i t) (A.map (trim i))=(glue t A).map (trim i) := by
  simp only [glue,trimmed_sweep small,List.map_cons]
end Superatom.Rows.Source

namespace Superatom.Rows.Source
open _root_.Superatom.Rows.Insert
variable {n i j d : ℕ} {a : Row} {A B U R : List Row} {μ : Content}

theorem next_letter (i : ℕ) (a : Row) : trim 1 (trim i a)=trim (i+1) a := by
  funext j
  simp only [trim,Nat.add_assoc]

theorem next_list (i : ℕ) (A : List Row) :
    (A.map (trim i)).map (trim 1)=A.map (trim (i+1)) := by
  induction A with
  | nil => rfl
  | cons a A ih => rw [List.map_cons,List.map_cons,List.map_cons,next_letter,ih]

theorem erase_trim (i : ℕ) (a : Row) : trim (i+1) (erase i a)=trim (i+1) a := by
  funext j
  simp only [trim,erase,if_neg (by omega : i+1+j≠i)]

theorem vanish (h : ∀ j, j<i → a j=0) : count a i=0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [count_step,ih (fun j t => h j (by omega)),h i (by omega)]

theorem first_iff (h : Remaining μ i (a::A)) :
    total (A.map (trim i)) 0=0 ↔ a i=μ i := by
  have e : total (A.map (trim i)) 0=total A i := by
    clear h
    induction A with
    | nil => rfl
    | cons b A ih =>
      rw [List.map_cons,total,total,ih]
      rfl
  have t := h i
  rw [total,if_neg (Nat.lt_irrefl i)] at t
  rw [e]
  omega

theorem no_small (h : Remaining μ i (a::A)) (u : a i=μ i) (d : ℕ) :
    ∀ b∈A.drop d, count b (i+1)=0 := by
  intro b p
  apply vanish
  intro j t
  have z : total A j=0 := by
    have e := h j
    rw [total] at e
    by_cases q : j=i
    · subst j
      rw [if_neg (Nat.lt_irrefl _)] at e
      omega
    rw [if_pos (by omega)] at e
    omega
  exact empty_iff.mp z b (List.mem_of_mem_drop p)

theorem step_iff (h : Remaining μ i (a::A)) (u : a i=μ i)
    (late : ∀ j, n≤j → μ j=0) (d : ℕ) :
    pairSweep n (trim 1 (trim i a)) (((A.map (trim i)).map (trim 1)).drop d) U ↔
      U=(glue (erase i a) (A.drop d)).map (trim (i+1)) := by
  have out (j : ℕ) (hj : n≤j) : total (a::A) (i+1+j)=0 := by
    rw [h _,if_neg (by omega),late _ (by omega)]
  have first (j : ℕ) (hj : n≤j) : trim (i+1) a j=0 :=
    empty_iff.mp (out j hj) a (List.mem_cons.mpr (.inl rfl))
  have rest : bounded n ((A.drop d).map (trim (i+1))) := by
    intro b e j hj
    obtain ⟨v,f,rfl⟩ := List.mem_map.mp e
    exact empty_iff.mp (out j hj) v (List.mem_cons.mpr (.inr (List.mem_of_mem_drop f)))
  rw [next_letter,next_list,←List.map_drop,pair_iff first rest,
    ←trimmed_glue (no_small h u d) (erase i a),erase_trim]

theorem active_iff (late : ∀ j, n≤j → μ j=0) (h : Remaining μ i R) (ds : List ℕ) :
    active n (R.map (trim i)) ds ↔ Test μ i R ds := by
  induction ds generalizing i R with
  | nil => exact Iff.rfl
  | cons d ds ih =>
    cases R with
    | nil => exact Iff.rfl
    | cons a A =>
      cases ds with
      | nil =>
        rw [List.map_cons,active,Test,Test,and_true]
        exact first_iff h
      | cons r ds =>
        rw [List.map_cons,active,Test]
        constructor
        · rintro ⟨f,U,p,t⟩
          have u := (first_iff h).mp f
          have eq := (step_iff h u late d).mp p
          rw [eq,next_list,←List.map_take,←List.map_append] at t
          exact ⟨u,(ih (h.next u d)).mp t⟩
        rintro ⟨u,t⟩
        refine ⟨(first_iff h).mpr u,_,(step_iff h u late d).mpr rfl,?_⟩
        rw [next_list,←List.map_take,←List.map_append]
        exact (ih (h.next u d)).mpr t

theorem initial (late : ∀ j, n≤j → μ j=0) (h : ∀ j, total R j=μ j)
    (e : ℕ) (ds : List ℕ) :
    active n (R++pad e) ds ↔ Test μ 0 (R++pad e) ds := by
  have s : Remaining μ 0 R := by
    intro j
    rw [if_neg (Nat.not_lt_zero _),h j]
  have f : trim 0=id := by
    funext r j
    simp only [trim,Nat.zero_add,id_eq]
  simpa only [f,List.map_id] using active_iff late (s.extend e) ds
end Superatom.Rows.Source

namespace Superatom.Tableaux.Paper
open Tropical Rows
variable {m k n i p : ℕ} {μ : Content} {x : Board}

theorem weak_boundary (s : Shape k n μ) (e i : ℕ) (q : i<n+e) :
    i+1 ≤ hessenberg (n+e) k μ (i+1) ∧ hessenberg (n+e) k μ (i+1) ≤ n+e ∧
    hessenberg (n+e) k μ (i+1) ≤ hessenberg (n+e) k μ (i+2) := by
  have cap : μ i≤k := by
    by_cases u : i<n
    · exact s.cap i u
    rw [s.late i (by omega)]
    exact Nat.zero_le _
  have chain : μ (i+1)≤μ i := by
    by_cases u : i+1<n
    · exact s.weak i u
    rw [s.late (i+1) (by omega)]
    exact Nat.zero_le _
  unfold hessenberg
  rw [show i+1-1=i by omega,show i+2-1=i+1 by omega]
  omega

theorem strict_to_cap (s : Shape k n μ) (e i : ℕ) (q : i+1<n+e)
    (u : hessenberg (n+e) k μ (i+1)<n+e) :
    hessenberg (n+e) k μ (i+1)<hessenberg (n+e) k μ (i+2) := by
  have low := (weak_boundary s e i (by omega)).1
  have chain : μ (i+1)≤μ i := by
    by_cases v : i+1<n
    · exact s.weak i v
    rw [s.late (i+1) (by omega)]
    exact Nat.zero_le _
  unfold hessenberg at low u ⊢
  rw [show i+1-1=i by omega] at low u ⊢
  rw [show i+2-1=i+1 by omega]
  omega

theorem skip_eq (k : ℕ) (μ : Content) (r : i+p=m) :
    skipped m k μ i p=schedule k μ i p := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih =>
    rw [skipped,schedule,ih (i:=i+1) (by omega)]
    apply congrArg (fun d => d::schedule k μ (i+1) p)
    simp only [hessenberg,Nat.add_sub_cancel]
    omega

theorem source_iff (s : Shape k n μ) (e : ℕ) :
    sourceKat k n e μ x ↔ N k n e μ x := by
  unfold sourceKat N
  rw [skip_eq k μ (Nat.zero_add (n+e))]
  constructor
  · rintro ⟨t,c,z⟩
    exact ⟨t,c,(Rows.Source.initial (R:=rows n x) s.late (fun j => congrFun c j) e _).mp z⟩
  rintro ⟨t,c,z⟩
  exact ⟨t,c,(Rows.Source.initial (R:=rows n x) s.late (fun j => congrFun c j) e _).mpr z⟩

theorem source_normal (s : Shape k n μ) (e : ℕ) :
    sourceKat k n e μ x ↔ Table n x ∧ content n x=μ ∧ Kat k n x := by
  rw [source_iff s e]
  constructor
  · rintro ⟨t,c,r⟩
    exact ⟨t,c,(remove_padding s c e).mp r⟩
  rintro ⟨t,c,r⟩
  exact ⟨t,c,(remove_padding s c e).mpr r⟩

theorem all_padding (s : Shape k n μ) (e f : ℕ) :
    sourceKat k n e μ = sourceKat k n f μ := by
  funext y
  exact propext ((source_normal s e).trans (source_normal s f).symm)
end Superatom.Tableaux.Paper
