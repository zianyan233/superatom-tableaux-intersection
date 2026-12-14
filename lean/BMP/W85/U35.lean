import BMP.W85.U34


namespace Superatom.Rows.Paper

def contained (μ : Content) : ℕ → List Row → Prop
  | _, [] => True
  | i, u::A => (∃ t, μ i ≤ count u t) ∧ contained μ (i+1) A

def accepts (μ : Content) (i : ℕ) (A : List Row) :=
  contained μ i A ∧
    ∃ b, ∀ j, total (slices μ i A) j = shifted μ i b A.length j

def remnants (μ : Content) : ℕ → List Row → List Row → List Row
  | _, [], B => B
  | i, u::A, B =>
      remnants μ (i+1) A (glue (fun j => u j - prefixLine (μ i) u j) B)

def literal (μ : Content) : ℕ → List Row → List ℕ → Prop
  | _, R, [] => ∀ j, total R j = 0
  | i, R, m::ms =>
      let A := R.take m
      let B := R.drop m
      m ≤ R.length ∧ accepts μ i A ∧ literal μ (i+m) (remnants μ i A B) ms
variable {i j b w m : ℕ} {μ : Content} {u : Row} {A B : List Row}

theorem count_up (u : Row) (h : i≤j) : count u i ≤ count u j := by
  induction j with
  | zero =>
    have e : i=0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
    have := ih (by omega)
    rw [count_step u j]
    omega

theorem left_count (w : ℕ) (u : Row) (j : ℕ) :
    count (prefixLine w u) j=min w (count u j) := by
  induction j with
  | zero => simp [count]
  | succ j ih =>
    rw [count,ih,prefixLine,count_step u j]
    omega

theorem left_part (w : ℕ) (u : Row) (j : ℕ) : prefixLine w u j ≤ u j := by
  rw [prefixLine,count_step u j]
  omega

theorem slices_part (μ : Content) (i : ℕ) (A : List Row) (j : ℕ) :
    total (slices μ i A) j ≤ total A j := by
  induction A generalizing i with
  | nil => exact le_rfl
  | cons u A ih =>
    rw [slices,total,total]
    exact Nat.add_le_add (left_part _ _ _) (ih (i+1))

theorem slices_straight (z : Straight A)
    (weak : ∀ j, i≤j → j+1<i+A.length → μ (j+1) ≤ μ j) :
    Straight (slices μ i A) := by
  induction A generalizing i with
  | nil => exact True.intro
  | cons u A ih =>
    cases A with
    | nil => exact True.intro
    | cons v R =>
      rw [List.length_cons,List.length_cons] at weak
      constructor
      · intro j
        rw [left_count,left_count]
        have q := weak i le_rfl (by omega)
        have h := z.1 j
        omega
      exact ih (i:=i+1) z.tail (fun j a b => weak j (by omega) (by
        rw [List.length_cons] at b
        omega))

theorem left_only (low : count u i=0) (full : u i=w) (j : ℕ) :
    prefixLine w u j = if j=i then w else 0 := by
  rw [prefixLine]
  rcases lt_trichotomy j i with h|h|h
  · have := count_up u (show j+1≤i by omega)
    rw [if_neg (by omega)]
    omega
  · subst j
    rw [count_step u i,if_pos rfl]
    omega
  have t := count_up u (show i+1≤j by omega)
  rw [count] at t
  rw [if_neg (by omega),count_step u j]
  omega

theorem shifted_low (μ : Content) (i m : ℕ) (h : j<b) : shifted μ i b m j=0 := by
  induction m generalizing i b with
  | zero => rfl
  | succ m ih =>
    simp only [shifted,if_neg (show j≠b by omega),ih (i+1) (show j<b+1 by omega),Nat.zero_add]

theorem shifted_here (μ : Content) (i b m : ℕ) : shifted μ i b (m+1) b=μ i := by
  simp only [shifted,shifted_low μ (i+1) m (show b<b+1 by omega),Nat.add_zero]; simp

theorem tail_zero (h : Straight (u::A)) (e : count u i=0) : total A i=0 := by
  induction A generalizing u with
  | nil => rfl
  | cons v A ih =>
    have a := h.1 i
    rw [count] at a
    have b := ih h.tail (by omega)
    rw [total,b]
    omega

theorem forward (h : Yamanouchi μ i A) : accepts μ i A := by
  have z : contained μ i A ∧ ∀ j, total (slices μ i A) j=shifted μ i i A.length j := by
    induction A generalizing i with
    | nil => exact ⟨True.intro,fun _ => rfl⟩
    | cons u A ih =>
      obtain ⟨d,f⟩ := ih h.2.2
      refine ⟨⟨⟨i+1,?_⟩,d⟩,?_⟩
      · rw [count,h.2.1]
        omega
      intro j
      rw [slices,total,left_only h.1 h.2.1,f,List.length_cons,shifted]
  exact ⟨z.1,i,z.2⟩

theorem fixed (h : Straight A) (low : ∀ u R, A=u::R → count u i=0)
    (bound : ∀ j, total A j≤μ j)
    (eq : ∀ j, total (slices μ i A) j=shifted μ i i A.length j) :
    Yamanouchi μ i A := by
  induction A generalizing i with
  | nil => exact True.intro
  | cons u A ih =>
    have l := low u A rfl
    have e := eq i
    rw [List.length_cons,shifted_here] at e
    have a := slices_part μ i (u::A) i
    have t := bound i
    have b := tail_zero h l
    change total (slices μ i (u::A)) i ≤ u i + total A i at a
    change u i+total A i≤μ i at t
    have full : u i=μ i := by omega
    refine ⟨l,full,ih (i:=i+1) h.tail ?_ ?_ ?_⟩
    · rintro v R rfl
      exact Nat.eq_zero_of_le_zero (le_trans (h.1 i) (show count u i ≤ 0 by omega))
    · intro j
      have z := bound j
      rw [total] at z
      omega
    intro j
    have z := eq j
    rw [slices,total,left_only l full,List.length_cons,shifted] at z
    exact Nat.add_left_cancel z

theorem offset (z : Straight ((u::A)++B)) (r : Remaining μ i ((u::A)++B))
    (pos : 0<μ i) (eq : ∀ j,
      total (slices μ i (u::A)) j=shifted μ i b (u::A).length j) : b=i := by
  have low : count u i=0 := Remaining.head (u:=u) (B:=A++B) r
  have t := tail_zero (A:=A++B) z low
  have e := r i
  rw [List.cons_append,total,if_neg (Nat.lt_irrefl _)] at e
  have full : u i=μ i := by omega
  rcases lt_trichotomy b i with h|h|h
  · have w := eq b
    rw [List.length_cons,shifted_here] at w
    have p := slices_part μ i (u::A) b
    have s := r b
    rw [add_total,if_pos h] at s
    omega
  · exact h
  have w := eq i
  rw [slices,total,left_only low full,if_pos rfl,shifted_low _ _ _ h] at w
  omega

theorem block_accepts (z : Straight (A++B)) (r : Remaining μ i (A++B))
    (pos : 0<A.length → 0<μ i) :
    accepts μ i A ↔ Yamanouchi μ i A := by
  refine ⟨?_,forward⟩
  cases A with
  | nil => exact fun _ => True.intro
  | cons u A =>
    rintro ⟨_,b,eq⟩
    have k := offset z r (pos (by simp)) eq
    subst b
    have straight (X Y : List Row) (h : Straight (X++Y)) : Straight X := by
      induction X with
      | nil => exact True.intro
      | cons v X ih =>
        cases X with
        | nil => exact True.intro
        | cons w W => exact ⟨h.1,ih h.tail⟩
    refine fixed (straight _ _ z) ?_ ?_ eq
    · intro v V q
      have a : Remaining μ i ((v::V)++B) := q ▸ r
      exact Remaining.head (u:=v) (B:=V++B) a
    intro j
    have a := r j
    rw [add_total] at a
    split at a <;> omega

theorem remnants_eq (h : Yamanouchi μ i A) (B : List Row) :
    remnants μ i A B = rebuild i A B := by
  induction A generalizing i B with
  | nil => rfl
  | cons u A ih =>
    have a : (fun j => u j-prefixLine (μ i) u j) = erase i u := by
      funext j
      rw [left_only h.1 h.2.1,erase]
      by_cases e : j=i
      · subst j
        simp [h.2.1]
      simp [e]
    rw [remnants,rebuild,a,ih h.2.2]

theorem literal_iff (μ : Content) (i : ℕ) (R : List Row) (ms : List ℕ)
    (size : ms.sum ≤ R.length)
    (pos : ∀ j, i≤j → j<i+ms.sum → 0<μ j)
    (z : Straight R) (r : Remaining μ i R) :
    literal μ i R ms ↔ Restricted μ i R ms := by
  induction ms generalizing i R with
  | nil => exact Iff.rfl
  | cons m ms ih =>
    rw [List.sum_cons] at size pos
    let A := R.take m
    let B := R.drop m
    have len : A.length=m := by
      unfold A
      rw [List.length_take,min_eq_left (by omega)]
    have e : A++B=R := List.take_append_drop _ _
    have st : Straight (A++B) := e.symm ▸ z
    have rem : Remaining μ i (A++B) := e.symm ▸ r
    have top := block_accepts st rem (fun h => pos i le_rfl (by omega))
    have tail (a : Yamanouchi μ i A) :
        literal μ (i+m) (remnants μ i A B) ms ↔
          Restricted μ (i+m) (rebuild i A B) ms := by
      have next := rem.after ((yama_equiv st rem).mpr a)
      rw [len] at next
      have haveSize := congrArg List.length e
      rw [List.length_append] at haveSize
      rw [remnants_eq a]
      exact ih (i+m) (rebuild i A B) (by rw [rebuild_length];omega)
        (fun j p q => pos j (by omega) (by omega))
        (rebuild_straight i A B (Straight.suffix A B st)) next
    constructor
    · intro h
      have a := top.mp h.2.1
      exact ⟨a,(tail a).mp h.2.2⟩
    intro h
    exact ⟨by omega,top.mpr h.1,(tail h.1).mpr h.2⟩

theorem split_literal (μ : Content) (R : List Row) (ms : List ℕ)
    (size : ms.sum ≤ R.length) (pos : ∀ j, j<ms.sum → 0<μ j)
    (late : ∀ j, ms.sum ≤ j → μ j = 0)
    (z : Straight R) (r : ∀ j, total R j=μ j) :
    Test μ 0 R (splitSchedule ms) ↔ literal μ 0 R ms := by
  have t : Remaining μ 0 R := by
    intro j
    rw [if_neg (Nat.not_lt_zero _),r]
  exact (split_filter μ R ms size late z r).trans
    (literal_iff μ 0 R ms size (fun j _ l => pos j (by omega)) z t).symm
end Superatom.Rows.Paper

namespace Superatom.Rows.Paper
open _root_.Superatom.Rows.Insert
variable {n t i l : ℕ} {μ : Content} {a : Row} {w : List ℕ} {A B R U : List Row}

theorem Represents.unique (p : Represents n w l A) (q : Represents n w l B) : A=B :=
  straight_unique (p.1.trans q.1.symm) p.2.1 q.2.1 p.2.2.1 q.2.2.1
    (p.2.2.2.swap.chain q.2.2.2)

theorem drop_straight (s : Straight R) (d : ℕ) : Straight (R.drop d) :=
  Straight.suffix (R.take d) (R.drop d) (by rw [List.take_append_drop];exact s)

theorem drop_bounded (s : bounded n R) (d : ℕ) : bounded n (R.drop d) :=
  fun a h => s a (List.mem_of_mem_drop h)

theorem take_bounded (s : bounded n R) (d : ℕ) : bounded n (R.take d) :=
  fun a h => s a (List.mem_of_mem_take h)

theorem take_straight (s : Straight R) (d : ℕ) : Straight (R.take d) := by
  have f (A B : List Row) (q : Straight (A++B)) : Straight A := by
    induction A with
    | nil => exact True.intro
    | cons a A ih =>
      cases A with
      | nil => exact True.intro
      | cons b B' => exact ⟨q.1,ih q.tail⟩
  exact f (R.take d) (R.drop d) (by rw [List.take_append_drop];exact s)

theorem count_last (h : ∀ j, n≤j → a j=0) (t : ℕ) : count a t ≤ count a n := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    by_cases e : t<n
    · exact count_up a e
    rw [count_step,h t (by omega),Nat.add_zero]
    exact ih

theorem widths_iff (b : bounded n A) :
    HasWidths n μ i (slices μ i A) ↔ contained μ i A := by
  induction A generalizing i with
  | nil => exact Iff.rfl
  | cons a A ih =>
    have tail : bounded n A := fun v h => b v (List.mem_cons.mpr (.inr h))
    rw [slices,HasWidths,contained,left_count,ih tail]
    refine and_congr ?_ Iff.rfl
    refine ⟨fun e => ⟨n,by omega⟩,?_⟩
    rintro ⟨t,q⟩
    exact min_eq_left (le_trans q (count_last (b a (by simp)) t))

theorem exactBlock_iff (st : Straight A) (b : bounded n A) (weak : ∀ j, μ (j+1)≤μ j) :
    exactBlock n μ i A ↔ accepts μ i A := by
  have z := slices_straight (i:=i) (μ:=μ) st (fun j _ _ => weak j)
  unfold exactBlock accepts
  rw [widths_iff b]
  exact ⟨fun g => g.2,fun g => ⟨z,g⟩⟩

theorem single_rect (e : ∀ j, n≤j → a j=0) (f : bounded n B) (z : Straight B) :
    Represents n (written a n++reading n B) (B.length+1) (glue a B) := by
  obtain ⟨p,q⟩ := glue_class e f z
  exact ⟨glue_length _ _,p,sweep_straight _ _ z,q⟩

theorem residues_rect (e : bounded n A) (f : bounded n B) (z : Straight B) (μ : Content)
    (i : ℕ) : Rectifies n μ i A B (remnants μ i A B) := by
  induction A generalizing i B with
  | nil => exact ⟨(Nat.zero_add B.length).symm,f,z,.same _⟩
  | cons a A ih =>
    let t : Row := fun j => a j-prefixLine (μ i) a j
    have sm (j : ℕ) (h : n≤j) : t j=0 := by
      unfold t
      rw [e a (by simp) j h,Nat.zero_sub]
    obtain ⟨len,cap,st,word⟩ := single_rect sm f z
    obtain ⟨w,u,v,r⟩ := ih (B:=glue t B)
      (fun b h => e b (List.mem_cons.mpr (.inr h))) cap st (i+1)
    refine ⟨?_,u,v,?_⟩
    · rw [remnants,List.length_cons]
      change (remnants μ (i+1) A (glue t B)).length = _
      rw [w,len]
      omega
    rw [residuals,reading,List.append_assoc]
    exact (Knuth.left _ word).chain r

theorem classFilter_iff (n : ℕ) (μ : Content) (i : ℕ) (R : List Row) (ms : List ℕ)
    (st : Straight R) (bnd : bounded n R) (weak : ∀ j, μ (j+1)≤μ j) :
    classFilter n μ i R ms ↔ literal μ i R ms := by
  induction ms generalizing i R with
  | nil => exact Iff.rfl
  | cons m ms ih =>
    have top := exactBlock_iff (i:=i) (take_straight st m) (take_bounded bnd m) weak
    have q := residues_rect (take_bounded bnd m)
      (drop_bounded bnd m) (drop_straight st m) μ i
    unfold Rectifies at q
    have step := ih (i+m) _ q.2.2.1 q.2.1
    constructor
    · rintro ⟨h,p,U,z,w⟩
      have e := Represents.unique z q
      subst U
      exact ⟨h,top.mp p,step.mp w⟩
    rintro ⟨h,p,w⟩
    exact ⟨h,top.mpr p,_,q,step.mpr w⟩
end Superatom.Rows.Paper

namespace Superatom.Tableaux.Paper
open Tropical Rows
variable {k n : ℕ} {μ : Content} {x : Board} {ms : List ℕ}

theorem genuine_rows (t : Table n x) : Rows.Insert.bounded n (rows n x) := by
  intro a h j hi
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  simp only [Circuit.atRow,t.bounded i j (.inr hi),Int.toNat_zero]

theorem block_normal (s : Shape k n μ) (t : Table n x) (eq : content n x=μ)
    (size : ms.sum=n) :
    Rows.Paper.classFilter n μ 0 (rows n x) ms ↔
      Test μ 0 (rows n x) (splitSchedule ms) := by
  have weak : ∀ j, μ (j+1)≤μ j := by
    intro j
    by_cases e : j+1<n
    · exact s.weak j e
    rw [s.late (j+1) (by omega)]
    exact Nat.zero_le _
  have f := Rows.Paper.classFilter_iff n μ 0 (rows n x) ms
    (straight t) (genuine_rows t) weak
  have g := Rows.Paper.split_literal μ (rows n x) ms
    (by rw [size,rows_size]) (by rw [size];exact s.pos) (by rw [size];exact s.late)
    (straight t) (fun j => congrFun eq j)
  exact f.trans g.symm
end Superatom.Tableaux.Paper

namespace Superatom.Tableaux.Paper
open Tropical Rows Signature.Binary

def PanelLaw (k : ℕ) : Prop :=
  ∀ {p : ℕ} {μ : Content} {x y z : Board} {ms : List ℕ},
    Shape k (p+1) μ → Table (p+1) x → content (p+1) x=μ →
    Table p z → content p z=lower μ → Horizontal p (μ 0) z y →
    rotate (p+1) p y x → Split k μ 0 (p+1) ms →
    (Kat k (p+1) x ↔
      Test μ 0 (rows (p+1) x) (splitSchedule ms) ∧ Kat k p z)

theorem panel_normal (k : ℕ) : Rectangular k ↔ PanelLaw k := by
  constructor
  · intro h p μ x y z ms s t c u g a r b
    rw [←block_normal s t c b.sum_eq]
    exact h s t c u g a r b
  intro h p μ x y z ms s t c u g a r b
  rw [block_normal s t c b.sum_eq]
  exact h s t c u g a r b
end Superatom.Tableaux.Paper
