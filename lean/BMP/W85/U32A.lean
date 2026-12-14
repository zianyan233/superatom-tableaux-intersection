import BMP.W85.U31

namespace Superatom.Rows

def Includes (a b : Row) : Prop := ∀ j, b j ≤ a j

def Dominates (a b : Row) : Prop := ∀ j, count b j ≤ count a j

def bumped (a b : Row) : ℕ → ℕ
  | 0 => 0
  | j+1 => min (bumped a b j + b j) (count a j)

def below (a b : Row) : Row := fun j => bumped a b (j+1) - bumped a b j

def cover (a b : Row) : Row := fun j => a j + b j - below a b j
variable {a b c d : Row}

theorem bumped_le (a b : Row) (j : ℕ) : bumped a b j ≤ count a j := by
  cases j with
  | zero => exact le_rfl
  | succ i => rw [bumped,count]; omega

theorem below_le (a b : Row) (j : ℕ) : below a b j ≤ b j := by
  rw [below,bumped]; omega

theorem count_below (a b : Row) (j : ℕ) : count (below a b) j = bumped a b j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e := bumped_le a b j
    rw [count,ih,below,bumped]
    omega

theorem cover_keeps (a b : Row) : Includes (cover a b) a := by
  intro j
  have q := below_le a b j
  rw [cover];omega

theorem conserved (a b : Row) (j : ℕ) : cover a b j + below a b j = a j + b j := by
  have q := below_le a b j
  rw [cover];omega

theorem Above.bump (a b : Row) : Above a (below a b) := by
  intro j
  rw [count_below,bumped]
  omega

theorem Includes.dominates (h : Includes a b) : Dominates a b := by
  intro j
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have q := h j
    rw [count_step b j,count_step a j]
    omega

theorem Dominates.above (h : Dominates a b) (p : Above b c) : Above a c := by
  intro j
  exact le_trans (p j) (h j)

theorem pair_straight (a b : Row) : Above (cover a b) (below a b) :=
  (cover_keeps a b).dominates.above (Above.bump a b)

theorem bumped_dominates (h : Above a b) (g : Includes c b) :
    Dominates (below a c) b := by
  intro j
  rw [count_below]
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have old := h j
    rw [count] at old
    have new := g j
    rw [count,bumped]
    omega

theorem Above.fixed (h : Above a b) : cover a b=a ∧ below a b=b := by
  have d := bumped_dominates h (show Includes b b from fun _ => le_refl _)
  have u := Includes.dominates (show Includes b (below a b) from below_le a b)
  have eq (j : ℕ) : count (below a b) j=count b j := le_antisymm (u j) (d j)
  have low : below a b=b := by
    funext j
    have e := eq (j+1)
    rw [count_step (below a b) j,count_step b j,eq j] at e
    omega
  refine ⟨?_,low⟩
  funext j
  have s := conserved a b j
  rw [low] at s
  omega

def Carries (u : Row) : List Row → Prop
  | [] => True
  | v::_ => Above u v

def sweep (t : Row) : List Row → Row × List Row
  | [] => (t,[])
  | u::rest =>
    let p := sweep t rest
    (cover u p.1,below u p.1 :: p.2)

def glue (t : Row) (B : List Row) := (sweep t B).1 :: (sweep t B).2

theorem sweep_bound (t u : Row) (rest : List Row) :
    Includes (sweep t (u::rest)).1 u ∧ Carries u (sweep t (u::rest)).2 :=
  ⟨cover_keeps _ _,Above.bump _ _⟩

theorem sweep_straight (t : Row) (B : List Row) (ok : Straight B) :
    Straight (glue t B) := by
  induction B with
  | nil => exact True.intro
  | cons u B ih =>
    have tail : Straight B := by
      cases B with
      | nil => exact True.intro
      | cons v rest => exact ok.2
    have old := ih tail
    have h : Carries (below u (sweep t B).1) (sweep t B).2 := by
      cases B with
      | nil => exact True.intro
      | cons v rest =>
        have duo := sweep_bound t v rest
        have lift := bumped_dominates ok.1 duo.1
        exact lift.above duo.2
    have lower : Straight (below u (sweep t B).1 :: (sweep t B).2) := by
      unfold glue at old
      cases he : (sweep t B).2 with
      | nil => exact True.intro
      | cons v rest =>
        rw [he] at old h
        exact ⟨h,old.2⟩
    exact ⟨pair_straight _ _,lower⟩
end Superatom.Rows

namespace Superatom.Rows

def erase (i : ℕ) (x : Row) : Row := fun j => if j=i then 0 else x j

def Test (μ : Content) : ℕ → List Row → List ℕ → Prop
  | _, _, [] => True
  | _, [], _::_ => False
  | i, u::rest, d::more => u i = μ i ∧
    Test μ (i+1) (rest.take d ++ glue (erase i u) (rest.drop d)) more

def Checks (μ : Content) : ℕ → List Row → Prop
  | _, [] => True
  | i, u::rest => u i = μ i ∧ Checks μ (i+1) rest

theorem glue_length (a : Row) (B : List Row) : (glue a B).length = B.length+1 := by
  have q : (sweep a B).2.length = B.length := by
    induction B with
    | nil => rfl
    | cons u rest ih => simp only [sweep,List.length_cons,ih]
  simp only [glue,List.length_cons,q]

theorem glue_total (a : Row) (B : List Row) (j : ℕ) :
    total (glue a B) j = a j + total B j := by
  induction B with
  | nil => rfl
  | cons u rest ih =>
    change cover u (sweep a rest).1 j +
      (below u (sweep a rest).1 j + total (sweep a rest).2 j) = a j + (u j + total rest j)
    change (sweep a rest).1 j + total (sweep a rest).2 j = _ at ih
    have eq := conserved u (sweep a rest).1 j
    omega
end Superatom.Rows

namespace Superatom.Rows

def Remaining (μ : Content) (i : ℕ) (R : List Row) : Prop :=
  ∀ j, total R j = if j<i then 0 else μ j
variable {μ : Content} {i : ℕ} {u : Row} {A B : List Row}

theorem Remaining.peel (h : Remaining μ i ((u::A)++B)) (q : u i=μ i) :
    Remaining μ (i+1) (A++glue (erase i u) B) := by
  intro j
  have a := h j
  rw [List.cons_append,total,add_total] at a
  rw [add_total,glue_total,erase]
  by_cases e : j=i
  · subst j
    rw [if_neg (by omega)] at a
    rw [if_pos rfl,if_pos (by omega)]
    omega
  · rw [if_neg e]
    split at a <;> split <;> omega
end Superatom.Rows

namespace Superatom.Rows

theorem joinEq {α β γ : Type} (f : α → β → γ) {a b : α} {c d : β}
    (h : a=b) (t : c=d) : f a c = f b d := by rw [h,t]

def after (u : Row) (R : List Row) (d i : ℕ) : List Row :=
  R.take d ++ glue (erase i u) (R.drop d)

def schedule (k : ℕ) (μ : Content) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | i, p+1 => min p (k-μ i) :: schedule k μ (i+1) p
variable {μ : Content} {u : Row} {R : List Row} {k i p e : ℕ}

theorem blank_pair (u : Row) : cover blank u=u ∧ below blank u=blank := by
  have q (j : ℕ) : count blank j=0 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [count,ih,blank]
  have z (j : ℕ) : bumped blank u j=0 := by
    have := bumped_le blank u j
    rw [q] at this
    omega
  constructor <;> funext j <;> simp [cover,below,z,blank]

theorem sweep_pad (u : Row) (R : List Row) (e : ℕ) :
    sweep u (R++pad e) = ((sweep u R).1,(sweep u R).2 ++ pad e) := by
  induction R with
  | nil =>
    induction e with
    | zero => rfl
    | succ e ih =>
      change sweep u (blank::pad e) = (u,blank::pad e)
      change sweep u (pad e) = (u,pad e) at ih
      rw [sweep,ih]
      exact joinEq Prod.mk (blank_pair u).1 (congrArg (fun v => v::pad e) (blank_pair u).2)
  | cons v R ih =>
    simp only [List.cons_append,sweep,ih]

theorem glue_pad (u : Row) (R : List Row) (e : ℕ) :
    glue u (R++pad e) = glue u R ++ pad e := by
  simp only [glue,sweep_pad,List.cons_append]

theorem after_len (u : Row) (R : List Row) (d i : ℕ) :
    (after u R d i).length = R.length+1 := by
  rw [after,List.length_append,glue_length,List.length_drop,List.length_take]
  omega

theorem take_pad (e : ℕ) (S : List Row) (m : ℕ) (ok : m ≤ S.length) :
    (S++pad e).take m = S.take m ∧ (S++pad e).drop m = S.drop m ++ pad e := by
  induction m generalizing S with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih =>
    cases S with
    | nil => simp at ok
    | cons a S =>
      have q := ih S (by simpa using ok)
      exact ⟨congrArg (List.cons a) q.1,q.2⟩

theorem after_pad (u : Row) (R : List Row) (d i e : ℕ) (le : d ≤ R.length) :
    after u (R++pad e) d i = after u R d i ++ pad e := by
  obtain ⟨q,t⟩ := take_pad e R d le
  rw [after,after,q,t,glue_pad,List.append_assoc]

theorem Remaining.next (h : Remaining μ i (u::R)) (ck : u i = μ i) (d : ℕ) :
    Remaining μ (i+1) (after u R d i) := by
  refine Remaining.peel (u:=u) (A:=R.take d) (B:=R.drop d) ?_ ck
  simpa only [List.cons_append,List.take_append_drop] using h

theorem Remaining.extend (h : Remaining μ i R) (e : ℕ) :
    Remaining μ i (R++pad e) := by
  intro j
  have q : total (pad e) j=0 := by
    induction e with
    | zero => rfl
    | succ e ih => change 0 + total (pad e) j=0; omega
  rw [add_total,q,Nat.add_zero,h j]

theorem zeros_ok (bal : Remaining μ i R) (late : ∀ j, i ≤ j → μ j=0)
    (cap : 0<R.length) (k p : ℕ) : Test μ i R (schedule k μ i p) := by
  induction p generalizing i R with
  | zero => exact True.intro
  | succ p ih =>
    cases R with
    | nil => simp at cap
    | cons u R =>
      have e := bal i
      rw [total,if_neg (by omega),late i le_rfl] at e
      have ck : u i=μ i := by rw [late i le_rfl]; omega
      exact ⟨ck,ih (bal.next ck _) (fun j hj => late j (by omega)) (by rw [List.length_append,glue_length]; omega)⟩

theorem after_take (u : Row) (R : List Row) (d i p : ℕ)
    (rp : p ≤ R.length) (dp : p ≤ d) : (after u R d i).take p=R.take p := by
  induction p generalizing R d with
  | zero => rfl
  | succ p ih =>
    cases d with
    | zero => omega
    | succ d =>
      cases R with
      | nil => simp at rp
      | cons t R =>
        exact congrArg (List.cons t) (ih R d (by simpa using rp) (by omega))

theorem forced_suffix (bal : Remaining μ i R) (late : ∀ j, i+p ≤ j → μ j=0)
    (cap : p ≤ R.length) (nz : 0<R.length)
    (wide : ∀ j, i ≤ j → j<i+p → i+p ≤ j+(k-μ j)+1) (e : ℕ) :
    Test μ i R (schedule k μ i (p+e)) ↔ Checks μ i (R.take p) := by
  induction p generalizing i R with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨fun _ => True.intro,fun _ => zeros_ok bal (fun j h => late j (by omega)) nz k e⟩
  | succ p ih =>
    cases R with
    | nil => simp at nz
    | cons u R =>
      have big := wide i le_rfl (by omega)
      rw [Nat.succ_add,schedule,Test,List.take_succ_cons,Checks]
      let d := min (p+e) (k-μ i)
      have q (ck : u i=μ i) :
          Test μ (i+1) (after u R d i) (schedule k μ (i+1) (p+e)) ↔
            Checks μ (i+1) (R.take p) := by
        have a := ih (bal.next ck d) (fun j hj => late j (by omega))
          (by rw [after_len];simp at cap;omega) (by rw [after_len];omega)
          (fun j x y => by have := wide j (by omega) (by omega);omega)
        rw [after_take _ _ d _ p (by simpa using cap) (by unfold d;omega)] at a
        exact a
      exact ⟨fun h => ⟨h.1,(q h.1).mp h.2⟩,fun h => ⟨h.1,(q h.1).mpr h.2⟩⟩

theorem padding (bal : Remaining μ i R) (late : ∀ j, i+p ≤ j → μ j=0)
    (cap : p ≤ R.length) (nz : 0<R.length)
    (weak : ∀ j t, i ≤ j → j ≤ t → t<i+p → μ t ≤ μ j) (k e : ℕ) :
    Test μ i (R++pad e) (schedule k μ i (p+e)) ↔ Test μ i R (schedule k μ i p) := by
  induction p generalizing i R with
  | zero =>
    rw [Nat.zero_add]
    exact ⟨fun _ => True.intro,fun _ =>
      zeros_ok (bal.extend e) (fun j hj => late j (by omega)) (by rw [List.length_append];omega) k e⟩
  | succ p ih =>
    cases R with
    | nil => simp at nz
    | cons u R =>
      let d := k-μ i
      by_cases hd : d ≤ p
      · rw [Nat.succ_add,List.cons_append,schedule,schedule,Test,Test,
          min_eq_right (by unfold d at hd;omega : k-μ i ≤ p+e),min_eq_right hd]
        change u i=μ i ∧ Test μ _ (after u (R++pad e) d i) _ ↔
          u i=μ i ∧ Test μ _ (after u R d i) _
        rw [after_pad _ _ _ _ _ (by simp at cap;omega)]
        have q (ck : u i=μ i) := ih (bal.next ck d) (fun j hj => late j (by omega))
          (by rw [after_len];simp at cap;omega) (by rw [after_len];omega)
          (fun j t x y z => weak j t (by omega) y (by omega))
        exact ⟨fun h => ⟨h.1,(q h.1).mp h.2⟩,fun h => ⟨h.1,(q h.1).mpr h.2⟩⟩
      · have wide : ∀ j, i ≤ j → j<i+(p+1) → i+(p+1) ≤ j+(k-μ j)+1 :=
          fun j x y => by have := weak i j le_rfl x y; unfold d at hd; omega
        have a := forced_suffix (bal.extend e) late (by rw [List.length_append];omega)
          (by rw [List.length_append];omega) wide e
        have b := forced_suffix bal late cap nz wide 0
        have t := (take_pad e (u::R) (p+1) cap).1
        rw [t] at a
        exact a.trans b.symm
end Superatom.Rows
