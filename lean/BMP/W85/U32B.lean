import BMP.W85.U32A

namespace Superatom.Rows
variable {μ : Content} {k i p : ℕ} {ms : List ℕ}

theorem Split.sum_eq (s : Split k μ i p ms) : ms.sum=p := by
  induction s with
  | empty => rfl
  | @step i p _ pos _ ih =>
    have q := width_size k μ i p pos
    rw [List.sum_cons,ih]
    omega
end Superatom.Rows

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x : Board} {p n : ℕ} {F G : Transform}

theorem rows_size (n : ℕ) (x : Board) : (rows n x).length=n := by
  rw [rows,List.length_map,List.length_range]
end Superatom.Tableaux

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x : Board} {p k n i : ℕ} {F G : Transform}
  {μ ν : Content} {T : List Row}

def Kat (k n : ℕ) (x : Board) :=
  Test (content n x) 0 (rows n x) (schedule k (content n x) 0 n)
end Superatom.Tableaux

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x : Board} {p k n : ℕ} {μ : Content} {F G : ℕ → Transform}

theorem Shape.mono (h : Shape k n μ) {j t : ℕ} (jt : j≤t) (tn : t<n) :
    μ t ≤ μ j := by
  induction t with
  | zero =>
    have : j=0 := by omega
    subst j
    exact le_rfl
  | succ t ih =>
    by_cases e : j=t+1
    · subst j;exact le_rfl
    exact le_trans (h.weak t tn) (ih (by omega) (by omega))
end Superatom.Tableaux

namespace Superatom.Tableaux
open Tropical Rows Signature
variable {x : Board} {k n : ℕ} {μ : Content}

def N (k n e : ℕ) (μ : Content) (x : Board) :=
  Table n x ∧ content n x=μ ∧
    Test μ 0 (rows n x ++ pad e) (schedule k μ 0 (n+e))

theorem remove_padding (shape : Shape k n μ) (eq : content n x=μ) (e : ℕ) :
    Test μ 0 (rows n x ++ pad e) (schedule k μ 0 (n+e)) ↔ Kat k n x := by
  have bal : Remaining μ 0 (rows n x) := by
    intro j
    rw [if_neg (Nat.not_lt_zero _)]
    exact congrFun eq j
  have end0 : ∀ j, 0+n≤j → μ j=0 := fun j l => shape.late j (by omega)
  unfold Kat
  rw [eq]
  by_cases z : n=0
  · subst n
    rw [Nat.zero_add]
    cases e with
    | zero => exact Iff.rfl
    | succ e =>
      refine ⟨fun _ => True.intro, fun _ => ?_⟩
      apply zeros_ok (bal.extend _) (fun j _ => shape.late j (Nat.zero_le j))
      simp [pad,rows_size]
  exact padding bal end0 (by rw [rows_size]) (by rw [rows_size];omega)
    (fun _ _ _ a t => shape.mono a (by omega)) k e
end Superatom.Tableaux

namespace Superatom.Rows.Insert
open scoped Classical
variable {a b c : Row} {x y z j : ℕ}

theorem count_put (a : Row) (x j : ℕ) :
    count (put a x) j=count a j + if x<j then 1 else 0 := by
  induction j with
  | zero => simp [count]
  | succ j ih =>
    rw [count,count,ih,put]
    rcases lt_trichotomy x j with h|h|h
    · rw [if_pos h,if_neg (by omega : j≠x),if_pos (by omega : x<j+1)]
      omega
    · subst j
      rw [if_neg (Nat.lt_irrefl x),if_pos rfl,if_pos (by omega : x<x+1)]
      omega
    rw [if_neg (by omega : ¬x<j),if_neg (by omega : j≠x),if_neg (by omega : ¬x<j+1)]
    omega

theorem before_next (c : Row) (x j : ℕ) :
    Before c x (j+1) ↔ Before c x j ∨ x<j ∧ 0<c j := by
  constructor
  · rintro ⟨i,l,h,u⟩
    by_cases g : i=j
    · subst i
      exact .inr ⟨l,u⟩
    exact .inl ⟨i,l,by omega,u⟩
  rintro (⟨i,l,h,u⟩|⟨l,u⟩)
  · exact ⟨i,l,by omega,u⟩
  exact ⟨j,l,by omega,u⟩

theorem First.unique (u : First c x y) (v : First c x z) : y=z := by
  rcases lt_trichotomy y z with e|e|e
  · exact False.elim (v.2.2 ⟨y,u.1,e,u.2.1⟩)
  · exact e
  exact False.elim (u.2.2 ⟨z,v.1,e,v.2.1⟩)

theorem least (q : ∃ i, x<i ∧ 0<c i) : ∃ y, First c x y := by
  obtain ⟨j,l,r⟩ := q
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases e : Before c x j
    · obtain ⟨i,a,b,u⟩ := e
      exact ih i b a u
    exact ⟨j,l,r,e⟩

theorem one_more (l : Late a x) (b : Row) (j : ℕ) :
    bumped (put a x) b j = bumped a b j +
      if Before (cover a b) x j then 1 else 0 := by
  induction j with
  | zero => simp [bumped,Before]
  | succ j ih =>
    rw [bumped,bumped,count_put,ih]
    have f := before_next (cover a b) x j
    by_cases u : Before (cover a b) x j
    · have lt : x<j := by obtain ⟨i,h,g,_⟩ := u;omega
      rw [if_pos u,if_pos lt,if_pos (f.mpr (.inl u))]
      omega
    rw [if_neg u]
    by_cases lt : x<j
    · rw [if_pos lt]
      have v := bumped_le a b j
      by_cases good : 0<cover a b j
      · rw [if_pos (f.mpr (.inr ⟨lt,good⟩))]
        rw [cover,l j lt,below,bumped] at good
        omega
      have no : ¬Before (cover a b) x (j+1) :=
        fun e => good ((f.mp e).resolve_left u).2
      rw [if_neg no]
      rw [cover,l j lt,below,bumped] at good
      omega
    have no : ¬Before (cover a b) x (j+1) :=
      fun e => lt ((f.mp e).resolve_left u).1
    rw [if_neg lt,if_neg no]
    omega

theorem delta (l : Late a x) (b : Row) (j : ℕ) :
    below (put a x) b j = below a b j +
      if First (cover a b) x j then 1 else 0 := by
  rw [below,below,one_more l,one_more l]
  have v : bumped a b j ≤ bumped a b (j+1) := by
    have r := bumped_le a b j
    rw [bumped]
    omega
  have f := before_next (cover a b) x j
  by_cases h : Before (cover a b) x j
  · have no : ¬First (cover a b) x j := fun u => u.2.2 h
    rw [if_pos h,if_pos (f.mpr (.inl h)),if_neg no]
    omega
  rw [if_neg h]
  by_cases e : First (cover a b) x j
  · rw [if_pos e,if_pos (f.mpr (.inr ⟨e.1,e.2.1⟩))]
    omega
  have no : ¬Before (cover a b) x (j+1) := by
    intro u
    obtain ⟨r,s⟩ := (f.mp u).resolve_left h
    exact e ⟨r,s,h⟩
  rw [if_neg no,if_neg e]
  omega

theorem in_order (l : Late a x) (f : First (cover a b) x y) :
    Late (below a b) y := by
  have xy := f.1
  have sat (i : ℕ) (h : y<i) : bumped a b i = count a i := by
    induction i with
    | zero => omega
    | succ i ih =>
      rw [count,l i (by omega),bumped]
      by_cases q : y=i
      · subst i
        have u := f.2.1
        have v := bumped_le a b y
        rw [cover,l y xy,below,bumped] at u
        omega
      rw [ih (by omega)]
      omega
  intro j h
  rw [below,bumped,sat j h]
  omega
end Superatom.Rows.Insert

namespace Superatom.Rows.Insert
open scoped Classical

theorem put_read (a : Row) (x j : ℕ) : put a x j = a j + if j=x then 1 else 0 := rfl

theorem nil_read (j : ℕ) : nilRow j=0 := rfl

inductive Asc : List ℕ → Row → Prop
  | empty : Asc [] nilRow
  | snoc {w a x} : Asc w a → Late a x → Asc (w++[x]) (put a x)

def batch (a : Row) : List Row → List Row
  | [] => [a]
  | b::B => cover a b :: batch (below a b) B
variable {x y : ℕ} {a b c : Row} {w : List ℕ} {A B C : List Row}

theorem First.incompatible (f : First c x y) (h : Late c x) : False := by
  have u := f.2.1
  rw [h _ f.1] at u
  omega

theorem put_cancel (q : put a x=put b x) : a=b := by
  funext j
  exact Nat.add_right_cancel (congrFun q j)

theorem AddLetter.functional (p : AddLetter x A B) :
    ∀ {D}, AddLetter x A D → D=B := by
  induction p with
  | last h =>
    intro D r
    cases r with
    | last => rfl
    | bump f _ _ => exact False.elim (f.incompatible h)
  | bump f e _ ih =>
    intro T r
    cases r with
    | last h => exact False.elim (f.incompatible h)
    | bump g q w =>
      obtain rfl := g.unique f
      have a := put_cancel (q.trans e.symm)
      rw [a,ih w]

theorem Run.functional (p : Run w A B) : ∀ {D}, Run w A D → D=B := by
  induction p with
  | nil =>
    intro D q
    cases q
    rfl
  | cons a _ ih =>
    intro D q
    cases q with
    | cons b u =>
      rw [a.functional b] at u
      exact ih u

theorem Run.snoc (p : Run w A B) (q : AddLetter x B C) : Run (w++[x]) A C := by
  induction p with
  | nil => exact .cons q (.nil _)
  | cons a _ ih => exact .cons a (ih q)

theorem keep (l : Late a x) (h : Late (cover a b) x) :
    below (put a x) b=below a b ∧ cover (put a x) b=put (cover a b) x := by
  have t : below (put a x) b=below a b := by
    funext j
    have no : ¬First (cover a b) x j := fun f => f.incompatible h
    rw [delta l,if_neg no,Nat.add_zero]
  refine ⟨t,?_⟩
  funext j
  have q := conserved a b j
  have v := conserved (put a x) b j
  rw [t,put_read a x j] at v
  rw [put_read (cover a b) x j]
  omega

theorem replace (l : Late a x) (f : First (cover a b) x y) :
    below (put a x) b=put (below a b) y ∧ put (cover (put a x) b) y=put (cover a b) x := by
  have t : below (put a x) b=put (below a b) y := by
    funext j
    rw [delta l,put_read (below a b) y j]
    by_cases h : j=y
    · subst j
      rw [if_pos f,if_pos rfl]
    rw [if_neg h,if_neg (fun g => h (First.unique g f))]
  refine ⟨t,?_⟩
  funext j
  have q := conserved a b j
  have v := conserved (put a x) b j
  rw [t,put_read (below a b) y j,put_read a x j] at v
  rw [put_read (cover (put a x) b) y j,put_read (cover a b) x j]
  omega

theorem batch_step (l : Late a x) (B : List Row) :
    AddLetter x (batch a B) (batch (put a x) B) := by
  induction B generalizing a x with
  | nil => exact .last l
  | cons b B ih =>
    rw [batch,batch]
    by_cases h : Late (cover a b) x
    · obtain ⟨q,v⟩ := keep l h
      rw [q,v]
      exact .last h
    have avail : ∃ y, x<y ∧ 0<cover a b y := by
      by_contra r
      apply h
      intro j e
      by_contra g
      exact r ⟨j,e,by omega⟩
    obtain ⟨y,f⟩ := least avail
    obtain ⟨q,v⟩ := replace l f
    rw [q]
    exact .bump f v (ih (in_order l f))

theorem blank_batch (B : List Row) : batch nilRow B=B++[nilRow] := by
  induction B with
  | nil => rfl
  | cons b B ih =>
    have zero (j : ℕ) : count nilRow j=0 := by
      induction j with
      | zero => rfl
      | succ j q => rw [count,q,nilRow]
    have none : below nilRow b=nilRow := by
      funext j
      have a := bumped_le nilRow b (j+1)
      rw [zero] at a
      rw [below,nil_read j]
      omega
    have top : cover nilRow b=b := by
      funext j
      have a := conserved nilRow b j
      rw [none,nil_read j] at a
      omega
    rw [batch,top,none,ih,List.cons_append]

theorem line_run (h : Asc w a) (B : List Row) : Run w (B++[nilRow]) (batch a B) := by
  induction h with
  | empty =>
    rw [blank_batch]
    exact .nil _
  | snoc _ l ih => exact ih.snoc (batch_step l B)
end Superatom.Rows.Insert
