import BMP.W85.U30


namespace Superatom.Tableaux.Paper
open Tropical Rows

def hessenberg (m k : ℕ) (μ : Content) (j : ℕ) := min m (j+k-μ (j-1))

def skipped (m k : ℕ) (μ : Content) : ℕ → ℕ → List ℕ
  | _,0 => []
  | i,p+1 => (hessenberg m k μ (i+1)-(i+1)) :: skipped m k μ (i+1) p

def sourceKat (k n e : ℕ) (μ : Content) (x : Board) :=
  Table n x ∧ content n x=μ ∧
    Rows.Source.active n (rows n x ++ pad e) (skipped (n+e) k μ 0 (n+e))
end Superatom.Tableaux.Paper

namespace Superatom.Signature.Binary
open Tropical

theorem recoverBefore {n p : ℕ} {x y z : Board}
    (hy : ∀ a b, 0 ≤ y (a,b)) (hz : ∀ a b, 0 ≤ z (a,b))
    (a : rotate n p y x) (b : rotate n p z x) : y=z := by
  induction p generalizing y z with
  | zero =>
    change y=x at a
    change z=x at b
    exact a.trans b.symm
  | succ p ih =>
    obtain ⟨u,c,d⟩ := a
    obtain ⟨v,f,g⟩ := b
    have same : u=v := ih c.nonneg f.nonneg d g
    have eq : spin n p y = spin n p z :=
      ((reflect_iff hy).mp c).trans (same.trans ((reflect_iff hz).mp f).symm)
    exact (spin_twice hy n p).symm.trans
      ((congrArg (spin n p) eq).trans (spin_twice hz n p))

theorem liftBefore {n p : ℕ} {x : Board} (h : Table n x) (room : p<n) :
    ∃ y, Table n y ∧ rotate n p y x ∧ wt y p n=wt x 0 n ∧
      (∀ j, j<p → wt y j n=wt x (j+1) n) ∧
      ∀ j, p<j → wt y j n=wt x j n := by
  induction p with
  | zero => exact ⟨x,h,rfl,rfl,fun j hj => False.elim ((Nat.not_lt_zero j) hj),fun _ _ => rfl⟩
  | succ p ih =>
    obtain ⟨y,t,r,a,b,c⟩ := ih (by omega)
    have v := spin_correct t.nonneg n p
    have z := spin_table t room
    have step : Reflect n p (spin n p y) y :=
      (reflect_iff z.nonneg).mpr (spin_twice t.nonneg n p)
    refine ⟨_,z,⟨y,step,r⟩,(v.weight t.nonneg).2.trans a,?_,?_⟩
    · intro j hj
      by_cases e : j=p
      · subst j
        exact (v.weight t.nonneg).1.trans (c (p+1) (by omega))
      exact (v.other (by omega : j≠p ∧ j≠p+1) n).trans (b j (by omega))
    intro j hj
    exact (v.other (by omega : j≠p ∧ j≠p+1) n).trans (c j (by omega))
end Superatom.Signature.Binary

namespace Superatom.Tableaux.Paper
open Tropical Rows Signature.Binary
variable {p i k e : ℕ} {μ : Content} {x y z : Board}

theorem fixedSplit {A B : List ℕ} (a : Split k μ i p A) (b : Split k μ i p B) :
    A=B := by
  induction a generalizing B with
  | empty =>
    cases b with
    | empty => rfl
    | step pos => omega
  | step pos _ ih =>
    cases b with
    | empty => omega
    | step _ h => exact congrArg (List.cons _) (ih h)

theorem cap_all (s : Shape k (p+1) μ) (j : ℕ) : μ j≤k := by
  by_cases a : j<p+1
  · exact s.cap j a
  rw [s.late j (by omega)]
  exact Nat.zero_le _

theorem data_before (s : Shape k (p+1) μ) (t : Table (p+1) x) (u : content (p+1) x=μ) :
    ∃ z y, Table p z ∧ content p z=lower μ ∧ Horizontal p (μ 0) z y ∧
      rotate (p+1) p y x := by
  obtain ⟨v,h,r,a,b,_⟩ := liftBefore t (show p<p+1 by omega)
  have ht : Table p (cut p v) := cut_table h
  refine ⟨cut p v,v,ht,?_,?_,r⟩
  · funext j
    unfold lower
    by_cases small : j<p
    · have eq := parts_wt ht j
      rw [cut_wt h small,b j small,←parts_wt t,u] at eq
      omega
    rw [content_end ht (by omega : p≤j),s.late (j+1) (by omega)]
  apply (horizontal_iff ht).mpr
  rw [a,←parts_wt t,u]
  exact ⟨h,rfl,rfl⟩

theorem sweep_blank (l : ℕ) : Source.pairSweep 0 blank (pad l) (pad (l+1)) := by
  induction l with
  | zero => rfl
  | succ l ih => exact ⟨blank,pad l,blank,blank,ih,.nil _,rfl⟩

theorem total_blank (l : ℕ) : total (pad l) 0=0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change 0 + total (pad l) 0=0
    exact (Nat.zero_add _).trans ih

theorem process_blank (l : ℕ) (ds : List ℕ) : Source.active 0 (pad (l+1)) ds := by
  induction ds with
  | nil => exact True.intro
  | cons d ds ih =>
    cases ds with
    | nil => exact total_blank l
    | cons a ds =>
      have eq : (pad l).map (Source.trim 1) = pad l :=
        List.map_replicate (n:=l) (a:=blank) (f:=Source.trim 1)
      have afterDrop : ((pad l).map (Source.trim 1)).drop d = pad (l-d) := by
        rw [eq]
        exact List.drop_replicate
      have joined : ((pad l).map (Source.trim 1)).take d ++ pad (l-d+1) = pad (l+1) := by
        rw [eq]
        simp only [pad,List.take_replicate,List.replicate_append_replicate]
        exact congrArg (fun m => List.replicate m blank) (show min d l+(l-d+1)=l+1 by omega)
      have sw := sweep_blank (l-d)
      rw [←afterDrop] at sw
      rw [←joined] at ih
      exact ⟨total_blank l,pad (l-d+1),sw,ih⟩

theorem empty_agree (s : Shape k 0 μ) (e : ℕ) :
    sourceKat k 0 e μ=paperAtom k 0 μ := by
  funext x
  apply propext
  constructor
  · intro h i j
    exact h.1.bounded i j (Or.inl (Nat.zero_le i))
  intro a
  change ∀ i j, x (i,j)=0 at a
  have z (i j : ℕ) : row x i j=0 := by
    induction j with
    | zero => rfl
    | succ j h => rw [row,h,a,Int.add_zero]
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · intro i j
    exact Int.le_of_eq (a i j).symm
  · exact fun i j _ => a i j
  · intro i j
    exact Int.le_of_eq ((z (i+1) (j+1)).trans (z i j).symm)
  · funext j
    exact (s.late j (Nat.zero_le j)).symm
  cases e with
  | zero => exact True.intro
  | succ e => exact process_blank e (skipped (0+(e+1)) k μ 0 (0+(e+1)))

def SingleStrip (k e : ℕ) : Prop :=
  ∀ {p : ℕ} {μ : Content} {x y z : Board} {ms : List ℕ},
    Shape k (p+1) μ → Table p z → content p z=lower μ →
    Horizontal p (μ 0) z y → rotate (p+1) p y x → Split k μ 0 (p+1) ms →
    (sourceKat k (p+1) e μ x ↔
      Rows.Paper.classFilter (p+1) μ 0 (rows (p+1) x) ms ∧ sourceKat k p e (lower μ) z)

theorem strip_necessary
    (allSizes : ∀ n ν, Shape k n ν → sourceKat k n e ν=paperAtom k n ν) :
    SingleStrip k e := by
  intro p μ x y z ms shape tz _ h r split
  rw [allSizes _ _ shape,allSizes _ _ shape.tail,paperAtom]
  constructor
  · rintro ⟨⟨ns,f,g⟩,w,v,old,hs,rs⟩
    have eq := fixedSplit split ((hook_iff (cap_all shape)).mp f)
    subst ns
    have ready : sourceKat k p e (lower μ) w := by
      rw [allSizes _ _ shape.tail]
      exact old
    have a := ((horizontal_iff tz).mp h).1
    have b := ((horizontal_iff ready.1).mp hs).1
    have same := recoverBefore a.nonneg b.nonneg r rs
    subst v
    have q : w=z := hs.base.symm.trans h.base
    subst w
    exact ⟨g,old⟩
  rintro ⟨g,old⟩
  exact ⟨⟨ms,(hook_iff (cap_all shape)).mpr split,g⟩,z,y,old,h,r⟩

theorem strip_sufficient (step : SingleStrip k e)
    (n : ℕ) (μ : Content) (s : Shape k n μ) :
    sourceKat k n e μ=paperAtom k n μ := by
  induction n generalizing μ with
  | zero => exact empty_agree s e
  | succ p ih =>
    funext x
    apply propext
    constructor
    · intro h
      obtain ⟨z,y,t,c,a,r⟩ := data_before s h.1 h.2.1
      obtain ⟨ms,sp⟩ := split_exists k μ 0 (p+1)
      obtain ⟨b,u⟩ := (step s t c a r sp).mp h
      rw [ih _ s.tail] at u
      rw [paperAtom]
      exact ⟨⟨ms,(hook_iff (cap_all s)).mpr sp,b⟩,z,y,u,a,r⟩
    rw [paperAtom]
    rintro ⟨⟨ms,sp,b⟩,z,y,u,a,r⟩
    rw [←ih _ s.tail] at u
    exact (step s u.1 u.2.1 a r ((hook_iff (cap_all s)).mp sp)).mpr ⟨b,u⟩

theorem raw_local_global (k e : ℕ) :
    (∀ n μ, Shape k n μ → sourceKat k n e μ=paperAtom k n μ) ↔ SingleStrip k e :=
  ⟨fun h => strip_necessary h,fun step => strip_sufficient step⟩
end Superatom.Tableaux.Paper
