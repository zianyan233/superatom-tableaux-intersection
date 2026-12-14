import BMP.W85.U11

namespace Superatom

abbrev Schedule := ℤ → ℤ

def Regular (n : ℤ) (h : Schedule) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → i ≤ h i ∧ h i ≤ n ∧
    (i < n → h i ≤ h (i+1) ∧ (h i < n → h i < h (i+1)))

def peel (h : Schedule) : Schedule := fun i => if i=1 then 1 else h i

def stopAt (blocks : Bool) (r f a : ℤ) : ℤ :=
  if blocks then (if f < r then a else f) else a

def Run (n l : ℤ) (h : Schedule) (blocks : Bool) :
    ℤ → ℤ → List (List Matrix) → Matrix → Prop
  | _, _, [], _ => True
  | r, f, ds::rest, x =>
    r ≤ n ∧ ∃ v w, Reads r l ds x v ∧ Sheet l w ∧
    Scan r l (stopAt blocks r f (h r)) v w ∧
    Run n l h blocks (r+1) (stopAt blocks r f (h r)) rest w
variable {x y z : Matrix} {r l f n t : ℤ} {h g : Schedule} {ds : List (List Matrix)}
  {p : Bool}

theorem Regular.step (reg : Regular n h) (hr : 1 ≤ r) (hn : r < n) :
    h r ≤ h (r+1) := by
  exact ((reg r hr (by omega)).2.2 hn).1

theorem Run.weak (nl : n < l) (hr : 1 ≤ r)
    (hg : ∀ i, 1 ≤ i → i ≤ n → i ≤ g i ∧ g i ≤ n)
    (safe : r ≤ n → f ≤ n)
    (a : Run n l g p r f ds x) (hy : Sheet l y) (le : Below x y) :
    Run n l g p r f ds y := by
  induction ds generalizing r f x y with
  | nil => trivial
  | cons m rest ih =>
    obtain ⟨rn,v,w,rv,hw,sw,more⟩ := a
    obtain ⟨v',rv',b⟩ := rv.weaken le
    have hv' := rv'.endSheet hy
    have lok : r ≤ stopAt p r f (g r) ∧ stopAt p r f (g r) ≤ n := by
      have q := hg r hr rn
      have e := safe rn
      unfold stopAt
      split
      · split <;> omega
      · omega
    obtain ⟨hw',sw'⟩ := makeScan hv' lok.1 (l:=l) (by omega)
    have le' := sw.compare sw' (by omega) hw hv' hw' b le_rfl
    exact ⟨rn,v',_,rv',hw',sw',ih (by omega) (fun _ => lok.2) more hw' le'⟩

theorem Run.relax (reg : Regular n h) (nl : n < l) (hr : 1 ≤ r)
    (hg : ∀ i, 1 ≤ i → i ≤ n → i ≤ g i ∧ g i ≤ h i)
    (safe : r ≤ n → f ≤ h r)
    (a : Run n l h false r t ds x) (hy : Sheet l y) (le : Below x y) :
    Run n l g p r f ds y := by
  induction ds generalizing r f t x y with
  | nil => trivial
  | cons m rest ih =>
    obtain ⟨rn,v,w,rv,hw,sw,more⟩ := a
    obtain ⟨v',rv',b⟩ := rv.weaken le
    have hv' := rv'.endSheet hy
    have hn := (reg r hr rn).2.1
    have lok : r ≤ stopAt p r f (g r) ∧ stopAt p r f (g r) ≤ h r := by
      have q := hg r hr rn
      have e := safe rn
      unfold stopAt
      split
      · split <;> omega
      · omega
    obtain ⟨hw',sw'⟩ := makeScan hv' lok.1 (l:=l) (by omega)
    have le' := sw.compare sw' (by omega) hw hv' hw' b lok.2
    have safe' (next : r+1 ≤ n) := le_trans lok.2 (reg.step hr (by omega : r < n))
    exact ⟨rn,v',_,rv',hw',sw',ih (by omega) safe' more hw' le'⟩

theorem Regular.stops (reg : Regular n h) :
    ∀ i, 1 ≤ i → i ≤ n → i ≤ h i ∧ h i ≤ n :=
  fun i lo hi => ⟨(reg i lo hi).1,(reg i lo hi).2.1⟩

theorem Regular.peeled (reg : Regular n h) :
    ∀ i, 1 ≤ i → i ≤ n → i ≤ peel h i ∧ peel h i ≤ h i := by
  intro i lo hi
  have b := (reg i lo hi).1
  unfold peel
  split <;> omega

theorem Regular.phases (reg : Regular n h) (hr : 2 ≤ r) (rn : r ≤ n)
    (fl : r-1 ≤ f) (fr : f ≤ h (r-1)) :
    let e := stopAt true r f (h r)
    r ≤ e ∧ e ≤ h r ∧ Stage r f e n (h r) := by
  have g := reg.step (by omega : 1 ≤ r-1) (by omega : r-1 < n)
  have c := ((reg (r-1) (by omega) (by omega)).2.2 (by omega)).2
  rw [Int.sub_add_cancel] at g c
  obtain ⟨a,b⟩ := reg.stops r (by omega) rn
  by_cases pf : h (r-1) < n
  · have e := c pf
    simp only [stopAt, ↓reduceIte, Stage]
    split <;> omega
  · simp only [stopAt, ↓reduceIte, Stage]
    split <;> omega

theorem jointRest {s0 : ℤ} (reg : Regular n h) (nl : n < l) (hr : 2 ≤ r)
    (fl : r-1 ≤ f) (fr : f ≤ h (r-1))
    (s : State r f n l x y z) (hx : Sheet l x) (hy : Sheet l y) (hz : Sheet l z)
    (pRun : Run n l h true r f ds y) (qRun : Run n l (peel h) false r t ds z) :
    Run n l h false r s0 ds x := by
  induction ds generalizing r f t s0 x y z with
  | nil => trivial
  | cons m rest ih =>
    obtain ⟨rn,p1,p2,pRead,pGood,pScan,pMore⟩ := pRun
    obtain ⟨_,q1,q2,qRead,qGood,qScan,qMore⟩ := qRun
    have e := reg.phases hr rn fl fr
    have hbound := reg.stops r (by omega) rn
    have hl : 0 < l := by omega
    obtain ⟨u,v,w,rd,hu,hv,hw,s1,bv,bw⟩ :=
      Reads.joint hl s hx hy hz pRead qRead (Below.self y) (Below.self z)
    have eq : stopAt false r t (peel h r)=h r := by simp [stopAt,peel,show r ≠ 1 by omega]
    rw [eq] at qScan qMore
    obtain ⟨su,cu⟩ := makeScan hu hbound.1 (l:=l) (by omega)
    obtain ⟨sv,cv⟩ := makeScan hv e.1 (l:=l) (by have := e.2.1; omega)
    obtain ⟨sw,cw⟩ := makeScan hw hbound.1 (l:=l) (by omega)
    have pp := pScan.compare cv hl pGood hv sv bv le_rfl
    have qq := qScan.compare cw hl qGood hw sw bw le_rfl
    have gg : ∀ i, 1 ≤ i → i ≤ n → i ≤ peel h i ∧ peel h i ≤ n :=
      fun i a b => ⟨(reg.peeled i a b).1,le_trans (reg.peeled i a b).2 (reg.stops i a b).2⟩
    have pNext := Run.weak nl (by omega) reg.stops (fun _ => le_trans e.2.1 hbound.2) pMore sv pp
    have qNext := Run.weak nl (by omega) gg (fun _ => hbound.2) qMore sw qq
    have new := s1.stage (by omega) e.1 e.2.1 hbound.2 nl e.2.2 hv.slope sv.slope
      cu cv cw su.per sv.per sw.per
    have gl : r+1-1 ≤ stopAt true r f (h r) := by rw [Int.add_sub_cancel]; exact e.1
    have gr : stopAt true r f (h r) ≤ h (r+1-1) := by rw [Int.add_sub_cancel]; exact e.2.1
    exact ⟨rn,u,_,rd,su,cu,ih (by omega) gl gr new su sv sw pNext qNext⟩

theorem rankIntersection (reg : Regular n h) (nl : n < l)
    (hx : Sheet l x) (tail : DescTail x l) (ds : List (List Matrix)) :
    Run n l h false 1 0 ds x ↔
      Run n l h true 1 0 ds x ∧ Run n l (peel h) false 1 0 ds x := by
  constructor
  · intro a
    have safe : 1 ≤ n → (0:ℤ) ≤ h 1 := fun hn => le_trans (by omega) (reg.stops 1 le_rfl hn).1
    exact ⟨Run.relax reg nl le_rfl (fun i b c => ⟨(reg.stops i b c).1,le_rfl⟩)
      safe a hx (Below.self x), Run.relax reg nl le_rfl reg.peeled safe a hx (Below.self x)⟩
  · rintro ⟨pRun,qRun⟩
    cases ds with
    | nil => trivial
    | cons m rest =>
      obtain ⟨rn,p1,p2,pRead,pGood,pScan,pMore⟩ := pRun
      obtain ⟨_,q1,q2,qRead,qGood,qScan,qMore⟩ := qRun
      have hl : 0 < l := by omega
      obtain ⟨u,rd,hu,du,pu,qu⟩ :=
        Reads.commonFirst hl hx tail pRead qRead (Below.self x) (Below.self x)
      have he := reg.stops 1 le_rfl rn
      have pp0 : stopAt true 1 0 (h 1)=h 1 := by simp [stopAt]
      have qq0 : stopAt false 1 0 (peel h 1)=1 := by simp [stopAt,peel]
      rw [pp0] at pScan pMore
      rw [qq0] at qScan qMore
      obtain ⟨sp,cp⟩ := makeScan hu he.1 (l:=l) (by omega)
      obtain ⟨sq,cq⟩ := makeScan hu (le_rfl : (1:ℤ)≤1) (l:=l) (by omega)
      have pp := pScan.compare cp hl pGood hu sp pu le_rfl
      have qq := qScan.compare cq hl qGood hu sq qu le_rfl
      have gg : ∀ i, 1 ≤ i → i ≤ n → i ≤ peel h i ∧ peel h i ≤ n :=
        fun i a b => ⟨(reg.peeled i a b).1,le_trans (reg.peeled i a b).2 (reg.stops i a b).2⟩
      have pNext := Run.weak nl (by omega) reg.stops (fun _ => he.2) pMore sp pp
      have qNext := Run.weak nl (by omega) gg (fun _ => rn) qMore sq qq
      have s0 := first he.1 he.2 nl hu.slope du cp cq
      have s1 := s0.next le_rfl he.1 he.2 nl sp.per sp.per sq.per
      have last := jointRest (s0:=h 1) reg nl (by omega) (by have := he.1; omega) (by rw [Int.add_sub_cancel])
        s1 sp sp sq pNext qNext
      exact ⟨rn,u,_,rd,sp,cp,last⟩
end Superatom
