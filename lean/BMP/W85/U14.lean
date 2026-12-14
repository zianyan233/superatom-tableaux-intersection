import BMP.W85.U13

namespace Superatom.Layers
open Symbol

abbrev Facet := ℤ → ℤ

noncomputable def template (l r : ℤ) (f : Facet) : Matrix := by
  classical
  exact if h : ∃ y, Good l ⟨r,f⟩ y then h.choose else fun j _ => f j
variable {l n r z : ℤ} {p : Bool} {h : Schedule} {x y : Matrix} {f : Facet}

theorem template_col (l r : ℤ) (f : Facet) (j : ℤ) : template l r f j r=f j := by
  unfold template
  split
  next h => exact h.choose_spec.2 j
  next => rfl

theorem template_ok (g : Good l ⟨r,f⟩ y) : Sheet l (template l r f) := by
  have h : ∃ y, Good l ⟨r,f⟩ y := ⟨y,g⟩
  unfold template
  rw [dif_pos h]
  exact h.choose_spec.1

def fixedAt (r : ℤ) (f : Facet) := mark ⟨r,f⟩

theorem fixed_read (d : List Facet) (tail : List Symbol) (x : Matrix) :
    Possible l (d.map (fixedAt r) ++ tail) x ↔
    ∃ y, Reads r l (d.map (template l r)) x y ∧ Possible l tail y := by
  induction d generalizing x with
  | nil =>
    change Possible l tail x ↔ ∃ y, x=y ∧ Possible l tail y
    simp
  | cons v rest ih =>
    constructor
    · rintro ⟨u,g,lo,next⟩
      obtain ⟨w,read,t⟩ := (ih u).mp next
      exact ⟨w,⟨template_ok g,u,⟨g.1,lo,fun j =>
        (g.2 j).trans (template_col l r v j).symm⟩,read⟩,t⟩
    · rintro ⟨w,⟨_,u,⟨hu,lo,eq⟩,read⟩,t⟩
      exact ⟨u,⟨hu,fun j => (eq j).trans (template_col l r v j)⟩,lo,
        (ih u).mpr ⟨w,read,t⟩⟩

noncomputable def panels (l : ℤ) : ℤ → List (List Facet) → List (List Matrix)
  | _, [] => []
  | r, d::rest => d.map (template l r) :: panels l (r+1) rest

def boundary (l : ℤ) (h : Schedule) (p : Bool) : ℤ → ℤ → List (List Facet) → List Symbol
  | _, _, [] => []
  | r, z, d::rest =>
    let e := stopAt p r z (h r)
    d.map (fixedAt r) ++ (sweepWord r l e ++ boundary l h p (r+1) e rest)

def readWord (l : ℤ) (h : Schedule) (p : Bool) (D : List (List Facet)) :=
  insertion l.toNat ++ boundary l h p 1 0 D

theorem boundary_exact (hl : 1<l) (nl : n<l) (hr : 1≤r)
    (stops : ∀ i, 1≤i → i≤n → i≤h i ∧ h i≤n)
    (safe : r≤n → z≤n) (D : List (List Facet))
    (len : (D.length:ℤ)+r≤n+1) (hx : Sheet l x) :
    Possible l (boundary l h p r z D) x ↔ Run n l h p r z (panels l r D) x := by
  induction D generalizing r z x with
  | nil => exact Iff.rfl
  | cons d rest ih =>
    rw [List.length_cons,Int.natCast_succ] at len
    have rn : r≤n := by omega
    have bound : r≤stopAt p r z (h r) ∧ stopAt p r z (h r)≤n := by
      have a := stops r hr rn
      have b := safe rn
      unfold stopAt
      split
      · split <;> omega
      · omega
    rw [boundary,panels]
    simp only [fixed_read]
    constructor
    · rintro ⟨v,read,more⟩
      have hv := read.endSheet hx
      obtain ⟨hw,s⟩ := makeScan hv bound.1 (l:=l) (by omega)
      have last := (sweep_exact hl hv hw s bound.1 (by omega) _).mp more
      exact ⟨rn,v,_,read,hw,s,(ih (by omega) (fun _ => bound.2) (by omega) hw).mp last⟩
    · rintro ⟨_,v,w,read,hw,s,last⟩
      have hv := read.endSheet hx
      have more := (ih (by omega) (fun _ => bound.2) (by omega) hw).mpr last
      exact ⟨v,read,(sweep_exact hl hv hw s bound.1 (by omega) _).mpr more⟩

theorem schedules (reg : Regular n h) (hn : 1≤n) (nl : n<l)
    (D : List (List Facet)) (len : (D.length:ℤ)≤n) :
    Possible l (readWord l h false D) origin ↔
      Possible l (readWord l h true D) origin ∧
      Possible l (readWord l (peel h) false D) origin := by
  have hl : 1<l := by omega
  obtain ⟨X,HX,desc,_,op⟩ := opening hl
  have pe : ∀ i, 1≤i → i≤n → i≤peel h i ∧ peel h i≤n :=
    fun i a b => ⟨(reg.peeled i a b).1,le_trans (reg.peeled i a b).2 (reg.stops i a b).2⟩
  have convert {g : Schedule} (p : Bool) (st : ∀ i, 1≤i → i≤n → i≤g i ∧ g i≤n) :
      Possible l (readWord l g p D) origin ↔ Run n l g p 1 0 (panels l 1 D) X :=
    (op _).trans (boundary_exact hl nl le_rfl st (by omega) D (by omega) HX)
  rw [convert false reg.stops,convert true reg.stops,convert false pe]
  exact rankIntersection reg nl HX desc _
end Superatom.Layers
