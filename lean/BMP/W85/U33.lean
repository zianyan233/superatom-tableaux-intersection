import BMP.W85.U32

namespace Superatom.Tableaux.Paper
open Tropical Rows Signature Signature.Binary
variable {n p k : ℕ} {x y z : Board} {μ : Content}

theorem weightWitness (h : Table n y) (room : p<n) (r : rotate n p y x) :
    Table n x ∧ wt x 0 n=wt y p n ∧
    (∀ j, j<p → wt x (j+1) n=wt y j n) ∧
    ∀ j, p<j → wt x j n=wt y j n := by
  induction p generalizing y with
  | zero =>
    change y=x at r
    subst y
    exact ⟨h,rfl,fun j hj => False.elim ((Nat.not_lt_zero j) hj),fun _ _ => rfl⟩
  | succ p ih =>
    obtain ⟨v,s,t⟩ := r
    have f : Flip n p y v := ((reflect_iff h.nonneg).mp s) ▸ spin_correct h.nonneg n p
    obtain ⟨hx,a,b,c⟩ := ih (f.table h room) (by omega) t
    refine ⟨hx,a.trans (f.weight h.nonneg).1,?_,?_⟩
    · intro j hj
      by_cases eq : j=p
      · subst j
        exact (c (p+1) (by omega)).trans (f.weight h.nonneg).2
      exact (b j (by omega)).trans (f.other (by omega : j≠p ∧ j≠p+1) n)
    exact fun j hj => (c j (by omega)).trans (f.other (by omega : j≠p ∧ j≠p+1) n)

theorem afterWitness (shape : Shape k (p+1) μ)
    (t : Table p z) (c : content p z=lower μ)
    (h : Horizontal p (μ 0) z y) (r : rotate (p+1) p y x) :
    Table (p+1) x ∧ content (p+1) x=μ := by
  obtain ⟨hy,base,massAtHead⟩ := (horizontal_iff t).mp h
  obtain ⟨hx,a,b,_⟩ := weightWitness hy (show p<p+1 by omega) r
  refine ⟨hx,?_⟩
  funext j
  by_cases small : j<p+1
  · cases j with
    | zero =>
      rw [←parts_wt hx] at a
      omega
    | succ j =>
      have v := (b j (by omega)).trans (cut_wt hy (show j<p by omega)).symm
      rw [base,←parts_wt t,c,←parts_wt hx] at v
      unfold lower at v
      omega
  exact (content_end hx (by omega : p+1≤j)).trans (shape.late j (by omega)).symm
end Superatom.Tableaux.Paper

namespace Superatom.Tableaux.Paper
open Tropical Rows Signature.Binary

def Rectangular (k : ℕ) : Prop :=
  ∀ {p : ℕ} {μ : Content} {x y z : Board} {ms : List ℕ},
    Shape k (p+1) μ → Table (p+1) x → content (p+1) x=μ →
    Table p z → content p z=lower μ → Horizontal p (μ 0) z y →
    rotate (p+1) p y x → Split k μ 0 (p+1) ms →
    (Kat k (p+1) x ↔
      Rows.Paper.classFilter (p+1) μ 0 (rows (p+1) x) ms ∧ Kat k p z)

theorem one_on_table {k n : ℕ} {μ : Content} {x : Board}
    (s : Shape k n μ) (t : Table n x) (c : content n x=μ) (e : ℕ) :
    sourceKat k n e μ x ↔ Kat k n x := by
  rw [source_normal s e]
  exact ⟨fun w => w.2.2,fun w => ⟨t,c,w⟩⟩

theorem raw_normal (k e : ℕ) : SingleStrip k e ↔ Rectangular k := by
  constructor
  · intro h p μ x y z ms s tx cx tz cz a r b
    have u := h s tz cz a r b
    rwa [one_on_table s tx cx,one_on_table s.tail tz cz] at u
  intro h p μ x y z ms s tz cz a r b
  obtain ⟨tx,cx⟩ := afterWitness s tz cz a r
  rw [one_on_table s tx cx,one_on_table s.tail tz cz]
  exact h s tx cx tz cz a r b
end Superatom.Tableaux.Paper
