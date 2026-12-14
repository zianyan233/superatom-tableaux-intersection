import BMP.W85.U42

namespace Superatom.Bins

theorem real_entries {n : ℕ} (hn : 2 ≤ n) :
    ∃ R : Typeface, Register n R ∧ traffic n R := by
  obtain ⟨d,g⟩ := Superatom.Layers.multiple_exists n
  have make : Cutter n := by
    intro k A u
    exact Carve.exists hn u
  have good : PanelPurity n d := by
    intro k i A cs X h u f a m hi hx
    exact h.pure_of (literal_rule_of Superatom.Triangle.verified_rule) u hn f a m hi hx
  have fin : Drain n := by
    intro s u v h a b
    exact h.consume (by omega) a b rfl
  have start : Opening n := by
    obtain ⟨X,ok,_,fx,pass⟩ := Superatom.Layers.opening (by omega : 1 < (n : ℤ))
    exact ⟨X,ok.units,fx,pass⟩
  have arr : Arrival n := by
    intro s u v m h a b X hg f
    exact h.at_bound (by omega) a b X hg f
  exact ⟨Layout n d,realRegister make good (actual_top good hn) fin hn g,
    realTraffic good start arr hn g⟩

theorem source_physical : PhysicalTape := by
  intro n ds Y hn t l
  obtain ⟨R,G,_⟩ := real_entries hn
  exact board_tape (conveyor hn) G hn t l

theorem source_deep {n : ℕ} (hn : 2 ≤ n) : gateDeep n := by
  obtain ⟨R,G,pass⟩ := real_entries hn
  have maps : tracks n := by
    intro i ds A B xs ys a b hi h
    exact ⟨a.transport b hn hi h,b.same hn hi⟩
  intro i ds ts A B u hi l m deep g h
  exact board_deep (conveyor hn) G hn maps pass u hi l m deep g h

theorem strict_passes : StrictMoves := by
  intro p hp F G rot x hx lt f s ts b len
  exact strict_move hp (source_deep (by omega)) rot hx lt s b len

theorem carrier_all (k : ℕ) : Tableaux.Paper.CarrierAtBlocks k :=
  moves_to_blocks strict_passes turn_exists k
end Superatom.Bins

namespace Superatom.Tableaux.Paper
open Tropical Rows

theorem reduction_exact (k e : ℕ) :
    (∀ n μ, Shape k n μ → sourceKat k n e μ=paperAtom k n μ) ↔
      CarrierAtBlocks k := by
  have rowMeet : RowMeet k := by
    intro p mu x ms s t c b
    exact meet_from_sameTape k (obtain_tape k Bins.source_physical) s t c b
  have meet : GridMeet k := by
    intro p mu x ms s t c b
    exact ((meet_records k).mpr rowMeet) s t c b
  exact (raw_local_global k e).trans
    ((raw_normal k e).trans ((panel_normal k).trans (guarded_carrier k meet)))

theorem original_tableaux (k e n : ℕ) (μ : Content) (h : Shape k n μ) :
    sourceKat k n e μ=paperAtom k n μ :=
  (reduction_exact k e).mpr (Bins.carrier_all k) n μ h
end Superatom.Tableaux.Paper

#print axioms Superatom.Bins.real_entries
#print axioms Superatom.Bins.source_physical
#print axioms Superatom.Bins.source_deep
#print axioms Superatom.Bins.strict_passes
#print axioms Superatom.Bins.carrier_all
#print axioms Superatom.Tableaux.Paper.reduction_exact
#print axioms Superatom.Tableaux.Paper.original_tableaux
