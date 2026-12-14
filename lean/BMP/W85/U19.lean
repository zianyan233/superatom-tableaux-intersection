import BMP.W85.U18

namespace Superatom.Layers
variable {l s : ℤ} {u v : List Record} {m : ℕ}

theorem Plan.boundary (h : Plan l s u m v) (hl : 1<l)
    (hu : ready l s u) (hv : ready l s v) :
    Credit.Coupled l s (raw v).1 (projectTape l u) (projectTape l v) := by
  have count_end := h.signs.2.1
  exact Credit.couple hl (h.credit hl hu hv (by omega))

theorem Journey.at_bound (h : Journey l s u m v) (hl : 1<l)
    (hu : ready l s u) (hv : ready l s v) (X : Matrix) (hx : Units X)
    (good : Below (grow l s X) X ∨ 0 < (raw v).1) :
    Possible l (projectTape l u) X ↔ Possible l (projectTape l v) X := by
  have f := h.plan.boundary hl hu hv X hx
  by_cases z : (raw v).1 = 0
  · rw [Credit.gate, if_pos z] at f
    have stay : Below (grow l s X) X := good.resolve_right (by omega)
    exact ⟨fun a => f.mp (Possible.weaken a (hx.grow_up l s)),
      fun b => Possible.weaken (f.mpr b) stay⟩
  rw [Credit.gate, if_neg z] at f
  exact f
end Superatom.Layers
