import BMP.W85.U14

namespace Superatom.Credit

def gate (l s : ℤ) (q : ℕ) (x : Matrix) : Matrix :=
  if q = 0 then grow l s x else x

def Coupled (l s : ℤ) (q : ℕ) (u v : List Symbol) : Prop :=
  ∀ x, Units x → (Possible l u (gate l s q x) ↔ Possible l v x)

inductive Flow (l s : ℤ) : ℕ → List Symbol → List Symbol → Prop
  | done (q : ℕ) : Flow l s q [] []
  | pause {q : ℕ} {u v : List Symbol} (j : ℤ) : Flow l s q u v →
      Flow l s q (Symbol.cmp j :: u) (Symbol.cmp j :: v)
  | cell {q e f t : ℕ} {d d' : Direction} {u v : List Symbol}
      (start : e = 0 ∨ f = 0) (finish : e - t = 0 ∨ f + t = 0)
      (used : t = e - q)
      (neg : 0 < e → Negative l s d) (pos : 0 < f → Positive l s d)
      (np : f = 0 → ¬Positive l s d)
      (neutral : e = 0 → f = 0 → turn l s d = d)
      (effect : d' = if t = 0 then d else turn l s d)
      (later : Flow l s (f + (q - e)) u v) :
      Flow l s q (Symbol.mark d :: u) (Symbol.mark d' :: v)
variable {l s : ℤ} {q k : ℕ} {u v : List Symbol} {d : Direction}

theorem no_negative (hl : 1 < l) (h : ¬Positive l s d) :
    ¬Negative l s (turn l s d) := by
  rintro ⟨j,a,b,c⟩
  simp only [turn,if_pos a,if_neg (a.prev hl),if_neg (a.next hl)] at b c
  exact h ⟨j,a,by omega,by omega⟩

theorem change_zero (hl : 1 < l) (h : ¬Positive l s d) (ih : Coupled l s 0 u v) :
    Coupled l s 0 (Symbol.mark d :: u) (Symbol.mark (turn l s d) :: v) := by
  intro x hx
  change Possible l (Symbol.mark d :: u) (grow l s x) ↔ _
  constructor
  · rintro ⟨y,g,lo,p⟩
    have down := g.turn_down hl h
    have reach := (adjunction hl g.1.units hx).mpr lo
    have up : Below y (grow l s (shrink l s y)) :=
      (adjunction hl g.1.units down.1.units).mp (Below.self _)
    exact ⟨_,down,reach,(ih _ down.1.units).mp (Possible.weaken p up)⟩
  · rintro ⟨y,g,lo,p⟩
    have lift := g.turn_up hl (no_negative hl h)
    rw [turn_involutive hl] at lift
    exact ⟨_,lift,grow_mono lo l s,(ih _ g.1.units).mpr p⟩

theorem leave_zero (hl : 1 < l) (positive : Positive l s d)
    (out : 0 < k) (ih : Coupled l s k u v) :
    Coupled l s 0 (Symbol.mark d :: u) (Symbol.mark d :: v) := by
  intro x hx
  change Possible l (Symbol.mark d :: u) (grow l s x) ↔ _
  constructor
  · rintro ⟨y,g,lo,p⟩
    have reach := (adjunction hl g.1.units hx).mpr lo
    rw [g.positive positive] at reach
    have b := ih y g.1.units
    rw [gate,if_neg (by omega : k ≠ 0)] at b
    exact ⟨y,g,reach,b.mp p⟩
  · rintro ⟨y,g,lo,p⟩
    have b := ih y g.1.units
    rw [gate,if_neg (by omega : k ≠ 0)] at b
    exact ⟨y,g,lo.trans (hx.grow_up l s),b.mpr p⟩

theorem enter_zero (hq : 0 < q) (negative : Negative l s d)
    (ih : Coupled l s 0 u v) :
    Coupled l s q (Symbol.mark d :: u) (Symbol.mark d :: v) := by
  intro x _
  rw [gate,if_neg (by omega : q ≠ 0)]
  have pinned (y : Matrix) (g : Good l d y) : Possible l u y ↔ Possible l v y := by
    have b := ih y g.1.units
    change Possible l u (grow l s y) ↔ _ at b
    rw [g.negative negative] at b
    exact b
  constructor
  · rintro ⟨y,g,lo,p⟩
    exact ⟨y,g,lo,(pinned y g).mp p⟩
  · rintro ⟨y,g,lo,p⟩
    exact ⟨y,g,lo,(pinned y g).mpr p⟩

theorem keep (hq : 0 < q) (out : 0 < k) (ih : Coupled l s k u v) (d : Direction) :
    Coupled l s q (Symbol.mark d :: u) (Symbol.mark d :: v) := by
  intro x _
  rw [gate,if_neg (by omega : q ≠ 0)]
  constructor
  · rintro ⟨y,g,lo,p⟩
    have b := ih y g.1.units
    rw [gate,if_neg (by omega : k ≠ 0)] at b
    exact ⟨y,g,lo,b.mp p⟩
  · rintro ⟨y,g,lo,p⟩
    have b := ih y g.1.units
    rw [gate,if_neg (by omega : k ≠ 0)] at b
    exact ⟨y,g,lo,b.mpr p⟩

theorem pause (ih : Coupled l s q u v) (j : ℤ) :
    Coupled l s q (Symbol.cmp j :: u) (Symbol.cmp j :: v) := by
  intro x hx
  have eq : rightStep l j (gate l s q x) = gate l s q (rightStep l j x) := by
    by_cases h : q = 0
    · simp only [gate,if_pos h,right_grow]
    · simp only [gate,if_neg h]
  change Possible l u (rightStep l j (gate l s q x)) ↔ Possible l v (rightStep l j x)
  rw [eq]
  exact ih _ (hx.right _ _)

theorem covered {e f t : ℕ} (finish : e - t = 0 ∨ f + t = 0) (used : t = e - q) :
    (t = 0 ∧ e ≤ q) ∨ (t = e ∧ q = 0 ∧ 0 < e) := by
  omega

theorem couple (hl : 1 < l) (m : Flow l s q u v) : Coupled l s q u v := by
  induction m with
  | done => exact fun _ _ => Iff.rfl
  | pause j _ ih => exact pause ih j
  | @cell q e f t d d' u v h fin spent neg pos np neutral delta _ ih =>
    obtain ht | ht := covered fin spent
    · rw [if_pos ht.1] at delta
      subst d'
      by_cases iq : q = 0
      · subst q
        by_cases z : f = 0
        · have id := neutral (by omega) z
          rw [show f+(0-e)=0 by omega] at ih
          have b := change_zero hl (np z) ih
          rw [id] at b
          exact b
        exact leave_zero hl (pos (by omega)) (by omega : 0 < f+(0-e)) ih
      by_cases out : f+(q-e) = 0
      · rw [out] at ih
        exact enter_zero (by omega : 0 < q) (neg (by omega)) ih
      exact keep (by omega : 0 < q) (by omega : 0 < f+(q-e)) ih d
    · rw [if_neg (by omega : t ≠ 0)] at delta
      subst d'
      rw [show f+(q-e)=0 by omega] at ih
      rw [ht.2.1]
      exact change_zero hl (np (by omega)) ih

theorem consume (hl : 1 < l) (m : Flow l s 0 u v) :
    Possible l (Symbol.cmp s :: u) origin ↔ Possible l v origin := by
  change Possible l u (rightStep l s origin) ↔ _
  rw [origin_step]
  exact couple hl m _ origin_units
end Superatom.Credit
