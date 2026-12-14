import BMP.W85.U28

namespace Superatom.Bins
open Superatom.Layers (Record ready raw Journey projectTape Multiple Pure fixedAt)
variable {n d a k r i : ℕ} {A : Board} {cells : List Board} {ds ts : List ℕ}
  {xs ys : List Slab} {D E : Panels} {s : ℤ} {R : Link} {p : List Break}
  {x : Wire} {u : List Record}
open Superatom.Layers (insertion)

def Opening (n : ℕ) := ∃ X, Units X ∧
  (∀ s, 0<s → s<(n:ℤ) → Below (grow n s X) X) ∧
  ∀ a, Possible n (insertion n ++ a) origin ↔ Possible n a X

def Arrival (n : ℕ) : Prop :=
  ∀ {s : ℤ} {u v : List Record} {m : ℕ}, Journey n s u m v →
    ready n s u → ready n s v → ∀ X, Units X →
    (Below (grow n s X) X ∨ 0<(raw v).1) →
    (Possible n (projectTape n u) X ↔ Possible n (projectTape n v) X)

theorem realTraffic (good : PanelPurity n d) (start : Opening n) (endpt : Arrival n)
    (hn : 2≤n) (g : Multiple n d) : traffic n (Layout n d) := by
  intro i ds ts xs ys D E p q hi l h step deep
  have e : (i:ℤ)%n=i := Int.emod_eq_of_lt (by omega) (by omega)
  obtain ⟨u,r,c⟩ := p.spell good hn hi e (by omega) g h
  obtain ⟨v,t,b⟩ := q.spell good hn hi e (by omega) g h
  have m : Moves n i (packed xs) 1 (packed ys) := .step step (.none _)
  have z := r.journey t hn hi e m
  obtain ⟨X,ok,fixAt,readOut⟩ := start
  rw [readOut,readOut,←c,←b]
  apply endpt z r.valid t.valid X ok
  rcases deep with pos|free
  · exact .inl (fixAt i (by omega) (by omega))
  apply Or.inr
  rw [t.stats hi]
  exact Nat.mul_pos g.1 free
end Superatom.Bins
