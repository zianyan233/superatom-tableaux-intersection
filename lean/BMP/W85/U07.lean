import BMP.W85.U06

namespace Superatom

inductive Symbol
  | cmp (s : ℤ)
  | mark (d : Direction)
open Symbol

def Possible (l : ℤ) : List Symbol → Matrix → Prop
  | [], _ => True
  | Symbol.cmp s :: a, x => Possible l a (rightStep l s x)
  | mark d :: a, x => ∃ v, Good l d v ∧ Below v x ∧ Possible l a v

def Equivalent (l : ℤ) (a b : List Symbol) : Prop := ∀ x, Possible l a x ↔ Possible l b x
variable {l r s : ℤ} {x y : Matrix} {a b c : List Symbol} {d : Direction}

theorem Possible.weaken (h : Possible l a x) (e : Below x y) : Possible l a y := by
  induction a generalizing x y with
  | nil => exact True.intro
  | cons w tail ih =>
    cases w with
    | cmp t => exact ih h (right_mono e l t)
    | mark z =>
      obtain ⟨v,good,lo,k⟩ := h
      exact ⟨v,good,lo.trans e,k⟩

theorem same_prefix (_hl : 1 < l) (p : List Symbol)
    (f : ∀ u, Units u → Possible l a u → Possible l b u)
    (hx : Units x) (h : Possible l (p++a) x) : Possible l (p++b) x := by
  induction p generalizing x with
  | nil => exact f x hx h
  | cons w tail ih =>
    cases w with
    | cmp t => exact ih (hx.right l t) h
    | mark z =>
      obtain ⟨v,good,lo,k⟩ := h
      exact ⟨v,good,lo,ih good.1.units k⟩

theorem Equivalent.prefix (e : Equivalent l a b) (p : List Symbol) :
    Equivalent l (p++a) (p++b) := by
  intro u
  induction p generalizing u with
  | nil => exact e u
  | cons w tail ih =>
    cases w with
    | cmp t => exact ih (rightStep l t u)
    | mark z =>
      constructor
      · rintro ⟨v,g,lo,k⟩
        exact ⟨v,g,lo,(ih v).mp k⟩
      · rintro ⟨v,g,lo,k⟩
        exact ⟨v,g,lo,(ih v).mpr k⟩

theorem split_mark (l : ℤ) (d : Direction) (p a : List Symbol) :
    Equivalent l (p++mark d::a) (p++mark d::mark d::a) := by
  apply Equivalent.prefix
  intro x
  constructor
  · rintro ⟨v,g,lo,k⟩
    exact ⟨v,g,lo,v,g,Below.self v,k⟩
  · rintro ⟨v,g,lo,u,_,le,k⟩
    exact ⟨v,g,lo,Possible.weaken k le⟩

def Straight (d : Direction) := ∀ j, d.col j = origin j d.r

theorem first_mark (hl : 1 < l) :
    Possible l (mark d::a) origin ↔ Straight d ∧ Possible l a origin := by
  constructor
  · rintro ⟨v,g,lo,k⟩
    have e : v = origin := by
      funext j c
      have q := g.1.floor j c
      have a' := lo j c
      unfold origin at a' ⊢
      omega
    subst v
    exact ⟨fun j => (g.2 j).symm,k⟩
  · rintro ⟨eq,k⟩
    exact ⟨origin,⟨Sheet.origin (by omega),fun j => (eq j).symm⟩,Below.self origin,k⟩

theorem leading_marks (hl : 1 < l) (dirs : List Direction) :
    Possible l (dirs.map mark ++ a) origin ↔
      (∀ d ∈ dirs, Straight d) ∧ Possible l a origin := by
  induction dirs with
  | nil => simp
  | cons d rest ih =>
    simp only [List.map_cons,List.cons_append,first_mark hl,ih,List.forall_mem_cons,and_assoc]
end Superatom
