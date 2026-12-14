import BMP.W85.U12

namespace Superatom.Layers
open Symbol

def insertion : ℕ → List Symbol
  | 0 => []
  | n+1 => insertion n ++ descentWord ((n:ℤ)+1) n

def chart (q j c : ℤ) :=
  if c ≤ q then max 0 (min j (q-c)) + max 0 (j-q) else max 0 (j-c)

def Prefix (l q : ℤ) (x : Matrix) :=
  ∀ j c, 0 ≤ c → c ≤ l → x j c=chart q j c

def Interim (l q t : ℤ) (x : Matrix) :=
  ∀ j c, 0 ≤ c → c ≤ l → x j c=if c≤q-t then chart q j c else chart (q+1) j c
variable {l q t : ℤ} {x y : Matrix}

theorem Prefix.start (l : ℤ) : Prefix l 0 origin := by
  intro j c lo _
  unfold origin chart
  split <;> omega

theorem Prefix.begin (h : Prefix l q x) : Interim l q 0 x := by
  intro j c lo hi
  rw [h j c lo hi,Int.sub_zero]
  split
  · rfl
  · unfold chart
    split <;> split <;> omega

theorem Interim.next (h : Interim l q t x) (lt : q<l) (u : 0≤t) (v : t<q) :
    Interim l q (t+1) (rightStep l (q-t) x) := by
  intro j c lo hi
  have w : Window 0 l c := ⟨lo,by omega⟩
  have act : active l (q-t) c ↔ q-t=c := active.chart (by omega : 0<q-t) (by omega) w
  by_cases a : q-t=c
  · simp only [rightStep,if_pos (act.mpr a)]
    rw [h j (c-1) (by omega) (by omega),h j (c+1) (by omega) (by omega),
      if_pos (by omega : c-1≤q-t),if_neg (by omega : ¬c+1≤q-t),
      if_neg (by omega : ¬c≤q-(t+1))]
    simp only [chart,if_pos (by omega : c-1≤q),if_pos (by omega : c+1≤q+1),
      if_pos (by omega : c≤q+1)]
    omega
  · simp only [rightStep,if_neg (mt act.mp a)]
    rw [h j c lo hi]
    have p : c≤q-t ↔ c≤q-(t+1) := by omega
    simp only [p]

theorem Interim.endAt (h : Interim l q q x) : Prefix l (q+1) x := by
  intro j c lo hi
  rw [h j c lo hi]
  split
  · unfold chart
    split <;> split <;> omega
  · rfl

theorem inserted (hl : 1<l) (hx : Sheet l x) (p : Prefix l q x) (lt : q<l)
    (n : ℕ) (hn : (n:ℤ)≤q) :
    ∃ y, Sheet l y ∧ Interim l q n y ∧
      ∀ a, Possible l (descentWord (q+1) n ++ a) x ↔ Possible l a y := by
  induction n with
  | zero => exact ⟨x,hx,p.begin,fun _ => Iff.rfl⟩
  | succ n ih =>
    obtain ⟨v,hv,stage,e⟩ := ih (by omega)
    rw [Int.natCast_succ]
    refine ⟨_,hv.right hl _,stage.next lt (by omega) (by omega),fun a => ?_⟩
    rw [descentWord,List.append_assoc,e,Int.add_sub_cancel]
    exact Iff.rfl

theorem opened (hl : 1<l) (m : ℕ) (hm : (m:ℤ)≤l) :
    ∃ x, Sheet l x ∧ Prefix l m x ∧
      ∀ a, Possible l (insertion m ++ a) origin ↔ Possible l a x := by
  induction m with
  | zero => exact ⟨origin,Sheet.origin (by omega),Prefix.start _,fun _ => Iff.rfl⟩
  | succ m ih =>
    obtain ⟨v,hv,stage,e⟩ := ih (by omega)
    obtain ⟨z,hz,endp,t⟩ := inserted hl hv stage (by omega) m le_rfl
    rw [Int.natCast_succ]
    refine ⟨z,hz,endp.endAt,fun a => ?_⟩
    rw [insertion,List.append_assoc,e]
    exact t a

theorem Prefix.tail (h : Prefix l l x) : DescTail x l := by
  intro j c d lo cd hi drop
  rw [h j c (by omega) (by omega),h j (c-1) (by omega) (by omega)] at drop
  rw [h j c (by omega) (by omega),h j d (by omega) hi]
  simp only [chart,if_pos (show c≤l by omega),if_pos (show c-1≤l by omega),
    if_pos hi] at drop ⊢
  omega

theorem Prefix.fixed (h : Prefix l l x) (hx : Sheet l x) (hl : 1<l)
    {s : ℤ} (lo : 0<s) (hi : s<l) : Below (grow l s x) x := by
  apply periodicBelow (r:=0) (hx.grow hl s).per hx.per (by omega)
  intro j c w
  have e : c ≤ l := by have t := w.2;omega
  rw [grow]
  split
  · have a : j ≠ 0 := by
      intro t
      subst j
      have q := (active.chart lo (by omega : s<0+l)
        (show Window 0 l 0 from ⟨le_rfl,by omega⟩)).mp (by assumption)
      omega
    have b : j ≠ l := by
      intro t
      subst j
      have q := (active.chart lo (by omega : s<0+l)
        (show Window 0 l l from ⟨by omega,by omega⟩)).mp (by assumption)
      omega
    rw [h _ _ w.1 e,h _ _ w.1 e,h _ _ w.1 e]
    simp only [chart,if_pos e]
    omega
  · exact le_refl _

theorem opening (hl : 1 < l) :
    ∃ x, Sheet l x ∧ DescTail x l ∧ (∀ s, 0<s → s<l → Below (grow l s x) x) ∧
      ∀ a, Possible l (insertion l.toNat ++ a) origin ↔ Possible l a x := by
  obtain ⟨x,hx,c,t⟩ := opened hl l.toNat (by omega)
  rw [Int.toNat_of_nonneg (by omega : 0≤l)] at c
  exact ⟨x,hx,c.tail,fun _ a b => c.fixed hx hl a b,t⟩
end Superatom.Layers
