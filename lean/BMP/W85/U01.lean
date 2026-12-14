import Mathlib.Data.Int.Basic
import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.Int.LeastGreatest

namespace Superatom

abbrev Matrix := ℤ → ℤ → ℤ

def Slope (x : Matrix) : Prop :=
  ∀ j c d, c ≤ d → x j d ≤ x j c ∧ x j c ≤ x j d + (d - c)

def Period (l : ℤ) (x : Matrix) : Prop :=
  ∀ j c, x (j+l) (c+l) = x j c

def Window (r l c : ℤ) : Prop := r ≤ c ∧ c ≤ r+l

def Bound (f l c d : ℤ) : Prop :=
  d ≤ f ∨ (f < c ∧ d ≤ f+l) ∨ (f+l < c ∧ d ≤ f+l+l)

def Meet (r l : ℤ) (x y z : Matrix) : Prop :=
  ∀ j c, Window r l c → x j c = min (y j c) (z j c)

def Tight (r f l : ℤ) (y z : Matrix) : Prop :=
  ∀ j c d, Window r l c → c ≤ d → Bound f l c d →
    y j c < z j c → y j c = y j d + (d - c)

structure State (r f n l : ℤ) (x y z : Matrix) : Prop where
  meet : Meet r l x y z
  tight : f < n → Tight r f l y z
variable {r f e n l a : ℤ} {x y z w x' y' z' : Matrix}

theorem State.next (h : State r e n l x y z)
    (hr : 1 ≤ r) (he : r ≤ e) (hen : e ≤ n) (hn : n < l)
    (px : Period l x) (py : Period l y) (pz : Period l z) :
    State (r+1) e n l x y z := by
  constructor
  · intro j c hc
    unfold Window at hc
    by_cases mid : c ≤ r+l
    · exact h.meet j c ⟨by omega, mid⟩
    · have hw : Window r l (c-l) := by unfold Window; omega
      have step := h.meet (j-l) (c-l) hw
      have hp (u : Matrix) (hu : Period l u) : u (j-l) (c-l) = u j c := by
        simpa using (hu (j-l) (c-l)).symm
      rw [hp x px, hp y py, hp z pz] at step
      exact step
  · intro lt j c d hc hd bd yz
    unfold Window at hc
    by_cases mid : c ≤ r+l
    · exact h.tight lt j c d ⟨by omega, mid⟩ hd bd yz
    · have hw : Window r l (c-l) := by unfold Window; omega
      have bd' : Bound e l (c-l) (d-l) := by unfold Bound at bd ⊢; omega
      have hp (u : Matrix) (hu : Period l u) (b : ℤ) : u (j-l) (b-l) = u j b := by
        simpa using (hu (j-l) (b-l)).symm
      have yz' : y (j-l) (c-l) < z (j-l) (c-l) := by
        rw [hp y py, hp z pz]; exact yz
      have step := h.tight lt (j-l) (c-l) (d-l) hw (by omega) bd' yz'
      rw [hp y py c, hp y py d] at step
      omega

def Admits (r : ℤ) (A : ℤ → ℤ) (x : Matrix) : Prop :=
  ∀ j, A j ≤ x j r

theorem admissible (h : Meet r l x y z) (hl : 0 ≤ l) {A : ℤ → ℤ}
    (hy : Admits r A y) (hz : Admits r A z) : Admits r A x := by
  intro j
  rw [h j r ⟨le_rfl, by omega⟩]
  exact le_min (hy j) (hz j)

structure Clip (r l : ℤ) (K : Matrix) (x u : Matrix) : Prop where
  upper : ∀ j c b, Window r l c → u j c ≤ x b c + K j b
  hit : ∀ j c, Window r l c → ∃ b, u j c = x b c + K j b

theorem clipMeet {K : Matrix} (h : Meet r l x y z)
    (cx : Clip r l K x x') (cy : Clip r l K y y') (cz : Clip r l K z z') :
    Meet r l x' y' z' := by
  intro j c hc
  obtain ⟨b, hb⟩ := cx.hit j c hc
  obtain ⟨u, hu⟩ := cy.hit j c hc
  obtain ⟨v, hv⟩ := cz.hit j c hc
  have hi := h b c hc
  have hiu := h u c hc
  have hiv := h v c hc
  have yu := cy.upper j c b hc
  have zu := cz.upper j c b hc
  have xu := cx.upper j c u hc
  have xv := cx.upper j c v hc
  omega

theorem clipTight {K : Matrix} (h : Tight r f l y z)
    (cy : Clip r l K y y') (cz : Clip r l K z z')
    (sy : Slope y') (sz : Slope z') (endpt : ∀ j, y' j (r+l) = z' j (r+l)) :
    Tight r f l y' z' := by
  intro j c d hc hd bd yz
  obtain ⟨b, hb⟩ := cy.hit j c hc
  have zu := cz.upper j c b hc
  have old : y b c < z b c := by omega
  have sat (t : ℤ) (ht : c ≤ t) (ht' : t ≤ d) (hw : Window r l t) :
      y' j c = y' j t + (t - c) := by
    have bd' : Bound f l c t := by unfold Bound at bd ⊢; omega
    have hi := h b c t hc ht bd' old
    have up := cy.upper j t b hw
    have lo := (sy j c t ht).2
    omega
  by_cases hm : d ≤ r+l
  · exact sat d hd le_rfl ⟨le_trans hc.1 hd, hm⟩
  · have hs := sat (r+l) hc.2 (by omega) ⟨le_trans hc.1 hc.2, le_rfl⟩
    have hz := (sz j c (r+l) hc.2).2
    have he := endpt j
    omega

theorem State.mark {K : Matrix} (h : State r f n l x y z)
    (cx : Clip r l K x x') (cy : Clip r l K y y') (cz : Clip r l K z z')
    (sy : Slope y') (sz : Slope z') (endpt : ∀ j, y' j (r+l) = z' j (r+l)) :
    State r f n l x' y' z' :=
  ⟨clipMeet h.meet cx cy cz, fun lt => clipTight (h.tight lt) cy cz sy sz endpt⟩

def bubble (r l : ℤ) (x : Matrix) (j c : ℤ) : ℤ :=
  min (x j (c-1)) (x j (r+l) + (r+l-c))

structure Scan (r l a : ℤ) (x x' : Matrix) : Prop where
  stop : ∀ j c, Window r l c → c ≤ a → x' j c = x j c
  move : ∀ j c, Window r l c → a < c → x' j c = bubble r l x j c
  periodicStop : ∀ j, x' j (a+l) = x j (a+l)

theorem Scan.rise (u : Scan r l a x x') (sx : Slope x)
    (j c : ℤ) (hc : Window r l c) : x j c ≤ x' j c := by
  by_cases ha : c ≤ a
  · exact le_of_eq (u.stop j c hc ha).symm
  · rw [u.move j c hc (by omega)]
    exact le_min (sx j (c-1) c (by omega)).1 (sx j c (r+l) hc.2).2

def DescTail (w : Matrix) (l : ℤ) : Prop :=
  ∀ j c d, 2 ≤ c → c ≤ d → d ≤ l → w j c < w j (c-1) →
    w j c = w j d + (d-c)

theorem first (he : 1 ≤ e) (_hen : e ≤ n) (hn : n < l)
    (sw : Slope w) (tail : DescTail w l)
    (sy : Scan 1 l e w y) (sz : Scan 1 l 1 w z) :
    State 1 e n l y y z := by
  constructor
  · intro j c hc
    by_cases hu : c ≤ e
    · rw [sy.stop j c hc hu]
      exact (min_eq_left (sz.rise sw j c hc)).symm
    · rw [sy.move j c hc (by omega), sz.move j c hc (by omega), min_self]
  · intro _ j c d hc hd bd yz
    by_cases hu : c ≤ e
    · have lo : 1 < c := by
        by_contra hh
        rw [sy.stop j c hc hu, sz.stop j c hc (by omega)] at yz
        omega
      rw [sy.stop j c hc hu, sz.move j c hc lo] at yz
      have de : d ≤ e := by unfold Bound at bd; omega
      have wd : Window 1 l d := by unfold Window; omega
      rw [sy.stop j c hc hu, sy.stop j d wd de]
      exact tail j c d (by omega) hd (by omega) (lt_of_lt_of_le yz (min_le_left _ _))
    · rw [sy.move j c hc (by omega), sz.move j c hc (by omega)] at yz
      exact False.elim ((lt_irrefl _) yz)

def Stage (r f e n a : ℤ) : Prop :=
  (f = e ∧ (e < a ∨ e = n)) ∨ (f = r-1 ∧ a = e)

theorem scanMeet (h : State r f n l x y z)
    (he : r ≤ e) (hea : e ≤ a) (han : a ≤ n) (_hn : n < l)
    (hs : Stage r f e n a)
    (sy : Slope y) (sy' : Slope y')
    (xx : Scan r l a x x') (yy : Scan r l e y y') (zz : Scan r l a z z') :
    Meet r l x' y' z' := by
  intro j c hc
  have hi := h.meet j c hc
  by_cases hu : c ≤ a
  · rw [xx.stop j c hc hu, zz.stop j c hc hu, hi]
    by_cases lo : c ≤ e
    · rw [yy.stop j c hc lo]
    have up := yy.rise sy j c hc
    by_cases yz : y j c < z j c
    · have sf : f = e := by unfold Stage at hs; omega
      have hd : c ≤ e+l := by have := hc.2; omega
      have sat := h.tight (by omega) j c (e+l) hc hd (by unfold Bound; omega) yz
      have stop := yy.periodicStop j
      have cap := (sy' j c (e+l) hd).2
      omega
    · omega
  · rw [xx.move j c hc (by omega), yy.move j c hc (by omega), zz.move j c hc (by omega)]
    have hw : Window r l (c-1) := by unfold Window at hc ⊢; omega
    have endw : Window r l (r+l) := ⟨le_trans hc.1 hc.2, le_rfl⟩
    unfold bubble
    rw [h.meet j (c-1) hw, h.meet j (r+l) endw]
    omega

theorem forcedCap (h : Tight r f l y z)
    (hr : 1 ≤ r) (he : r ≤ e) (hea : e ≤ a) (_han : a ≤ n) (hn : n < l)
    (en : e < n) (hs : Stage r f e n a)
    (sy : Slope y) (yy : Scan r l e y y') (zz : Scan r l a z z')
    (j c : ℤ) (hc : Window r l c) (ac : a < c) (yz : y' j c < z' j c) :
    y' j c = y j (e+l) + (e+l-c) := by
  have hw : Window r l (c-1) := by unfold Window at hc ⊢; omega
  have endw : Window r l (r+l) := ⟨le_trans hc.1 hc.2, le_rfl⟩
  have u := yy.move j c hc (by omega)
  have v := zz.move j c hc ac
  unfold bubble at u v
  have cap : y' j c = y j (r+l) + (r+l-c) := by
    by_contra bad
    have pred : y j (c-1) < z j (c-1) := by omega
    have strict : y j (c-1) < y j (r+l) + (r+l-c) := by omega
    have le := hw.2
    rcases hs with ⟨fe, ea⟩ | ⟨fe, ae⟩
    · have prev := h j (c-1) (e+l) hw (by omega) (by unfold Bound; omega) pred
      have bound := (sy j (r+l) (e+l) (by omega)).2
      omega
    · have lc := hc.2
      have prev := h j (c-1) (f+l) hw (by omega) (by unfold Bound; omega) pred
      have bound := (sy j (f+l) (r+l) (by omega)).1
      omega
  have corner : y j (r+l) < z j (r+l) := by omega
  have jump := h j (r+l) (e+l) endw (by omega) (by unfold Bound; unfold Stage at hs; omega) corner
  omega

theorem scanTight (h : Tight r f l y z)
    (hr : 1 ≤ r) (he : r ≤ e) (hea : e ≤ a) (han : a ≤ n) (hn : n < l)
    (en : e < n) (hs : Stage r f e n a)
    (sy : Slope y) (sy' : Slope y') (yy : Scan r l e y y') (zz : Scan r l a z z') :
    Tight r e l y' z' := by
  intro j c d hc hd bd yz
  by_cases lo : c ≤ e
  · have de : d ≤ e := by unfold Bound at bd; omega
    have wd : Window r l d := ⟨le_trans hc.1 hd, by omega⟩
    rw [yy.stop j c hc lo, zz.stop j c hc (by omega)] at yz
    rw [yy.stop j c hc lo, yy.stop j d wd de]
    exact h j c d hc hd (by have := hc.1; unfold Bound; unfold Stage at hs; omega) yz
  have le := hc.2
  have endd : d ≤ e+l := by unfold Bound at bd; omega
  have sat : y' j c = y j (e+l) + (e+l-c) := by
    by_cases mid : c ≤ a
    · have same : f = e := by unfold Stage at hs; omega
      rw [zz.stop j c hc mid] at yz
      have up := yy.rise sy j c hc
      have old := h j c (e+l) hc (by omega) (by unfold Bound; omega) (lt_of_le_of_lt up yz)
      have bound := (sy' j c (e+l) (by omega)).2
      have stop := yy.periodicStop j
      omega
    · exact forcedCap h hr he hea han hn en hs sy yy zz j c hc (by omega) yz
  have stop := yy.periodicStop j
  have slope := (sy' j c d hd).2
  have slope' := (sy' j d (e+l) endd).2
  omega

theorem State.stage (h : State r f n l x y z)
    (hr : 1 ≤ r) (he : r ≤ e) (hea : e ≤ a) (han : a ≤ n) (hn : n < l)
    (hs : Stage r f e n a)
    (sy : Slope y) (sy' : Slope y')
    (xx : Scan r l a x x') (yy : Scan r l e y y') (zz : Scan r l a z z')
    (px : Period l x') (py : Period l y') (pz : Period l z') :
    State (r+1) e n l x' y' z' := by
  apply State.next _ hr he (le_trans hea han) hn px py pz
  constructor
  · exact scanMeet h he hea han hn hs sy sy' xx yy zz
  · intro en
    have fn : f < n := by unfold Stage at hs; omega
    exact scanTight (h.tight fn) hr he hea han hn en hs sy sy' yy zz
end Superatom
