import BMP.W85.U07

namespace Superatom
variable {x y u v : Matrix} {r l j k b c d : ℤ}

def bar (r l : ℤ) (v : Matrix) : Matrix := fun j b =>
  max (v j r-v b r) (v j (r+l)-v b (r+l))

theorem bar_monge (hv : Sheet l v) (hl : 0 < l) (r : ℤ)
    (jk : j ≤ k) (bd : b ≤ d) :
    bar r l v j b + bar r l v k d ≤ bar r l v j d + bar r l v k b := by
  have a := hv.monge r (r+l) (by omega) j k jk
  have e := hv.monge r (r+l) (by omega) b d bd
  unfold bar
  omega

theorem bar_rise (hv : Sheet l v) (r l' b : ℤ) (jk : j ≤ k) :
    bar r l' v j b ≤ bar r l' v k b ∧
    bar r l' v k b ≤ bar r l' v j b + (k-j) := by
  have a := hv.rise r j k jk
  have d := hv.rise (r+l') j k jk
  unfold bar
  omega

noncomputable def infCost (f : ℤ → ℤ) : ℤ := by
  classical
  exact if h : ∃ m, (∃ b, f b = m) ∧ ∀ b, m ≤ f b then h.choose else 0

theorem infCost_spec (f : ℤ → ℤ) (lower : ∃ b, ∀ j, b ≤ f j) :
    (∃ b, f b = infCost f) ∧ ∀ b, infCost f ≤ f b := by
  obtain ⟨a,ha⟩ := lower
  obtain ⟨m,hm,hm'⟩ := Int.exists_least_of_bdd (P := fun z => ∃ b, f b=z)
    ⟨a,fun z hz => by obtain ⟨b,rfl⟩ := hz; exact ha b⟩
    ⟨f 0,0,rfl⟩
  have h : ∃ m, (∃ b, f b = m) ∧ ∀ b, m ≤ f b :=
    ⟨m,hm,fun b => hm' _ ⟨b,rfl⟩⟩
  unfold infCost
  rw [dif_pos h]
  exact h.choose_spec

noncomputable def border (r l : ℤ) (v x : Matrix) : Matrix := fun j c =>
  infCost (fun t => x t c + bar r l v j t)

theorem border_lower (hx : Sheet l x) (hv : Sheet l v)
    (ok : Admits r (fun j => v j r) x) (hc : Window r l c) (j b : ℤ) :
    v j (r+l) ≤ x b c + bar r l v j b ∧
    v j r-(c-r) ≤ x b c + bar r l v j b := by
  have t := hx.slope b r c hc.1
  have s : v b r ≤ x b r := ok b
  
  have q : v b (r+l) ≤ x b (r+l) := by
    have a := hx.per (b-l) r
    have e := hv.per (b-l) r
    rw [Int.sub_add_cancel] at a e
    rw [a,e]
    exact ok _
  have bnd := (hx.slope b c (r+l) hc.2).1
  unfold bar
  omega

theorem border_clip (hx : Sheet l x) (hv : Sheet l v)
    (ok : Admits r (fun j => v j r) x) :
    Clip r l (bar r l v) x (border r l v x) := by
  have a (j c : ℤ) (hc : Window r l c) :=
    infCost_spec (fun b => x b c + bar r l v j b)
      ⟨v j (r+l),fun b => (border_lower hx hv ok hc j b).1⟩
  constructor
  · exact fun j c b hc => (a j c hc).2 b
  · intro j c hc
    obtain ⟨b,h⟩ := (a j c hc).1
    exact ⟨b,h.symm⟩

theorem Clip.monotone (cl : Clip r l (bar r l v) x u)
    (hx : Sheet l x) (hv : Sheet l v) (hl : 0 < l)
    (lo : r ≤ c) (cd : c ≤ d) (hi : d ≤ r+l) : Monge u c d := by
  intro j k jk
  have wc : Window r l c := ⟨lo,le_trans cd hi⟩
  have wd : Window r l d := ⟨le_trans lo cd,hi⟩
  obtain ⟨b,hb⟩ := cl.hit k c wc
  obtain ⟨t,ht⟩ := cl.hit j d wd
  rcases le_total b t with h|h
  · have up := bar_monge hv hl r jk h
    have L := cl.upper j c b wc
    have R := cl.upper k d t wd
    omega
  · have up := hx.monge c d cd t b h
    have L := cl.upper j c t wc
    have R := cl.upper k d b wd
    omega

theorem Clip.bounds (cl : Clip r l (bar r l v) x u)
    (hx : Sheet l x) (hv : Sheet l v) (ok : Admits r (fun j => v j r) x)
    (hc : Window r l c) (j : ℤ) :
    v j (r+l) ≤ u j c ∧ v j r-(c-r) ≤ u j c ∧ u j c ≤ x j c ∧
    u j c ≤ v j r ∧ u j c ≤ v j (r+l)+(r+l-c) := by
  obtain ⟨t,ht⟩ := cl.hit j c hc
  have lower := border_lower hx hv ok hc j t
  have mid : u j c ≤ x j c := by simpa [bar] using cl.upper j c j hc
  have ll := le_trans hc.1 hc.2
  have left : u j c ≤ v j r := by
    obtain ⟨a,ha⟩ := (hx.ends c).1
    obtain ⟨b,hb⟩ := (hv.ends r).1
    let m := min a (min b j)
    have le : m ≤ j := by unfold m; omega
    have z := hv.monge r (r+l) ll m j le
    have s := cl.upper j c m hc
    have e := ha m (by unfold m; omega)
    have f := hb m (by unfold m; omega)
    unfold bar at s
    omega
  have right : u j c ≤ v j (r+l)+(r+l-c) := by
    obtain ⟨a,ha⟩ := (hx.ends c).2
    obtain ⟨b,hb⟩ := (hv.ends (r+l)).2
    let m := max a (max b j)
    have le : j ≤ m := by unfold m; omega
    have z := hv.monge r (r+l) ll j m le
    have s := cl.upper j c m hc
    have e := ha m (by unfold m; omega)
    have f := hb m (by unfold m; omega)
    unfold bar at s
    omega
  omega

theorem Clip.strip (cl : Clip r l (bar r l v) x u)
    (hx : Sheet l x) (hv : Sheet l v) (hl : 0 < l)
    (ok : Admits r (fun j => v j r) x) : Strip r l u := by
  constructor
  · intro j
    have a := cl.bounds hx hv ok (c:=r) ⟨le_rfl,by omega⟩ j
    have b := cl.bounds hx hv ok (c:=r+l) ⟨by omega,le_rfl⟩ (j+l)
    have e := hv.per j r
    omega
  · intro j c d lo cd hi
    have wc : Window r l c := ⟨lo,le_trans cd hi⟩
    have wd : Window r l d := ⟨le_trans lo cd,hi⟩
    obtain ⟨b,hb⟩ := cl.hit j c wc
    obtain ⟨t,ht⟩ := cl.hit j d wd
    have a := cl.upper j d b wd
    have e := cl.upper j c t wc
    have L := hx.slope b c d cd
    have R := hx.slope t c d cd
    omega
  · intro c hc j k jk
    obtain ⟨b,hb⟩ := cl.hit j c hc
    obtain ⟨t,ht⟩ := cl.hit k c hc
    have a := cl.upper k c b hc
    have e := cl.upper j c t hc
    have L := bar_rise hv r l b jk
    have R := bar_rise hv r l t jk
    omega
  · exact fun _ _ => cl.monotone hx hv hl
  · intro c hc
    obtain ⟨a,ha⟩ := (hx.ends c).1
    obtain ⟨b,hb⟩ := (hv.ends (r+l)).1
    obtain ⟨t,ht⟩ := (hx.ends c).2
    obtain ⟨m,hm⟩ := (hv.ends r).2
    constructor
    · refine ⟨min a b,fun j hj => ?_⟩
      have L := ha j (by omega)
      have R := hb j (by omega)
      have up := cl.bounds hx hv ok hc j
      omega
    · refine ⟨max t m,fun j hj => ?_⟩
      have L := ht j (by omega)
      have R := hm j (by omega)
      have up := cl.bounds hx hv ok hc j
      omega

structure Lower (r l : ℤ) (v x y : Matrix) : Prop where
  good : Sheet l y
  below : Below y x
  column : ∀ j, y j r = v j r

theorem Lower.can (lo : Lower r l v x y) : Admits r (fun j => v j r) x :=
  fun j => by change v j r ≤ x j r; rw [← lo.column j]; exact lo.below j r

theorem Lower.maximal (lo : Lower r l v x y)
    (hv : Sheet l v) (hu : Sheet l u) (hl : 0 < l) (cl : Clip r l (bar r l v) x u) :
    Below y u := by
  apply periodicBelow lo.good.per hu.per hl (r:=r)
  intro j c hc
  obtain ⟨b,hb⟩ := cl.hit j c hc
  have q := lo.below b c
  have right (i : ℤ) : y i (r+l)=v i (r+l) := by
    have y0 := lo.good.per (i-l) r
    have v0 := hv.per (i-l) r
    rw [Int.sub_add_cancel] at y0 v0
    rw [y0,v0,lo.column]
  rw [hb]
  unfold bar
  rcases le_total b j with h|h
  · have m := lo.good.monge r c hc.1 b j h
    rw [lo.column,lo.column] at m
    omega
  · have m := lo.good.monge c (r+l) hc.2 j b h
    rw [right,right] at m
    omega

theorem makeClip (hl : 0 < l) (hx : Sheet l x) (hv : Sheet l v)
    (ok : Admits r (fun j => v j r) x) :
    ∃ u, Lower r l v x u ∧ Clip r l (bar r l v) x u := by
  have cl := border_clip hx hv ok
  have s := cl.strip hx hv hl ok
  let u := sew r l (border r l v x)
  have hu : Sheet l u := s.complete hl
  have q : Clip r l (bar r l v) x u := by
    constructor
    · intro j c b hc
      exact (s.chart hl j c hc).trans_le (cl.upper j c b hc)
    · intro j c hc
      obtain ⟨b,hb⟩ := cl.hit j c hc
      exact ⟨b,(s.chart hl j c hc).trans hb⟩
  refine ⟨u,⟨hu,?_,?_⟩,q⟩
  · apply periodicBelow hu.per hx.per hl (r:=r)
    exact fun j c hc => (q.bounds hx hv ok hc j).2.2.1
  · intro j
    have a := q.bounds hx hv ok (c:=r) ⟨le_rfl,by omega⟩ j
    omega

theorem Clip.desc {K : Matrix} (cl : Clip 1 l K x u)
    (hu : Sheet l u) (hx : DescTail x l) : DescTail u l := by
  intro j c d lo cd hi drop
  have wc : Window 1 l c := ⟨by omega,by omega⟩
  obtain ⟨b,hb⟩ := cl.hit j c wc
  have upper := cl.upper j (c-1) b ⟨by omega,by omega⟩
  have old := hx b c d lo cd hi (by omega)
  have new := cl.upper j d b ⟨by omega,by omega⟩
  have slope := hu.slope j c d cd
  omega
end Superatom
