import BMP.W85.U10

namespace Superatom
variable {x y z u v a b : Matrix} {r l f n : ℤ} {ds : List Matrix}

def Reads (r l : ℤ) : List Matrix → Matrix → Matrix → Prop
  | [], p, q => p = q
  | d::rest, p, q => Sheet l d ∧ ∃ t, Lower r l d p t ∧ Reads r l rest t q

theorem Reads.endSheet (h : Reads r l ds x u) (hx : Sheet l x) : Sheet l u := by
  induction ds generalizing x with
  | nil =>
    change x=u at h
    exact h ▸ hx
  | cons d rest ih =>
    obtain ⟨_,t,lo,tail⟩ := h
    exact ih tail lo.good

theorem Reads.weaken (h : Reads r l ds x u) (le : Below x y) :
    ∃ v, Reads r l ds y v ∧ Below u v := by
  cases ds with
  | nil =>
    change x=u at h
    subst u
    exact ⟨y,show y=y from rfl,le⟩
  | cons d rest =>
    obtain ⟨hd,t,lo,tail⟩ := h
    exact ⟨u,⟨hd,t,⟨lo.good,lo.below.trans le,lo.column⟩,tail⟩,Below.self u⟩

theorem Lower.raise (t : Lower r l a x u) (le : Below x y) : Lower r l a y u :=
  ⟨t.good,t.below.trans le,t.column⟩

theorem Reads.commonFirst (hl : 0 < l) (hx : Sheet l x) (ht : DescTail x l)
    (ha : Reads 1 l ds a u) (hb : Reads 1 l ds b v)
    (ax : Below a x) (bx : Below b x) :
    ∃ w, Reads 1 l ds x w ∧ Sheet l w ∧ DescTail w l ∧ Below u w ∧ Below v w := by
  induction ds generalizing x a b with
  | nil =>
    change a=u at ha
    change b=v at hb
    subst u
    subst v
    exact ⟨x,show x=x from rfl,hx,ht,ax,bx⟩
  | cons d rest ih =>
    obtain ⟨hd,p,hp,pp⟩ := ha
    obtain ⟨_,q,hq,qq⟩ := hb
    obtain ⟨t,lo,cl⟩ := makeClip hl hx hd (hp.raise ax).can
    have p' := (hp.raise ax).maximal hd lo.good hl cl
    have q' := (hq.raise bx).maximal hd lo.good hl cl
    obtain ⟨w,hw,rr⟩ := ih lo.good (cl.desc lo.good ht) pp qq p' q'
    exact ⟨w,⟨hd,t,lo,hw⟩,rr⟩

theorem Reads.joint (hl : 0 < l) (s : State r f n l x y z)
    (hx : Sheet l x) (hy : Sheet l y) (hz : Sheet l z)
    (ha : Reads r l ds a u) (hb : Reads r l ds b v)
    (ay : Below a y) (bz : Below b z) :
    ∃ t m w, Reads r l ds x t ∧ Sheet l t ∧ Sheet l m ∧ Sheet l w ∧
      State r f n l t m w ∧ Below u m ∧ Below v w := by
  induction ds generalizing x y z a b with
  | nil =>
    change a=u at ha
    change b=v at hb
    subst u
    subst v
    exact ⟨x,y,z,show x=x from rfl,hx,hy,hz,s,ay,bz⟩
  | cons d rest ih =>
    obtain ⟨hd,p,hp,pp⟩ := ha
    obtain ⟨_,q,hq,qq⟩ := hb
    have ap := hp.raise ay
    have bq := hq.raise bz
    have ok := admissible s.meet (le_of_lt hl) ap.can bq.can
    obtain ⟨t,ltx,cx⟩ := makeClip hl hx hd ok
    obtain ⟨m,lmy,cy⟩ := makeClip hl hy hd ap.can
    obtain ⟨w,lwz,cz⟩ := makeClip hl hz hd bq.can
    have same (j : ℤ) : m j (r+l)=w j (r+l) := by
      have L := lmy.good.per (j-l) r
      have R := lwz.good.per (j-l) r
      rw [Int.sub_add_cancel] at L R
      rw [L,R,lmy.column,lwz.column]
    have new := s.mark cx cy cz lmy.good.slope lwz.good.slope same
    obtain ⟨t',m',w',ht',others⟩ := ih new ltx.good lmy.good lwz.good pp qq
      (ap.maximal hd lmy.good hl cy) (bq.maximal hd lwz.good hl cz)
    exact ⟨t',m',w',⟨hd,t,ltx,ht'⟩,others⟩
end Superatom
