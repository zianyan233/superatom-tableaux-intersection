import BMP.W85.U22


namespace Superatom.Bins
open Superatom.Layers (View Multiple diff)
variable {n i j k d t w m s : ℕ} {A B C D E G H : Board} {F : View}

noncomputable def actualLeft (n k N j : ℕ) (A : Board) : Board := by
  classical
  exact if h : ∃ B C, Cutting n j (k*N-j) (inflate N A) B C then h.choose else []

noncomputable def actualCount (n k j : ℕ) (A : Board) : View :=
  fun N u => (tally j (array (actualLeft n k N.toNat u.toNat A)):ℤ)

theorem actual_measures (n k j : ℕ) (A : Board) :
    Measures n k A j (actualCount n k j A) := by
  intro N u w B C eq cut
  have e : k*N-u=w := by omega
  have h : ∃ B C, Cutting n u (k*N-u) (inflate N A) B C := by
    rw [e]
    exact ⟨_,_,cut⟩
  obtain ⟨Y,z⟩ := h.choose_spec
  have old : Cutting n u (k*N-u) (inflate N A) B C := by rw [e]; exact cut
  have same := (z.unique old).1
  simp only [actualCount,Int.toNat_natCast,actualLeft,dif_pos h,same]

theorem inflated_tally (N j : ℕ) (A : Board) :
    tally j (array (inflate N A))=tally j (array A)*N := by
  induction A with
  | nil => simp [inflate,array,tally]
  | cons v A ih =>
    change times N v j + tally j (array (inflate N A)) = (v j+tally j (array A))*N
    simp only [ih,Nat.add_mul,times]

theorem Measures.exact_slot (p : Measures n k A j F) (hn : 2≤n)
    (u : uniform n k A) (f : bounded n A) (l : A.length<n) (hj : j<n) :
    Triangle.Slot k A.length (fun N i => F N i) := by
  constructor
  · intro N i m _ hi _
    have e : i+(k*N-i)=k*N := by omega
    obtain ⟨B,C,c⟩ := split_at hn u e
    have z := c.dilateBy m
    rw [inflate_twice] at z
    have h : i*m+(k*N-i)*m=k*(N*m) := by rw [←Nat.add_mul,e,Nat.mul_assoc]
    rw [p h z,p e c,inflated_tally,Int.natCast_mul]
  intro N i hi
  have q := p.boundedSlope hn u f l hj N i hi
  rw [Int.natCast_succ]
  exact q

theorem Measures.interval_count (p : Measures n k A j F) (hn : 2≤n)
    (u : uniform n k A) (f : bounded n A) (l : A.length<n)
    (c : i+1+w=k*d) (v : Cutting n (i+1) w (inflate d A) B C)
    (r : Cutting n i 1 B D E) (em : t+s=m)
    (q : Cutting n t s (inflate m E) G H) :
    F (d*m:ℕ) (i*m+t:ℕ)=F (d*m:ℕ) (i*m:ℕ)+(tally j (array G):ℤ) := by
  have big := v.dilateBy m
  rw [inflate_twice,Nat.add_mul,Nat.one_mul] at big
  have sub := r.dilateBy m
  rw [Nat.one_mul] at sub
  have e : i*m+m+w*m=k*(d*m) := by
    rw [←Nat.mul_assoc,←c,Nat.add_mul,Nat.add_mul,Nat.one_mul]
  have lo := p.subleft hn u f l e big sub
  have sz : i*m+m=i*m+t+s := by omega
  have old := sub.base
  rw [sz] at old
  obtain ⟨L,U,y⟩ := Cutting.exists (t:=i*m+t) (w:=s) hn old
  obtain ⟨V,W,x⟩ := Cutting.exists (t:=i*m) (w:=t) hn y.first
  have sub' : Cutting n (i*m) (t+s) (inflate m B) (inflate m D) (inflate m E) :=
    by rw [em];exact sub
  have m₁ := v.sizeL
  rw [inflate_length] at m₁
  have e₁ : (inflate m B).length<n := by rw [inflate_length,m₁];exact l
  have bnd := ((v.support (f.inflate d)).1).inflate m
  obtain ⟨eq,gt,_⟩ := y.associate x sub' q hn e₁ bnd
  have z := x.tally j
  rw [eq,gt] at z
  rw [sz] at big e
  have hi := p.subleft hn u f l e big y
  rw [hi,lo,z,Int.natCast_add]

theorem Measures.fareyPrefix_of (p : Measures n k A j F) (interp : Triangle.RefinementRule) (hn : 2≤n)
    (u : uniform n k A) (f : bounded n A) (l : A.length<n)
    (hj : j<n) (hm : 0<m) (g : Multiple A.length d) (c : i+1+w=k*d) (v : Cutting n (i+1) w (inflate d A) B C)
    (r : Cutting n i 1 B D E) (em : t+s=m)
    (q : Cutting n t s (inflate m E) G H) :
    tally j (array G)=t*tally j (array E) := by
  have countEq := p.interval_count hn u f l c v r em q
  have a : F (d*m:ℕ) (i*m+t:ℕ)=F (d*m:ℕ) (i*m:ℕ)+(t:ℤ)*(F d (i+1:ℕ)-F d i) :=
    interp (p.exact_slot hn u f l hj) g.2 g.1 (by omega : i<k*d) hm (by omega : t≤m)
  have delta := p.step hn u f l c v r
  rw [diff,←Int.natCast_succ] at delta
  rw [countEq,delta,←Int.natCast_mul] at a
  omega

theorem sub_is_literal_of (interp : Triangle.RefinementRule) (hn : 2≤n) (hj : j<n) (u : uniform n k A)
    (f : bounded n A) (l : A.length<n) (grid : Multiple A.length d)
    (c : t+1+w=k*d) (v : Cutting n (t+1) w (inflate d A) B C)
    (q : Cutting n t 1 B D E) (hm : 0<m) :
    Literal n m j (tally j (array E)) (inflate m E) := by
  intro a b X Y e z
  exact Measures.fareyPrefix_of (@actual_measures n k j A) interp hn u f l hj hm grid c v q e z

theorem literal_rule_of (interp : Triangle.RefinementRule) : LiteralRule := by
  intro n j k d t w m A B C D E hn hj u f l grid c v q hm a b X Y e z
  exact sub_is_literal_of interp hn hj u f l grid c v q hm e z
end Superatom.Bins
