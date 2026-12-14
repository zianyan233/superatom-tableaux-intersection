import BMP.W85.U22B

namespace Superatom.Bins
open Superatom.Layers (join)
variable {n k r s t w : ℕ} {A B C : Board}

theorem cut_summit (hn : 2≤n) (hr : r<n) (t w : ℕ) :
    Cutting n t w (summit (t+w) 0 r) (summit t 0 r) (summit w 0 r) := by
  refine ⟨summit_uniform _ (by omega),summit_uniform _ (by omega),summit_uniform _ (by omega),
    by rw [summit_length,summit_length],by rw [summit_length,summit_length],?_⟩
  rw [summit_length]
  exact summit_wires (Nat.lt_of_lt_of_le (by decide : 0<2) hn) hr t w
end Superatom.Bins

namespace Superatom.Bins
variable {n k a b c r : ℕ} {R S : Link} {x y : Wire} {A B C D E F H J U : Board}

theorem Walk.concur (w : Walk n (station k 0) A B) (hn : 2≤n)
    (p : Forwards n R) (q : Forwards n S)
    (pr : ∀ {t x y}, R t x → R t y → x=y)
    (qr : ∀ {t x y}, S t x → S t y → x=y)
    (px : R (framed k A) x) (qy : S (framed k A) y)
    (top : ∃ v, R (framed k B) v ∧ S (framed k B) v) : x=y := by
  induction w generalizing x y with
  | done =>
    obtain ⟨v,u,t⟩ := top
    exact (pr px u).trans (qr qy t).symm
  | @front _ _ _ i hi l u _ ih =>
    have move := Hit.move (k:=k) (i:=i) ⟨l,u⟩
    obtain ⟨x',rx,m⟩ := p.goes hi px move
    obtain ⟨y',sy,z⟩ := q.goes hi qy move
    have e := ih rx sy top
    rw [e] at m
    exact m.inverse z hn hi

def leftCircuit (n a b c r : ℕ) :=
  followed (wiring n (a+b) c r) (side (wiring n a b r) (copyWire (r+1)))

def rightCircuit (n a b c r : ℕ) :=
  followed (wiring n a (b+c) r) (side (copyWire (r+1)) (wiring n b c r))

def tripleFrame (a b c : ℕ) (B C D : Board) :=
  framed a B++(framed b C++framed c D)

theorem left_run (p : Cutting n (a+b) c A E D) (q : Cutting n a b E B C) :
    leftCircuit n a b c A.length (framed (a+b+c) A) (tripleFrame a b c B C D) := by
  have t := q.runs
  rw [p.sizeL] at t
  exact ⟨_,p.runs,⟨_,_,framed c D,framed c D,rfl,by rw [tripleFrame,List.append_assoc],
    t,⟨by rw [frame_size,p.sizeR],rfl⟩⟩⟩

theorem right_run (p : Cutting n a (b+c) A B F) (q : Cutting n b c F C D) :
    rightCircuit n a b c A.length (framed (a+b+c) A) (tripleFrame a b c B C D) := by
  have t := q.runs
  rw [p.sizeR] at t
  rw [Nat.add_assoc]
  exact ⟨_,p.runs,⟨framed a B,framed a B,_,_,rfl,rfl,
    ⟨by rw [frame_size,p.sizeL],rfl⟩,t⟩⟩

theorem left_fixed (n a b c r : ℕ) : Fixed (leftCircuit n a b c r) (r+1) (2*r+2+(r+1)) := by
  have q := (wiring_fixed n a b r).both (copy_fixed (r+1))
  rw [show r+1+(r+1)=2*r+2 by omega] at q
  exact (wiring_fixed n (a+b) c r).follow q

theorem right_fixed (n a b c r : ℕ) : Fixed (rightCircuit n a b c r) (r+1) (r+1+(2*r+2)) := by
  have q := (copy_fixed (r+1)).both (wiring_fixed n b c r)
  rw [show r+1+(r+1)=2*r+2 by omega] at q
  exact (wiring_fixed n a (b+c) r).follow q

theorem triple_summit (hn : 2≤n) (hr : r<n) (a b c : ℕ) :
    ∃ v, leftCircuit n a b c r (framed (a+b+c) (summit (a+b+c) 0 r)) v ∧
       rightCircuit n a b c r (framed (a+b+c) (summit (a+b+c) 0 r)) v := by
  have x := left_run (cut_summit hn hr (a+b) c) (cut_summit hn hr a b)
  have y := right_run (cut_summit hn hr a (b+c)) (cut_summit hn hr b c)
  rw [summit_length] at x y
  rw [←Nat.add_assoc a b c] at y
  exact ⟨_,x,y⟩

theorem Cutting.associate (p : Cutting n (a+b) c A E D) (q : Cutting n a b E B C)
    (u : Cutting n a (b+c) A H F) (v : Cutting n b c F J U)
    (hn : 2≤n) (hr : A.length<n) (f : bounded n A) : B=H ∧ C=J ∧ D=U := by
  have w := rise_summit hn p.base f hr
  have x : Forwards n (leftCircuit n a b c A.length) :=
    (wiring_forwards hn (a+b) c _).follow
      ((wiring_forwards hn a b _).both (copy_forwards _ _))
  have y : Forwards n (rightCircuit n a b c A.length) :=
    (wiring_forwards hn a (b+c) _).follow
      ((copy_forwards _ _).both (wiring_forwards hn b c _))
  have e := w.concur hn x y (left_fixed n a b c A.length).functor
    (right_fixed n a b c A.length).functor (left_run p q) (right_run u v)
    (triple_summit hn hr a b c)
  unfold tripleFrame at e
  obtain ⟨l,r⟩ := separate e (by rw [frame_size,frame_size,q.sizeL,p.sizeL,u.sizeL])
  obtain ⟨m,t⟩ := separate r (by rw [frame_size,frame_size,q.sizeR,p.sizeL,v.sizeL,u.sizeR])
  exact ⟨framed_injective a l,framed_injective b m,framed_injective c t⟩
end Superatom.Bins

namespace Superatom.Layers

abbrev View := ℤ → ℤ → ℤ

def diff (F : View) (N x : ℤ) := F N (x+1) - F N x

def Width (k r : ℕ) (F : View) : Prop :=
  ∀ N j : ℕ, j<k*N → 0≤diff F N j ∧ diff F N j ≤ (r:ℤ)

def Multiple (r d : ℕ) : Prop :=
  0<d ∧ ∀ v : ℤ, 0 < v → v≤r → v ∣ (d:ℤ)
end Superatom.Layers

namespace Superatom.Bins
open Superatom.Layers (View Width diff)

def times (N : ℕ) (x : Vec) : Vec := fun i => x i*N

def inflate (N : ℕ) (A : Board) : Board := A.map (times N)
variable {n k i j N t w : ℕ} {x : Vec} {A B C D E : Board} {F : View}

theorem times_mass (n N : ℕ) (x : Vec) : mass n (times N x)=mass n x*N := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    exact (congrArg (fun q => q+x n*N) ih).trans (Nat.add_mul (mass n x) (x n) N).symm

theorem inflate_length (N : ℕ) (A : Board) : (inflate N A).length=A.length := List.length_map (times N)

theorem uniform.inflate (u : uniform n k A) (N : ℕ) :
    uniform n (k*N) (Superatom.Bins.inflate N A) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  rw [times_mass,u x hx]

theorem bounded.inflate (u : bounded n A) (N : ℕ) :
    bounded n (Superatom.Bins.inflate N A) := by
  intro a ha j hj
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  rw [times,u x hx j hj,Nat.zero_mul]

def Measures (n k : ℕ) (A : Board) (j : ℕ) (F : View) : Prop :=
  ∀ {N t w B C}, t+w=k*N → Cutting n t w (inflate N A) B C →
    F N t=(tally j (array B):ℤ)

theorem uniform.limit (q : uniform n 1 C) (hj : j<n) :
    tally j (array C)≤C.length := by
  induction C with
  | nil => exact Nat.zero_le _
  | cons a C ih =>
    have h := ih q.rest
    have s := q a (by simp)
    have y := mass_low hj a
    rw [tally_rows,List.length_cons]
    omega

theorem split_at (hn : 2≤n) (u : uniform n k A) (e : t+w=k*N) :
    ∃ B C, Cutting n t w (inflate N A) B C := by
  apply Cutting.exists hn
  rw [e]
  exact u.inflate N

theorem Measures.step (p : Measures n k A j F) (hn : 2≤n)
    (u : uniform n k A) (f : bounded n A) (l : A.length<n)
    (c : i+1+w=k*N) (v : Cutting n (i+1) w (inflate N A) B C)
    (r : Cutting n i 1 B D E) :
    diff F N i=(tally j (array E):ℤ) := by
  obtain ⟨X,Y,h⟩ := split_at (N:=N) (t:=i) (w:=1+w) hn u (by omega)
  obtain ⟨Z,U,b⟩ := Cutting.exists (t:=1) (w:=w) hn h.second
  have e := (v.associate r h b hn (by rw [inflate_length];exact l) (f.inflate N)).1
  have a := p (N:=N) (by omega : i+(1+w)=k*N) h
  rw [←e] at a
  rw [diff,←Int.natCast_succ,p c v,a,r.tally,Int.natCast_add]
  omega

theorem Measures.boundedSlope (p : Measures n k A j F) (hn : 2≤n)
    (u : uniform n k A) (f : bounded n A) (l : A.length<n) (hj : j<n) :
    Width k A.length F := by
  intro N i hi
  let w := k*N-(i+1)
  have e : i+1+w=k*N := by unfold w;omega
  obtain ⟨B,C,h⟩ := split_at hn u e
  obtain ⟨D,E,r⟩ := Cutting.exists (t:=i) (w:=1) hn h.first
  have b := r.second.limit hj
  rw [r.sizeR,h.sizeL,inflate_length] at b
  rw [p.step hn u f l e h r]
  omega
end Superatom.Bins

namespace Superatom.Bins
open Stub

def stretch (m : ℕ) : Stub → Stub
  | row a => row (times m a)
  | bank t => bank (t*m)

def dilate (m : ℕ) (x : Wire) : Wire := x.map (stretch m)

def Expands (m : ℕ) (R S : Link) := ∀ {x y}, R x y → S (dilate m x) (dilate m y)
variable {n k i j m t w r : ℕ} {a b d u v c h : Vec} {A B C : Board}
  {R S P Q : Link}

theorem times_backstep (n m : ℕ) (b : Vec) :
    times m (backstep n b)=backstep n (times m b) := by
  funext i
  simp only [times,backstep]
  split <;> rfl

theorem Bus.times (p : Bus n d a v c u) (m : ℕ) :
    Bus n (times m d) (times m a) (times m v) (times m c) (times m u) := by
  constructor
  · intro i hi
    simpa only [Superatom.Bins.times,Nat.add_mul] using
      congrArg (fun z => z*m) (p.current i hi)
  · exact fun i hi => Nat.mul_le_mul_right m (p.room i hi)
  · intro i hi l
    have e : v i<d i := by
      by_contra no
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul_right m (Nat.le_of_not_lt no))) l
    rw [Superatom.Bins.times,p.full i hi e,Nat.zero_mul]
  · intro i hi
    simpa only [Superatom.Bins.times,Nat.add_mul] using
      congrArg (fun z => z*m) (p.debit i hi)
  · intro i hi
    obtain ⟨e,f⟩ := p.outside i hi
    simp [Superatom.Bins.times,e,f]

theorem Exchange.dilate (p : Exchange n d b v c) (m : ℕ) :
    Exchange n (times m d) (times m b) (times m v) (times m c) := by
  obtain ⟨_,p⟩ := p
  have q := p.times m
  rw [times_backstep] at q
  exact ⟨_,q⟩

theorem Trim.dilate (p : Trim n w a h b) (m : ℕ) :
    Trim n (w*m) (times m a) (times m h) (times m b) := by
  constructor
  · rw [times_mass,p.stock]
  · intro j
    simp only [times,p.sum j,Nat.add_mul]
  · intro i j l hj y
    have q : 0<h i := by
      by_contra no
      have z : h i=0 := by omega
      simp [times,z] at y
    rw [times,p.sorted i j l hj q,Nat.zero_mul]
  · intro i hi
    rw [times,p.tail i hi,Nat.zero_mul]

theorem Expands.follow (p : Expands m R P) (q : Expands m S Q) :
    Expands m (followed R S) (followed P Q) := by
  rintro _ _ ⟨_,a,b⟩
  exact ⟨_,p a,q b⟩

theorem dilate_append (m : ℕ) (x y : Wire) :
    dilate m (x++y)=dilate m x++dilate m y := List.map_append

theorem Expands.both (p : Expands m R P) (q : Expands m S Q) :
    Expands m (side R S) (side P Q) := by
  rintro _ _ ⟨_,_,_,_,rfl,rfl,a,b⟩
  exact ⟨_,_,_,_,dilate_append _ _ _,dilate_append _ _ _,p a,q b⟩

theorem copy_expands (m k : ℕ) : Expands m (copyWire k) (copyWire k) := by
  rintro _ _ ⟨e,rfl⟩
  exact ⟨(List.length_map (stretch m)).trans e,rfl⟩

theorem cross_expands (m n : ℕ) : Expands m (Crossover n) (Crossover n) := by
  intro x y s
  cases s with
  | pair p => exact .pair (p.dilate m)

theorem peel_expands (m n w : ℕ) : Expands m (Peel n w) (Peel n (w*m)) := by
  intro x y s
  cases s with
  | trim p => exact .trim (p.dilate m)

theorem through_expands (m n r : ℕ) : Expands m (throughRow n r) (throughRow n r) := by
  induction r with
  | zero => exact copy_expands m 1
  | succ r ih =>
    exact Expands.follow (Expands.both (copy_expands m 1) ih) (Expands.both (cross_expands m n) (copy_expands m r))

theorem extend_expands (m n w r : ℕ) : Expands m (extendRow n w r) (extendRow n (w*m) r) :=
  Expands.follow (Expands.both (copy_expands m (r+2)) (through_expands m n r))
    (Expands.both (copy_expands m (r+1)) (Expands.both (peel_expands m n w) (copy_expands m r)))

theorem wiring_expands (m n t w r : ℕ) :
    Expands m (wiring n t w r) (wiring n (t*m) (w*m) r) := by
  induction r with
  | zero =>
    intro x y s
    change Divide t w x y at s
    cases s
    simp only [dilate,List.map_cons,List.map_nil,stretch,Nat.add_mul]
    exact Divide.sole
  | succ r ih => exact Expands.follow (Expands.both ih (copy_expands m 1)) (extend_expands m n w r)

theorem frame_dilate (m k : ℕ) (A : Board) :
    dilate m (framed k A)=framed (k*m) (inflate m A) := by
  exact congrArg (List.cons (bank (k*m)))
    ((List.map_map (g:=stretch m) (f:=row) (l:=A)).trans
      (List.map_map (g:=row) (f:=times m) (l:=A)).symm)

theorem inflate_twice (m k : ℕ) (A : Board) :
    inflate m (inflate k A)=inflate (k*m) A := by
  simp only [inflate,List.map_map]
  have e : times m ∘ times k=times (k*m) := by
    funext a i
    exact Nat.mul_assoc _ _ _
  rw [e]

theorem Cutting.dilateBy (p : Cutting n t w A B C) (m : ℕ) :
    Cutting n (t*m) (w*m) (inflate m A) (inflate m B) (inflate m C) := by
  have z := p.base.inflate m
  rw [Nat.add_mul] at z
  have u := wiring_expands m n t w A.length p.runs
  rw [dilate_append,frame_dilate,frame_dilate,frame_dilate,Nat.add_mul] at u
  exact ⟨z,p.first.inflate m,p.second.inflate m,by rw [inflate_length,inflate_length,p.sizeL],
    by rw [inflate_length,inflate_length,p.sizeR],by rw [inflate_length];exact u⟩
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (View)
variable {n k N j i t w s d m : ℕ} {A B C D E G H : Board} {F : View}

theorem Measures.subleft (p : Measures n k A j F) (hn : 2≤n)
    (u : uniform n k A) (f : bounded n A) (l : A.length<n)
    (c : i+t+w=k*N) (v : Cutting n (i+t) w (inflate N A) B C)
    (r : Cutting n i t B D E) :
    F N i=(tally j (array D):ℤ) := by
  obtain ⟨X,Y,h⟩ := split_at (N:=N) (t:=i) (w:=t+w) hn u (by omega)
  obtain ⟨Z,U,b⟩ := Cutting.exists (t:=t) (w:=w) hn h.second
  have e := (v.associate r h b hn (by rw [inflate_length];exact l) (f.inflate N)).1
  rw [e]
  exact p (by omega) h
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Signs reduce join height height_join)

def Literal (n m j x : ℕ) (A : Board) : Prop :=
  ∀ {t w B C}, t+w=m → Cutting n t w A B C → tally j (array B)=t*x

def LiteralRule : Prop := ∀ {n j k d t w m : ℕ} {A B C D E : Board},
    2≤n → j<n → uniform n k A → bounded n A → A.length<n →
    Superatom.Layers.Multiple A.length d → t+1+w=k*d → Cutting n (t+1) w (inflate d A) B C →
    Cutting n t 1 B D E → 0<m → Literal n m j (tally j (array E)) (inflate m E)
end Superatom.Bins
