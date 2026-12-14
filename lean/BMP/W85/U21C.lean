import BMP.W85.U21B

namespace Superatom.Bins
open Superatom.Layers (Signs join)
variable {n i : ℕ} {a b d v c e f z y : Vec}

def rowPair (n i : ℕ) (a : Vec) : Signs := (a i,a (prev n i))

theorem Exchange.signs (s : Exchange n d b v c) (hi : i<n) :
    join (rowPair n i d) (rowPair n i b)=join (rowPair n i v) (rowPair n i c) := by
  have x := s.balance i
  have y := s.balance (prev n i)
  obtain ⟨u,h⟩ := s
  have l := h.lower (pv hi)
  rw [backstep_prev hi] at l
  have q := h.room _ hi
  have r := h.room _ (pv hi)
  by_cases z : v i<d i
  · have k := h.complete (pv hi) (by rw [np hi]; exact z)
    rw [backstep_prev hi] at k
    apply Prod.ext <;> simp only [rowPair,join] <;> omega
  apply Prod.ext <;> simp only [rowPair,join] <;> omega

theorem Exchange.eps_eq (s : Exchange n d b v c) (hi : i<n) :
    eps n i [d,b]=eps n i [v,c] := by
  simpa [eps,rowPair,join] using congrArg Prod.fst (s.signs hi)

theorem backstep_transfer (hn : 2≤n) (hi : i<n) (p : 0<b i) :
    backstep n (transfer n i b)=transfer n (prev n i) (backstep n b) := by
  have c : 0<backstep n b (prev n i) := by rw [backstep_prev hi]; exact p
  funext j
  by_cases hj : j<n
  · have x := tx hn hi p (nxt n j)
    rw [next_dot hi hj,next_dot (pv hi) hj] at x
    have y := tx hn (pv hi) c j
    rw [backstep_in hj] at y
    rw [backstep_in hj]
    omega
  simp only [backstep,if_neg hj,tx_far hi (by omega : n≤j),
    tx_far (pv hi) (by omega : n≤j)]

theorem Up.single (s : Up n i [a] [e]) : 0<a i ∧ e=transfer n i a := by
  rcases s.inspect with h|h
  · exact ⟨h.2.1,h.2.2.1⟩
  cases h.2.1

theorem Up.two (s : Up n i [d,b] [e,f]) :
    (b i≤d (prev n i) ∧ 0<d i ∧ e=transfer n i d ∧ f=b) ∨
    (d (prev n i)<b i ∧ e=d ∧ f=transfer n i b) := by
  rcases s.inspect with ⟨le,pos,eq,tail⟩|⟨lt,t,eq⟩
  · exact .inl ⟨by simpa [eps] using le,pos,eq,(List.cons.inj tail).1⟩
  exact .inr ⟨by simpa [eps] using lt,eq,t.single.2⟩

theorem Up.unique_two (p : Up n i [d,b] [e,f]) (q : Up n i [d,b] [v,c]) :
    e=v ∧ f=c := by
  rcases p.two with ⟨h,_,rfl,rfl⟩|⟨h,rfl,rfl⟩ <;>
    rcases q.two with ⟨l,_,rfl,rfl⟩|⟨l,rfl,rfl⟩ <;>
    first | exact ⟨rfl,rfl⟩ | omega

theorem Up.some_two (p : 0<eps n i [d,b]) :
    ∃ e f, Up n i [d,b] [e,f] := by
  by_cases h : b i≤d (prev n i)
  · refine ⟨_,_,.here (by simpa [eps] using h) ?_⟩
    simp [eps] at p
    omega
  exact ⟨_,_,.later (by simp [eps];omega) (.here (by simp [eps]) (by omega))⟩

theorem Exchange.push (s : Exchange n d b v c) (hn : 2≤n) (hi : i<n)
    (p : Up n i [d,b] [e,f]) :
    ∃ z y, Exchange n e f z y ∧ Up n i [v,c] [z,y] := by
  have x := s.balance i
  obtain ⟨u,h⟩ := s
  have m := h.room _ hi
  have r := h.room _ (pv hi)
  have l := h.lower (pv hi)
  rw [backstep_prev hi] at l
  rcases p.two with ⟨low,pos,rfl,same⟩|⟨more,rfl,rfl⟩
  · subst f
    have w : backstep n b (prev n i) ≤ d (prev n i) := by
      rw [backstep_prev hi];exact low
    by_cases left : v i<d i
    · have j : v (nxt n (prev n i)) <d (nxt n (prev n i)) := by
        rw [np hi];exact left
      have y := h.complete (pv hi) j
      rw [backstep_prev hi] at y
      have a := h.raise_free hn (pv hi) w j
      rw [np hi] at a
      exact ⟨_,_,⟨_,a⟩,.later (by simp [eps];omega) (.here (by simp [eps]) (by omega))⟩
    have a := h.raise_full hn (pv hi) (by rw [np hi];exact pos) (by rw [np hi];omega)
    rw [np hi] at a
    exact ⟨_,_,⟨_,a⟩,.here (by simp [eps];omega) (by omega)⟩
  have a := h.raise_short hn (pv hi) (by rw [backstep_prev hi];exact more)
  rw [np hi,←backstep_transfer hn hi (by omega : 0<b i)] at a
  exact ⟨_,_,⟨_,a⟩,.later (by simp [eps];omega) (.here (by simp [eps]) (by omega))⟩

theorem Exchange.pull (s : Exchange n d b v c) (hn : 2≤n) (hi : i<n)
    (q : Up n i [v,c] [z,y]) :
    ∃ e f, Exchange n e f z y ∧ Up n i [d,b] [e,f] := by
  have h : 0<eps n i [d,b] := by rw [s.eps_eq hi,q.shift hn hi];omega
  obtain ⟨e,f,p⟩ := Up.some_two h
  obtain ⟨_,_,a,u⟩ := s.push hn hi p
  obtain ⟨rfl,rfl⟩ := u.unique_two q
  exact ⟨_,_,a,p⟩
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Signs join)

def pocket (n w : ℕ) (x : Vec) : Vec := fun i =>
  if i<n then min (x i) (w-mass i x) else 0

structure Trim (n w : ℕ) (x h a : Vec) : Prop where
  stock : mass n a=w
  sum : ∀ i, x i=h i+a i
  sorted : ∀ i j, i<j → j<n → 0<h i → a j=0
  tail : ∀ i, n≤i → a i=0
variable {n w i j k : ℕ} {x h a y b g : Vec}

theorem mass_low (hi : i<j) (x : Vec) : mass i x+x i ≤ mass j x := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [mass]
    by_cases e : i=j
    · rw [e]
    have z := ih (by omega)
    omega

theorem pocket_fill (hj : j≤n) (x : Vec) (w : ℕ) :
    mass j (pocket n w x)=min w (mass j x) := by
  induction j with
  | zero => simp [mass]
  | succ j ih =>
    rw [mass,ih (by omega),mass]
    have h : j<n := by omega
    simp only [pocket,if_pos h]
    omega

theorem Trim.fromPocket (le : w≤mass n x) :
    Trim n w x (fun i => x i-pocket n w x i) (pocket n w x) := by
  constructor
  · rw [pocket_fill (by omega)]
    omega
  · intro i
    simp only [pocket]
    split <;> omega
  · intro i j lt hj p
    have hi : i<n := by omega
    simp only [pocket,if_pos hi] at p
    have m := mass_low lt x
    simp only [pocket,if_pos hj]
    omega
  · intro i hi
    simp [pocket, Nat.not_lt.mpr hi]

theorem Trim.obtainable (le : w≤mass n x) : ∃ h a, Trim n w x h a :=
  ⟨_,_,Trim.fromPocket le⟩

theorem Trim.highMass (t : Trim n w x h a) : mass n h+w=mass n x := by
  have z := pointwise_sum n h a x (fun _ => 0) (fun i _ => by rw [t.sum i,Nat.add_zero])
  have q : ∀ s, mass s (fun _ => 0)=0 := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih => rw [mass,ih]
  rw [t.stock,q,Nat.add_zero] at z
  exact z

theorem Trim.unique (s : Trim n w x h a) (t : Trim n w x g b) : h=g ∧ a=b := by
  have less : ∀ {u v e f : Vec}, Trim n w x u e → Trim n w x v f → ∀ i, e i≤f i := by
    intro u v e f p q i
    by_cases hi : i<n
    · by_contra bad
      obtain ⟨j,hj,r⟩ := deficit (a:=e) (d:=f)
        (by rw [p.stock,q.stock]) hi (by omega)
      have h₁ := p.sum i
      have h₂ := q.sum i
      have h₃ := p.sum j
      have h₄ := q.sum j
      by_cases l : i<j
      · have a := q.sorted i j l hj (by omega)
        omega
      have ne : j≠i := by intro eq; subst j; exact bad (Nat.le_of_lt r)
      have a := p.sorted j i (by omega) hi (by omega)
      omega
    rw [p.tail i (by omega)]
    exact Nat.zero_le _
  have eq : a=b := funext fun i => le_antisymm (less s t i) (less t s i)
  refine ⟨?_,eq⟩
  funext i
  have p := s.sum i
  have q := t.sum i
  rw [eq] at p
  omega

theorem Trim.origin (t : Trim n w x h a) (hn : 0<n) : a 0=min w (x 0) := by
  have p := t.highMass
  have le : w≤mass n x := by omega
  rw [(t.unique (Trim.fromPocket le)).2]
  simp [pocket,hn,mass,Nat.min_comm]

theorem Trim.moveHigh (t : Trim n w x h a) (hn : 2≤n) (hi : i<n) (p : 0<h i)
    (z : i≠0 → a i=0) :
    Trim n w (transfer n i x) (transfer n i h) a := by
  have v := t.sum i
  have u : 0<x i := by omega
  refine ⟨t.stock,?_,?_,t.tail⟩
  · intro j
    have r := t.sum j
    have s := tx hn hi u j
    have q := tx hn hi p j
    omega
  · intro j k lt hk w'
    by_cases eq : j=prev n i
    · rw [eq] at lt
      by_cases e : i=0
      · unfold prev at lt
        rw [if_pos e] at lt
        omega
      have q := z e
      unfold prev at lt
      rw [if_neg e] at lt
      by_cases f : k=i
      · rw [f,q]
      exact t.sorted i k (by omega) hk p
    have g : 0<h j := by
      simp only [transfer,if_neg eq] at w'
      split at w' <;> omega
    exact t.sorted j k lt hk g

theorem Trim.moveLow (t : Trim n w x h a) (hn : 2≤n) (hi : i<n)
    (nz : i≠0) (p : 0<a i) :
    Trim n w (transfer n i x) h (transfer n i a) := by
  have v := t.sum i
  have u : 0<x i := by omega
  refine ⟨(conserved hn hi p).trans t.stock,?_,?_,?_⟩
  · intro j
    have r := t.sum j
    have s := tx hn hi u j
    have q := tx hn hi p j
    omega
  · intro j k lt hk w'
    have r := t.sorted j k lt hk w'
    by_cases eq : k=prev n i
    · rw [eq] at lt
      unfold prev at lt
      rw [if_neg nz] at lt
      have s := t.sorted j i (by omega) hi w'
      omega
    simp [transfer,r,eq]
  · intro j hj
    rw [tx_far hi hj,t.tail j hj]
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Signs join)

def stockAt (i w : ℕ) : ℕ := if i=0 then w else 0

def reserved (n i w : ℕ) (x : Vec) : Signs :=
  join (0,stockAt i w) (rowPair n i x)

inductive Divert (n i w : ℕ) : Vec → Vec → Vec → Vec → Prop
  | high {h a : Vec} : (reserved n i w a).1≤h (prev n i) → 0<h i →
      Divert n i w h a (transfer n i h) a
  | low {h a : Vec} : h (prev n i)<(reserved n i w a).1 →
      Divert n i w h a h (transfer n i a)
variable {n i w : ℕ} {x h a b c : Vec}

theorem Trim.pair (t : Trim n w x h a) (hi : i<n) (nz : i≠0) (pos : 0<a i) :
    h (prev n i)=0 := by
  by_contra ne
  have p : prev n i<i := by simp [prev,nz]; omega
  have s := t.sorted _ i p hi (by omega)
  omega

theorem Trim.signs (t : Trim n w x h a) (hi : i<n) :
    reserved n i w x=join (rowPair n i h) (reserved n i w a) := by
  have p := t.sum i
  have r := t.sum (prev n i)
  by_cases z : i=0
  · subst i
    have q := t.origin hi
    apply Prod.ext <;> simp only [reserved,rowPair,join,stockAt,if_true] <;> omega
  by_cases l : 0<a i
  · have q := t.pair hi z l
    apply Prod.ext <;> simp only [reserved,rowPair,join,stockAt,if_neg z] <;> omega
  apply Prod.ext <;> simp only [reserved,rowPair,join,stockAt,if_neg z] <;> omega

theorem Trim.push (t : Trim n w x h a) (hn : 2≤n) (hi : i<n)
    (q : 0<(reserved n i w x).1) :
    ∃ b c, Trim n w (transfer n i x) b c ∧ Divert n i w h a b c := by
  by_cases z : i=0
  · subst i
    have r := t.origin hi
    have e := t.sum 0
    simp [reserved,rowPair,join,stockAt] at q
    exact ⟨_,_,t.moveHigh hn hi (by omega) (by simp),
      .high (by simp [reserved,rowPair,join,stockAt];omega) (by omega)⟩
  have e := t.sum i
  simp [reserved,rowPair,join,stockAt,z] at q
  by_cases m : 0<a i
  · have hzero := t.pair hi z m
    exact ⟨_,_,t.moveLow hn hi z m,.low (by simpa [reserved,rowPair,join,stockAt,z,hzero] using m)⟩
  have az : a i=0 := by omega
  exact ⟨_,_,t.moveHigh hn hi (by omega) (fun _ => az),
    .high (by simp [reserved,rowPair,join,az]) (by omega)⟩
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Signs join reduce reduce_append)

inductive Stub
  | row (a : Vec)
  | bank (w : ℕ)

abbrev Wire := List Stub

def readSign (n i : ℕ) : Stub → Signs
  | .row a => rowPair n i a
  | .bank w => (0,stockAt i w)

def sig (n i : ℕ) (x : Wire) := reduce (x.map (readSign n i))

inductive Take (n i : ℕ) : Stub → Stub → Prop
  | act {a : Vec} : 0<a i → Take n i (.row a) (.row (transfer n i a))

inductive Move (n i : ℕ) : Wire → Wire → Prop
  | first {a b : Stub} {x : Wire} : (sig n i x).1≤(readSign n i a).2 →
      Take n i a b → Move n i (a::x) (b::x)
  | later {a : Stub} {x y : Wire} : (readSign n i a).2<(sig n i x).1 →
      Move n i x y → Move n i (a::x) (a::y)
variable {n i : ℕ} {a b c : Stub} {x y z v t : Wire}

theorem sig_nil (n i : ℕ) : sig n i []=(0,0) := rfl

theorem sig_cons (n i : ℕ) (a : Stub) (x : Wire) :
    sig n i (a::x)=join (readSign n i a) (sig n i x) := rfl

theorem sig_one (n i : ℕ) (a : Stub) : sig n i [a]=readSign n i a := by
  simp [sig_cons,sig_nil,join]

theorem sig_append (n i : ℕ) (x y : Wire) :
    sig n i (x++y)=join (sig n i x) (sig n i y) := by
  simp only [sig,List.map_append,reduce_append]

theorem Take.change (p : Take n i a b) (hn : 2≤n) (hi : i<n) :
    (readSign n i a).1=(readSign n i b).1+1 ∧
    (readSign n i b).2=(readSign n i a).2+1 := by
  cases p with
  | @act a pos =>
    have t := impulse hn hi a
    simp only [readSign,rowPair]
    omega

theorem Take.inverse (p : Take n i a c) (q : Take n i b c)
    (hn : 2≤n) (hi : i<n) : a=b := by
  have unfoldTake : ∀ {u v}, Take n i u v →
      ∃ r : Vec, u=Stub.row r ∧ v=Stub.row (transfer n i r) ∧ 0<r i := by
    intro u v f
    cases f with
    | act pos => exact ⟨_,rfl,rfl,pos⟩
  obtain ⟨r,rfl,rfl,low⟩ := unfoldTake p
  obtain ⟨s,rfl,h,pos⟩ := unfoldTake q
  have e := Stub.row.inj h
  have eq : r=s := by
    funext j
    have l := tx hn hi low j
    have k := tx hn hi pos j
    rw [e] at l
    omega
  rw [eq]

theorem Move.change (p : Move n i x y) (hn : 2≤n) (hi : i<n) :
    (sig n i x).1=(sig n i y).1+1 ∧ (sig n i y).2=(sig n i x).2+1 := by
  induction p with
  | first le act =>
    have h := act.change hn hi
    simp only [sig_cons,join]
    omega
  | later lt _ ih =>
    simp only [sig_cons,join]
    omega

theorem Move.earlier (p : Move n i x y) (bnd : (sig n i z).1≤(sig n i x).2) :
    Move n i (x++z) (y++z) := by
  induction p with
  | first le act =>
    refine .first ?_ act
    rw [List.append_eq,sig_append]
    rw [sig_cons] at bnd
    simp only [join] at bnd ⊢
    omega
  | later lt _ ih =>
    rw [sig_cons] at bnd
    exact .later (by rw [List.append_eq,sig_append];simp only [join];omega)
      (ih (by simp only [join] at bnd;omega))

theorem Move.after (p : Move n i y z) (bnd : (sig n i x).2<(sig n i y).1) :
    Move n i (x++y) (x++z) := by
  induction x with
  | nil => exact p
  | cons a x ih =>
    rw [sig_cons] at bnd
    simp only [join] at bnd
    refine .later ?_ (ih (by omega))
    rw [List.append_eq,sig_append]
    simp only [join]
    omega

theorem Move.locate (p : Move n i (x++y) z) :
    ((sig n i y).1≤(sig n i x).2 ∧ ∃ v, Move n i x v ∧ z=v++y) ∨
    ((sig n i x).2<(sig n i y).1 ∧ ∃ v, Move n i y v ∧ z=x++v) := by
  induction x generalizing z with
  | nil =>
    have h : 0<(sig n i y).1 := by
      change Move n i y z at p
      cases p with
      | first le t =>
        cases t with
        | act pos => simp only [sig_cons,join,readSign,rowPair];omega
      | later lt _ => simp only [sig_cons,join];omega
    exact .inr ⟨h,_,p,rfl⟩
  | cons a x ih =>
    cases p with
    | first le act =>
      rw [List.append_eq,sig_append] at le
      simp only [join] at le
      refine .inl ⟨?_,_,.first (by omega) act,rfl⟩
      rw [sig_cons]
      simp only [join]
      omega
    | later lt t =>
      rw [List.append_eq,sig_append] at lt
      simp only [join] at lt
      rcases ih t with ⟨le,v,m,rfl⟩|⟨gt,v,m,rfl⟩
      · exact .inl ⟨by rw [sig_cons];simp only [join];omega,_,.later (by omega) m,rfl⟩
      exact .inr ⟨by rw [sig_cons];simp only [join];omega,_,m,rfl⟩

theorem Move.inverse (p : Move n i x z) (q : Move n i y z) (hn : 2≤n) (hi : i<n) :
    x=y := by
  induction p generalizing y with
  | first le t =>
    cases q with
    | first _ s => rw [t.inverse s hn hi]
    | later gt u =>
      have h := t.change hn hi
      have k := u.change hn hi
      omega
  | later gt m ih =>
    cases q with
    | first le t =>
      have h := t.change hn hi
      have k := m.change hn hi
      omega
    | later _ s => rw [ih s]
end Superatom.Bins
