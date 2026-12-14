import BMP.W85.U22A

namespace Superatom.Bins
open Stub
variable {n i k w t : ℕ} {x : Wire} {A B C D E F : Board}

def Hit (n i k : ℕ) (A D : Board) : Prop := stockAt i k < eps n i A ∧ Up n i A D

theorem sig_array (n i : ℕ) (A : Board) : (sig n i (array A)).1=eps n i A := by
  induction A with
  | nil => rfl
  | cons a b ih =>
    change (sig n i (row a::array b)).1=eps n i (a::b)
    rw [sig_cons,eps]
    simp only [Superatom.Layers.join,ih,readSign,rowPair]

theorem Up.array_move (u : Up n i A D) : Move n i (array A) (array D) := by
  induction u with
  | @here _ b le p => rw [←sig_array n i b] at le; exact .first le (.act p)
  | @later _ b _ lt _ ih => rw [←sig_array n i b] at lt; exact .later lt ih

theorem Hit.move (p : Hit n i k A D) : Move n i (framed k A) (framed k D) :=
  .later (by rw [sig_array];exact p.1) p.2.array_move

theorem Up.same_size (u : Up n i A D) (hn : 2≤n) (hi : i<n) (p : uniform n k A) :
    uniform n k D := by
  induction u with
  | @here a b _ pos =>
    exact uniform.cons ((conserved hn hi pos).trans (p a (by simp)))
      (fun v hv => p v (List.mem_cons_of_mem a hv))
  | @later a b c _ _ ih =>
    exact uniform.cons (p a (by simp)) (ih (fun v hv => p v (List.mem_cons_of_mem a hv)))
end Superatom.Bins

namespace Superatom.Bins
open Stub

def units (j : ℕ) : Stub → ℕ
  | row a => a j
  | bank _ => 0

def tally (j : ℕ) : Wire → ℕ
  | [] => 0
  | a::x => units j a + tally j x

def bounded (s : ℕ) (B : Board) : Prop := ∀ a∈B, ∀ j, s≤j → a j=0

def Saves (R : Link) : Prop := ∀ {x y}, R x y → ∀ j, tally j x=tally j y
variable {R S : Link} {n t w i j k r : ℕ} {A B C D : Board}

theorem tally_append (j : ℕ) (x y : Wire) :
    tally j (x++y)=tally j x+tally j y := by
  induction x with
  | nil => simp [tally]
  | cons a x ih => simp [tally,ih,Nat.add_assoc]

theorem tally_rows (j : ℕ) (a : Vec) (A : Board) :
    tally j (array (a::A))=a j+tally j (array A) := rfl

theorem tally_zero (A : Board) (j : ℕ) :
    tally j (array A)=0 ↔ ∀ a∈A, a j=0 := by
  induction A with
  | nil => simp [tally,array]
  | cons a b ih =>
    rw [tally_rows,Nat.add_eq_zero_iff,ih]
    simp

theorem frame_tally (j t : ℕ) (A : Board) : tally j (framed t A)=tally j (array A) := by
  simp [tally,framed,units]

theorem Saves.follow (p : Saves R) (q : Saves S) : Saves (followed R S) := by
  rintro _ _ ⟨_,a,b⟩ j
  exact (p a j).trans (q b j)

theorem Saves.both (p : Saves R) (q : Saves S) : Saves (side R S) := by
  rintro _ _ ⟨_,_,_,_,rfl,rfl,a,b⟩ j
  rw [tally_append,tally_append,p a j,q b j]

theorem saves_copy (k : ℕ) : Saves (copyWire k) := by
  rintro _ _ ⟨_,rfl⟩ j
  rfl

theorem saves_cross (n : ℕ) : Saves (Crossover n) := by
  intro x y m j
  cases m with
  | pair p =>
    have u := p.balance j
    simp only [tally,units]
    omega

theorem saves_peel (n w : ℕ) : Saves (Peel n w) := by
  intro x y m j
  cases m with
  | trim p => simpa [tally,units] using p.sum j

theorem saves_through (n r : ℕ) : Saves (throughRow n r) := by
  induction r with
  | zero => exact saves_copy 1
  | succ r ih =>
    exact Saves.follow (Saves.both (saves_copy 1) ih) (Saves.both (saves_cross n) (saves_copy r))

theorem saves_extend (n w r : ℕ) : Saves (extendRow n w r) :=
  Saves.follow (Saves.both (saves_copy (r+2)) (saves_through n r))
    (Saves.both (saves_copy (r+1)) (Saves.both (saves_peel n w) (saves_copy r)))

theorem saves_wiring (n t w r : ℕ) : Saves (wiring n t w r) := by
  induction r with
  | zero =>
    intro x y m j
    cases m
    rfl
  | succ r ih => exact Saves.follow (Saves.both ih (saves_copy 1)) (saves_extend n w r)

theorem Cutting.tally (p : Cutting n t w A B C) (j : ℕ) :
    tally j (array A)=tally j (array B)+tally j (array C) := by
  have h := saves_wiring n t w A.length p.runs j
  rw [tally_append,frame_tally,frame_tally,frame_tally] at h
  exact h

theorem Cutting.support (p : Cutting n t w A B C) (h : bounded r A) :
    bounded r B ∧ bounded r C := by
  have eq : ∀ j, r≤j → Superatom.Bins.tally j (array B)=0 ∧ Superatom.Bins.tally j (array C)=0 := by
    intro j hj
    have u := (tally_zero A j).mpr (fun a ha => h a ha j hj)
    rw [p.tally] at u
    omega
  exact ⟨fun a ha j hj => (tally_zero B j).mp (eq j hj).1 a ha,
    fun a ha j hj => (tally_zero C j).mp (eq j hj).2 a ha⟩

theorem Up.bounded (p : Up n i A D) (h : bounded n A) (hi : i<n) : bounded n D := by
  induction p with
  | @here a b _ _ =>
    intro v hv j hj
    rcases List.mem_cons.mp hv with rfl|q
    · rw [tx_far hi hj]
      exact h a (by simp) j hj
    exact h v (List.mem_cons_of_mem a q) j hj
  | @later a b c _ _ ih =>
    intro v hv j hj
    rcases List.mem_cons.mp hv with rfl|q
    · exact h v (by simp) j hj
    exact ih (fun v q => h v (List.mem_cons_of_mem a q)) v q j hj
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (join join_assoc)

def station (k s : ℕ) : Vec := fun i => if i=s then k else 0

def summit (k : ℕ) : ℕ → ℕ → Board
  | _, 0 => []
  | s, r+1 => station k s :: summit k (s+1) r
variable {n k i r s : ℕ} {a d : Vec} {A B : Board}

theorem station_count (n k s : ℕ) :
    mass n (station k s) = if s<n then k else 0 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass,ih]
    unfold station
    split <;> split <;> split <;> omega

theorem station_advance (h : s+1<n) (_hi : i<n) (k : ℕ) :
    station k s (prev n i)=station k (s+1) i := by
  by_cases z : i=0
  · subst i
    change (if n-1=s then k else 0)=(if 0=s+1 then k else 0)
    rw [if_neg (by omega : n-1≠s),if_neg (by omega : 0≠s+1)]
  have eq : i-1=s ↔ i=s+1 := by omega
  simp only [station,prev,if_neg z,eq]

theorem rem_station (h : s+1<n) (k : ℕ) :
    rem n (station k s) (station k s)=station k (s+1) := by
  funext i
  by_cases hi : i<n
  · simp [rem,hi,station_advance h hi]
  have e : i≠s := by omega
  have q : i≠s+1 := by omega
  simp [rem,hi,station,e,q]

theorem summit_length (k s r : ℕ) : (summit k s r).length=r := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih => rw [summit,List.length_cons,ih]

theorem uniform.rest (p : uniform n k (a::A)) : uniform n k A :=
  fun v hv => p v (List.mem_cons_of_mem a hv)

theorem bounded.rest (p : bounded n (a::A)) : bounded n A :=
  fun v hv => p v (List.mem_cons_of_mem a hv)

theorem Peak.summit (p : Peak n (station k s) A) (u : uniform n k A) (f : bounded n A)
    (h : s+A.length<n) : A=Superatom.Bins.summit k s A.length := by
  induction A generalizing s with
  | nil => rfl
  | cons a A ih =>
    rw [List.length_cons] at h
    obtain ⟨le,v⟩ := peak_cons.mp p
    have ea := u a (by simp)
    have q := station_count n k s
    rw [if_pos (by omega : s<n)] at q
    have e : a=station k s := by
      funext i
      by_cases hi : i<n
      · have b := at_mass le hi
        have c := le i hi
        omega
      rw [f a (by simp) i (by omega)]
      exact (if_neg (by omega : i≠s)).symm
    rw [e,rem_station (n:=n) (s:=s) (by omega)] at v
    have t := ih v u.rest f.rest (by omega)
    rw [List.length_cons,Superatom.Bins.summit,e]
    exact congrArg (fun b => station k s::b) t

theorem uniform.valid (u : uniform n k A) : Valid n k A := by
  induction A with
  | nil => exact True.intro
  | cons a A ih => exact ⟨le_of_eq (u a (by simp)),ih u.rest⟩

theorem Walk.uniform (p : Walk n d A B) (hn : 2≤n) (u : uniform n k A) :
    Superatom.Bins.uniform n k B := by
  induction p with
  | done => exact u
  | front hi _ h _ ih => exact ih (h.same_size hn hi u)

theorem Walk.bounded (p : Walk n d A B) (h : bounded n A) :
    Superatom.Bins.bounded n B := by
  induction p with
  | done => exact h
  | front hi _ p _ ih => exact ih (p.bounded h hi)

theorem rise_summit (hn : 2≤n) (u : uniform n k A) (f : bounded n A)
    (h : A.length<n) : Walk n (station k 0) A (summit k 0 A.length) := by
  have e : mass n (station k 0)=k := by rw [station_count,if_pos (by omega : 0<n)]
  obtain ⟨B,w,p⟩ := normalize hn A (station k 0) (by rw [e];exact u.valid)
  have q := w.length
  have t := p.summit (w.uniform hn u) (w.bounded f) (by omega)
  rw [q] at t
  rw [←t]
  exact w
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (join)
variable {n k r s t w : ℕ} {A B C : Board}

theorem summit_uniform (k : ℕ) (h : s+r≤n) : uniform n k (summit k s r) := by
  induction r generalizing s with
  | zero => simp [summit,uniform]
  | succ r ih =>
    rw [summit]
    exact uniform.cons (by rw [station_count,if_pos (by omega : s<n)]) (ih (s:=s+1) (by omega))
end Superatom.Bins

namespace Superatom.Bins
open Stub
variable {n r s : ℕ}

def beam (d : Vec) (w j : ℕ) : Vec := fun i => d i + station w j i

theorem beam_step (h : s+1<n) (d : Vec) (w : ℕ) :
    Exchange n (beam d w s) (station w (s+1)) (station w s) (beam d w (s+1)) := by
  refine ⟨fun _ => 0,?_,?_,?_,?_,?_⟩
  · intro i hi
    have he : nxt n i=s+1 ↔ i=s := by
      unfold nxt
      split <;> omega
    simp only [backstep_in hi,station,he]
  · intro i _
    unfold beam
    omega
  · intro _ _ _
    rfl
  · intro i hi
    rw [backstep_prev hi]
    unfold beam
    omega
  intro i hi
  have a : i≠s := by omega
  have b : i≠s+1 := by omega
  simp [beam,station,backstep,Nat.not_lt.mpr hi,a,b]

theorem beam_sweep (d : Vec) (w : ℕ) (h : s+r<n) :
    throughRow n r (array (summit w s r)++[row (beam d w (s+r))])
      (row (beam d w s)::array (summit w (s+1) r)) := by
  induction r generalizing s with
  | zero => exact ⟨rfl,rfl⟩
  | succ r ih =>
    have t := ih (s:=s+1) (by omega)
    rw [show s+1+r=s+(r+1) by omega] at t
    have u := beam_step (n:=n) (s:=s) (by omega) d w
    have z : copyWire r (array (summit w (s+1+1) r)) (array (summit w (s+1+1) r)) :=
      ⟨(array_size _).trans (summit_length _ _ _),rfl⟩
    exact ⟨row (station w s)::row (beam d w (s+1))::array (summit w (s+1+1) r),
      ⟨[row (station w s)],[row (station w s)],_,_,rfl,rfl,⟨rfl,rfl⟩,t⟩,
      ⟨[row (station w s),row (beam d w (s+1))],[row (beam d w s),row (station w (s+1))],
        _,_,rfl,rfl,.pair u,z⟩⟩

theorem beam_merge (t w r : ℕ) : beam (station t r) w r=station (t+w) r := by
  funext i
  by_cases eq : i=r <;> simp [beam,station,eq]

theorem beam_trim (hn : 0<n) (d : Vec) (w : ℕ) :
    Trim n w (beam d w 0) d (station w 0) := by
  constructor
  · rw [station_count,if_pos hn]
  · intro _; rfl
  · intro i j h _ _
    exact if_neg (by omega : j≠0)
  intro i hi
  exact if_neg (by omega : i≠0)

theorem summit_snoc (k s r : ℕ) :
    summit k s (r+1)=summit k s r++[station k (s+r)] := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    change station k s::summit k (s+1) (r+1)=
      (station k s::summit k (s+1) r)++[station k (s+(r+1))]
    rw [List.cons_append,ih (s+1),show s+1+r=s+(r+1) by omega]

theorem summit_extend (hn : 0<n) (hr : r<n) (t w : ℕ) :
    extendRow n w r ((framed t (summit t 0 r)++framed w (summit w 0 r))++
      [row (station (t+w) r)]) (framed t (summit t 0 (r+1))++framed w (summit w 0 (r+1))) := by
  have hz := beam_sweep (n:=n) (s:=0) (r:=r) (station t r) w (by omega)
  rw [Nat.zero_add,beam_merge] at hz
  have u := beam_trim hn (station t r) w
  let k := framed t (summit t 0 r)++[bank w]
  have p : copyWire (r+2) k k := by
    refine ⟨?_,rfl⟩
    simp [k,frame_size,summit_length]
  have e : copyWire (r+1) (framed t (summit t 0 r)) (framed t (summit t 0 r)) :=
    ⟨by rw [frame_size,summit_length],rfl⟩
  have f : copyWire r (array (summit w 1 r)) (array (summit w 1 r)) :=
    ⟨by rw [array_size,summit_length],rfl⟩
  rw [summit_snoc t 0 r,Nat.zero_add]
  refine ⟨k++row (beam (station t r) w 0)::array (summit w 1 r),?_,?_⟩
  · exact ⟨k,k,_,_,by simp [k,framed,List.append_assoc],rfl,p,hz⟩
  exact ⟨_,_,[bank w,row (beam (station t r) w 0)]++array (summit w 1 r),
    [row (station t r),bank w,row (station w 0)]++array (summit w 1 r),
    by simp [k,List.append_assoc],by simp [List.append_assoc,framed,array,summit],
    e,⟨_,_,_,_,rfl,rfl,.trim u,f⟩⟩

theorem summit_wires (hn : 0<n) (hr : r<n) (t w : ℕ) :
    wiring n t w r (framed (t+w) (summit (t+w) 0 r))
      (framed t (summit t 0 r)++framed w (summit w 0 r)) := by
  induction r with
  | zero => exact Divide.sole
  | succ r ih =>
    have a := ih (by omega)
    have z := summit_extend (r:=r) hn (by omega) t w
    rw [summit_snoc (t+w) 0 r,Nat.zero_add,framed_snoc,wiring]
    exact ⟨_,⟨_,_,[row (station (t+w) r)],[row (station (t+w) r)],
      rfl,rfl,a,⟨rfl,rfl⟩⟩,z⟩
end Superatom.Bins
