import BMP.W85.U25

namespace Superatom.Bins
open Superatom.Layers (join join_assoc)
variable {n k i r s : ℕ} {a d : Vec} {A B : Board}

theorem station_stock (i k : ℕ) : station k 0 i=stockAt i k := rfl
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (join)
variable {n k r s t w : ℕ} {A B C : Board}

theorem bounded.zero (u : bounded r B) (n : ℕ) : eps n r B=0 := by
  induction B with
  | nil => rfl
  | cons a B ih => simp [eps,ih u.rest,u a (by simp) r (by omega)]

theorem top_from_signs (u : uniform n k A) (b : bounded n A) (l : A.length=r)
    (h : r<n) (e : ∀ i<n, (sig n i (framed k A)).1=0) :
    A=summit k 0 r := by
  have p : Peak n (station k 0) A := by
    intro i hi
    have z := e i hi
    rw [sig_frame] at z
    rw [station_stock]
    omega
  rw [←l]
  exact p.summit u b (by omega)

theorem Cutting.summit (p : Cutting n t w (summit (t+w) 0 r) B C)
    (hn : 2≤n) (hr : r<n) :
    B=Superatom.Bins.summit t 0 r ∧ C=Superatom.Bins.summit w 0 r := by
  have f : bounded r (Superatom.Bins.summit (t+w) 0 r) := by
    simpa only [Nat.zero_add] using summit_support (t+w) 0 r
  obtain ⟨bf,cf⟩ := p.support f
  have stat : ∀ i<n, (0,station (t+w) r i)=
      join (sig n i (framed t B)) (sig n i (framed w C)) := by
    intro i hi
    rw [←p.stats hn hi,summit_frame _ hr hi]
  have l := p.sizeL.trans (summit_length _ _ _)
  have l' := p.sizeR.trans (summit_length _ _ _)
  have left : B=Superatom.Bins.summit t 0 r := by
    apply top_from_signs p.first (bf.widen (by omega : r≤n)) l hr
    intro i hi
    have z := congrArg Prod.fst (stat i hi)
    simp only [join] at z
    omega
  refine ⟨left,top_from_signs p.second (cf.widen (by omega : r≤n)) l' hr ?_⟩
  intro i hi
  by_cases eq : i=r
  · subst i
    rw [sig_frame,cf.zero]
    simp
  have z := congrArg Prod.fst (stat i hi)
  rw [left,summit_frame _ hr hi] at z
  simp only [join,station,if_neg eq] at z
  omega
end Superatom.Bins

namespace Superatom.Layers
open Symbol
section
variable {l s r : ℤ} {a : Weight} {u : Signs}

def stairs (r : ℤ) : Weight := fun i => if i<r then 1 else 0

theorem tick_stairs (hl : 0<l) (hr : 0≤r) (rl : r≤l) (j : ℤ) :
    tick l (stairs r) j = if r<j then 1 else 0 := by
  by_cases lo : j≤0
  · have hn : NN (stairs r) := by intro i;unfold stairs;split <;> omega
    rw [tick_nonpos hl hn lo,if_neg (by omega : ¬r<j)]
  by_cases hi : j≤l
  · have p : (j-1)/l = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
    have e : (j-1)%l = j-1 := Int.emod_eq_of_lt (by omega) (by omega)
    simp only [tick,depth,letter,stairs,e,p]
    by_cases lj : j-1<r <;> by_cases rj : r<j <;> simp [lj,rj] <;> omega
  · have p : 1≤(j-1)/l := (Int.le_ediv_iff_mul_le hl).mpr (by rw [Int.one_mul];omega)
    have e : depth l (stairs r) j ≤ 0 := by unfold depth stairs;split <;> omega
    exact (if_pos e).trans (if_pos (show r<j by omega)).symm

theorem straight_stairs (hl : 0<l) (hr : 0≤r) (rl : r≤l) :
    Straight (flag l r (stairs r)) := by
  have q (n : ℕ) : clockSum l (stairs r) n=max 0 ((n:ℤ)-r) := by
    induction n with
    | zero => rw [clockSum];omega
    | succ n ih =>
      rw [clockSum,ih,tick_stairs hl hr rl,Int.natCast_succ]
      split <;> omega
  intro j
  change clockSum l (stairs r) j.toNat=max 0 (j-r)
  rw [q];omega

theorem straight_nonnegative {d : Direction} (z : Straight d) : ¬Negative l s d := by
  rintro ⟨j,_,a,b⟩
  rw [z j,z (j-1)] at a
  rw [z (j+1),z j] at b
  unfold origin at *
  omega

theorem straight_panel (hl : 1<l) (hn : NN a) (balance : height u=net l s a)
    (one : Pure u) (top : Straight (flag l r a)) : u.1=0 := by
  by_contra bad
  have neg : net l s a<0 := by unfold Pure at one;unfold height at balance;omega
  exact straight_nonnegative top ((hasSigns (by omega : 0<l) hn r s).2.mpr neg)
end
end Superatom.Layers

namespace Superatom.Bins
open Superatom.Layers (Weight NN Pure height net letter)

def weightOf (A : Board) : Weight := fun j =>
  if j<0 then 0 else (tally j.toNat (array A):ℤ)
variable {n i j : ℕ} {s : ℤ} {A B : Board} {x y : Wire}

theorem weight_nat (A : Board) (j : ℕ) :
    weightOf A j=(tally j (array A):ℤ) := by rw [weightOf,if_neg (by omega : ¬(j:ℤ)<0)]; rfl

theorem weight_nn (A : Board) : NN (weightOf A) := by
  intro j;unfold weightOf;split <;> omega

theorem at_color (hi : i<n) (e : s%n=(i:ℤ)) :
    letter n s=(prev n i:ℤ) ∧ letter n (s+1)=(i:ℤ) := by
  have r : (s-1)%(n:ℤ) = ((i:ℤ)-1)%n := by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero,
      show s-1-((i:ℤ)-1)=s-i by omega,Int.sub_emod,
      e,Int.emod_eq_of_lt (by omega : 0≤(i:ℤ)) (by omega : (i:ℤ)<n)]
    simp
  refine ⟨?_,by rw [letter,Int.add_sub_cancel,e]⟩
  rw [letter,r,prev]
  by_cases h : i=0
  · subst i
    rw [if_pos rfl]
    have t := Int.emod_add_mul_ediv (-1) (n:ℤ)
    rw [Int.ediv_eq_neg_one_of_neg_of_le (by omega : (-1:ℤ)<0)
      (by omega : -(-1:ℤ)≤ (n:ℤ))] at t
    simp only [Int.mul_neg,Int.mul_one] at t
    change (-1 : ℤ) % (n : ℤ) = ((n - 1 : ℕ) : ℤ); omega
  rw [if_neg h,Int.emod_eq_of_lt (by omega : 0≤(i:ℤ)-1) (by omega : (i:ℤ)-1<n)]
  omega

theorem weight_balance (hi : i<n) (e : s%n=(i:ℤ)) (A : Board) :
    height (sig n i (framed 1 A))=net n s (weightOf A) := by
  rw [frame_balance,Superatom.Layers.net_formula (by omega : 0<(n:ℤ)),e,
    show (s-1)%(n:ℤ)=(prev n i:ℤ) from (at_color hi e).1,weight_nat,weight_nat]
  by_cases z : i=0 <;> simp [stockAt,z]
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Facet fixedAt column)
open Symbol

abbrev Panels := List (List Facet)

def facets (n : ℕ) (xs : List Board) :=
  xs.map (fun X => Superatom.Layers.column n (weightOf X))
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (Multiple flag column letter depth clockSum tick stairs
  straight_panel straight_stairs scale join)

def signsAt (n r : ℕ) (A : Board) : Direction := flag n r (weightOf A)

def markers (n r : ℕ) (xs : List Board) :=
  xs.map (fun A => Symbol.mark (signsAt n r A))
variable {n r d k i s : ℕ} {A B : Board} {xs : List Board} {tail : List Symbol}

theorem read_first (hn : 2≤n) :
    Possible n (markers n r xs++tail) origin ↔
    (∀ X∈xs, Straight (signsAt n r X)) ∧ Possible n tail origin := by
  induction xs with
  | nil => simp [markers]
  | cons X xs ih =>
    change Possible n (Symbol.mark (signsAt n r X)::(markers n r xs++tail)) _ ↔ _
    rw [first_mark (by omega),ih]
    simp only [List.forall_mem_cons,and_assoc]

theorem summit_tally (r s j : ℕ) : tally j (array (summit 1 s r))=
    if s≤j ∧ j<s+r then 1 else 0 := by
  induction r generalizing s with
  | zero => simp [summit,array,tally]
  | succ r ih =>
    rw [summit,tally_rows,ih,station]
    split <;> split <;> split <;> omega

theorem summit_straight (hn : 2≤n) (hr : r<n) :
    Straight (signsAt n r (summit 1 0 r)) := by
  have t (j : ℤ) : weightOf (summit 1 0 r) (letter n j)=stairs r (letter n j) := by
    have z : 0≤letter n j := Int.emod_nonneg _ (by omega : (n:ℤ)≠0)
    rw [weightOf,if_neg (by omega : ¬letter n j<0),summit_tally,stairs]
    split <;> split <;> omega
  have eq (j : ℕ) : clockSum n (weightOf (summit 1 0 r)) j=clockSum n (stairs r) j := by
    induction j with
    | zero => rfl
    | succ j ih => change clockSum n (weightOf (summit 1 0 r)) j + tick n (weightOf (summit 1 0 r)) ((j:ℤ)+1) = clockSum n (stairs r) j + tick n (stairs r) ((j:ℤ)+1); rw [ih]; exact congrArg (fun d : ℤ => clockSum n (stairs r) j + d) (by unfold tick depth; rw [t])
  intro j
  change clockSum n (weightOf (summit 1 0 r)) j.toNat=origin j r
  rw [eq]
  exact straight_stairs (by omega : (0:ℤ)<n) (by omega : (0:ℤ)≤r) (by omega) j

theorem inflate_top (k s r d : ℕ) :
    inflate d (summit k s r) = summit (k*d) s r := by
  induction r generalizing s with
  | zero => rfl
  | succ r ih =>
    change times d (station k s)::inflate d (summit k (s+1) r)=
      station (k*d) s::summit (k*d) (s+1) r
    have t : times d (station k s)=station (k*d) s := by
      funext j
      by_cases h : j=s <;> simp [times,station,h]
    rw [ih,t]

theorem Carve.summits (p : Carve n k A xs) (hn : 2≤n) (hr : r<n)
    (q : A=summit k 0 r) : ∀ X∈xs, X=summit 1 0 r := by
  induction p with
  | endAt => simp
  | @beginAt k A B C xs h _ ih =>
    rw [q,show k+1=1+k by omega] at h
    obtain ⟨b,c⟩ := h.summit hn hr
    exact List.forall_mem_cons.mpr ⟨b,ih c⟩

theorem Carve.quiet (p : Carve n k A xs) (hn : 2≤n) (hi : i<n)
    (f : ∀ X∈xs, (sig n i (framed 1 X)).1=0) :
    (sig n i (framed k A)).1=0 := by
  induction p with
  | endAt u => rw [u.zero hi]
  | @beginAt k A B C xs h _ ih =>
    obtain ⟨b,c⟩ := List.forall_mem_cons.mp f
    rw [show k+1=1+k by omega,h.stats hn hi]
    simp only [join,b,ih c,Nat.zero_sub,Nat.add_zero]
open Superatom.Layers (Pure fixedAt)

def PanelPurity (n d : ℕ) : Prop :=
  ∀ {k i : ℕ} {A : Board} {cs : List Board} {X : Board},
  Carve n (k*d) (inflate d A) cs → uniform n k A → bounded n A →
    A.length<n → Multiple A.length d → i<n → X ∈ cs → Pure (sig n i (framed 1 X))

def PanelTop (n d : ℕ) : Prop :=
  ∀ {k r : ℕ} {A : Board} {cs : List Board},
  Carve n (k*d) (inflate d A) cs → uniform n k A → bounded n A →
  A.length=r → r<n → Multiple r d → ∀ tail,
    Possible n ((facets n cs).map (fixedAt r) ++ tail) origin ↔
      A=summit k 0 r ∧ Possible n tail origin

theorem actual_top (good : PanelPurity n d) (hn : 2≤n) : PanelTop n d := by
  intro k r A cs p u b l hr grid tail
  have hm : (facets n cs).map (fixedAt r)=markers n r cs :=
    List.map_map (f:=fun X : Board => column n (weightOf X)) (g:=fixedAt r) (l:=cs)
  rw [hm,read_first hn]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro f
    refine top_from_signs u b l hr ?_
    intro i hi
    have e : (i:ℤ)%n=i := Int.emod_eq_of_lt (by omega) (by omega)
    have g : Multiple A.length d := by rw [l];exact grid
    have h := p.quiet hn hi (by
      intro X m
      exact straight_panel (by omega : 1<(n:ℤ)) (weight_nn X) (weight_balance hi e X)
        (good p u b (by omega) g hi m) (f X m))
    rw [←frame_dilate,sig_dilate] at h
    change d*(sig n i (framed k A)).1=0 at h
    exact (Nat.mul_eq_zero.mp h).resolve_left (Nat.ne_of_gt grid.1)
  intro z X m
  rw [p.summits hn hr (by rw [z,inflate_top]) X m]
  exact summit_straight hn hr
end Superatom.Bins
