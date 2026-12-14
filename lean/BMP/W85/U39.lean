import BMP.W85.U38

namespace Superatom.Bins
variable {n i : ℕ} {a b d u v c : Vec}

inductive Stream (n : ℕ) : Vec → Board → Board → Vec → Prop
  | nil (d : Vec) : Stream n d [] [] d
  | cons {d a v c u f : Vec} {b z : Board} : Bus n d a v c u →
      Stream n c b z f → Stream n d (a::b) (v::z) f
end Superatom.Bins

namespace Superatom.Tropical

structure Full (n : ℕ) (x : Board) : Prop extends Table n x where
  positive : ∀ j, j < n → 0 < wt x j n
  weak : ∀ j, j+1 < n → wt x (j+1) n ≤ wt x j n
end Superatom.Tropical

namespace Superatom.Bins
open Signature Tropical

def requests (D : Pair) (t : ℕ) := D.2+(t-D.1)

theorem chop (D U : Pair) (t : ℕ) :
    child D U (min t (append D U).1)=min t D.1 := by
  simp only [child,append,capacity]
  omega

theorem occupied (D U : Pair) (t : ℕ) :
    (landed D U (min t (append D U).1)).1=min U.1 (requests D t) := by
  simp only [landed,refill,headLow,bridge,capacity,append,requests]
  omega

theorem cross_load (D U : Pair) (t : ℕ) :
    requests (append D U) t = U.2 + (requests D t-U.1) := by
  simp only [requests,append]
  omega

def req (n : ℕ) (x : Tropical.Board) (j t i : ℕ) :=
  requests (_root_.Superatom.Signature.sig x j i (n-i)) t

def spillage (n : ℕ) (x : Tropical.Board) (j t : ℕ) : Vec :=
  fun i => req n x j t i - bin n x (j+1) i
variable {n j i r t m : ℕ} {x y : Tropical.Board}

theorem flip_row (h : Fill x y j i r (min t (_root_.Superatom.Signature.sig x j i r).1))
    (lo : i≤m) (hi : m<i+r) :
    (pair y j m).1=min (pair x j m).1 (requests (_root_.Superatom.Signature.sig x j (m+1) (i+r-(m+1))) t) := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    by_cases same : m=i
    · subst m
      rw [h.2.1,_root_.Superatom.Signature.sig,occupied,show i+(r+1)-(i+1)=r by omega]
    have s := h.2.2
    rw [_root_.Superatom.Signature.sig,chop] at s
    rw [show i+(r+1)=i+1+r by omega]
    exact ih s (by omega) (by omega)

theorem req_load (hi : i<n) :
    req n x j t i=bin n x (j+1) i+(req n x j t (i+1)-bin n x j i) := by
  unfold req
  rw [show n-i=n-(i+1)+1 by omega,_root_.Superatom.Signature.sig,cross_load]
  simp only [bin,if_pos hi,pair]

theorem req_cycle (hi : i<n) (cut : t=(_root_.Superatom.Signature.sig x j 0 n).2) (small : t≤(_root_.Superatom.Signature.sig x j 0 n).1) :
    req n x j t (nxt n i)=req n x j t (i+1) := by
  unfold nxt
  split
  · rfl
  next e =>
    rw [show i+1=n by omega]
    simp only [req,Nat.sub_self,Nat.sub_zero,_root_.Superatom.Signature.sig,requests]
    omega

theorem flip_load (h : Flip n j x y) (cut : t=(_root_.Superatom.Signature.sig x j 0 n).2)
    (small : t≤(_root_.Superatom.Signature.sig x j 0 n).1) (hi : i<n) :
    bin n y j i = min (bin n x j i) (req n x j t (i+1)) := by
  have p : Fill x y j 0 n (min t (_root_.Superatom.Signature.sig x j 0 n).1) := by
    rw [min_eq_left small,cut]
    exact h.fill
  have q := flip_row p (Nat.zero_le i) (by omega)
  simpa only [bin,if_pos hi,req,Nat.zero_add,pair] using q

theorem bus_of_flip (h : Flip n j x y) (nn : ∀ i k,0≤x (i,k))
    (order : wt x (j+1) n≤wt x j n) :
    ∃ u, Bus n (bin n x j) (twist n (bin n x (j+1))) (bin n y j) (bin n y (j+1)) u := by
  let t := (_root_.Superatom.Signature.sig x j 0 n).2
  have small : t≤(_root_.Superatom.Signature.sig x j 0 n).1 := by
    have p := _root_.Superatom.Signature.tally nn 0 n j
    rw [Nat.zero_add,wt_zero x j,wt_zero x (j+1)] at p
    unfold t
    omega
  refine ⟨spillage n x j t,?_⟩
  constructor
  · intro i hi
    have p := flip_load (t:=t) h rfl small hi
    have q := req_load (x:=x) (j:=j) (t:=t) hi
    have e := req_load (x:=x) (j:=j) (t:=t) (nx hi)
    have c := req_cycle (t:=t) hi rfl small
    simp only [spillage,twist,if_pos hi]
    omega
  · intro i hi
    rw [flip_load h rfl small hi]
    exact min_le_left _ _
  · intro i hi le
    have p := flip_load (t:=t) h rfl small hi
    have q := req_load (x:=x) (j:=j) (t:=t) hi
    unfold spillage
    omega
  · intro i hi
    have p := h.fill.cell (Nat.zero_le i) (by omega)
    simp only [size,pair] at p
    simp only [twist,if_pos (pv hi),np hi,bin,if_pos hi]
    omega
  · intro i hi
    simp [bin,twist,Nat.not_lt.mpr hi]
end Superatom.Bins

namespace Superatom.Bins
open Tropical Signature
variable {n p j : ℕ} {x y : Tropical.Board} {d a v c u g : Bins.Vec} {B V : Bins.Board}

theorem push (s : Stream n d B V c) (r : Bus n c a v g u) :
    Stream n d (B++[a]) (V++[v]) g := by
  induction s with
  | nil => exact .cons r (.nil _)
  | cons b _ ih => exact .cons b (ih r)

theorem mass_bin (h : Table n x) (j : ℕ) (hp : p≤n) :
    (mass p (bin n x j) : ℤ)=wt x j p := by
  induction p with
  | zero => simp [mass,wt]
  | succ p ih =>
    have a := h.nonneg p j
    rw [mass,wt,Int.natCast_add,ih (by omega)]
    simp only [bin,if_pos (by omega : p<n)]
    omega

theorem twist_mass (n : ℕ) (a : Bins.Vec) :
    mass n (twist n a)=mass n a := by
  have eq : ∀ i<n, twist n a i=a (nxt n i) := by
    intro i hi
    exact if_pos hi
  calc
    _ = mass n (fun i => a (nxt n i)) := le_antisymm
        (mm (fun i hi => le_of_eq (eq i hi))) (mm (fun i hi => ge_of_eq (eq i hi)))
    _ = _ := next_mass n a

theorem first_weight (h : Full n x) (hj : j<n) : wt x j n≤wt x 0 n := by
  induction j with
  | zero => exact Int.le_rfl
  | succ j ih => exact Int.le_trans (h.weak j hj) (ih (by omega))

theorem feed_valid (h : Full n x) (hp : p<n) :
    Valid n (mass n (bin n x 0)) (feed n x p) := by
  have bound (j : ℕ) (hj : j<p) :
      mass n (twist n (bin n x (j+1)))≤mass n (bin n x 0) := by
    rw [twist_mass]
    have a := mass_bin h.toTable (j+1) (le_refl n)
    have b := mass_bin h.toTable 0 (le_refl n)
    have e := first_weight h (j:=j+1) (by omega)
    omega
  unfold feed
  have q (l : List ℕ) (small : ∀ j∈l, j<p) :
      Valid n (mass n (bin n x 0)) (l.map (fun j => twist n (bin n x (j+1)))) := by
    induction l with
    | nil => exact True.intro
    | cons j l ih =>
      exact ⟨bound j (small j (by simp)),ih (fun k hk => small k (by simp [hk]))⟩
  exact q _ fun _ hj => List.mem_range.mp hj

theorem untouched_bin (s : Flip n p x y) (hj : j≠p ∧ j≠p+1) : bin n y j=bin n x j := by
  funext i
  simp only [bin,s.outside i j (.inr hj)]

theorem untouched_prefix (s : Flip n p x y) : columns n y p=columns n x p := by
  unfold columns
  refine List.map_congr_left ?_
  intro j hj
  have := List.mem_range.mp hj
  exact untouched_bin s (by omega)
end Superatom.Bins

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x : Board} {p k n : ℕ} {μ : Content} {F G : ℕ → Transform}

theorem Shape.full (s : Shape k n μ) (h : Table n x) (a : content n x=μ) : Full n x := by
  refine ⟨h,?_,?_⟩
  · intro j hj
    rw [←parts_wt h,a]
    have := s.pos j hj
    omega
  · intro j hj
    rw [←parts_wt h,←parts_wt h,a]
    have := s.weak j hj
    omega
end Superatom.Tableaux

namespace Superatom.Bins
open Tropical Signature Signature.Binary Tableaux Tableaux.Paper
variable {n p k : ℕ} {x y z : Tropical.Board} {μ : Rows.Content}

theorem realized_flip (s : Reflect n p y x) (h : Table n y) :
    Flip n p y x :=
  ((reflect_iff h.nonneg).mp s) ▸ (spin_correct h.nonneg n p)

theorem onStrip (h : Table n y) (room : p<n) (r : rotate n p y x) :
    Table n x ∧ wt x 0 n=wt y p n ∧
    (∀ j, j<p → wt x (j+1) n=wt y j n) ∧
    ∀ j, p<j → wt x j n=wt y j n ∧ bin n x j=bin n y j := by
  induction p generalizing y with
  | zero =>
    change y=x at r
    subst y
    exact ⟨h,rfl,fun j hj => False.elim ((Nat.not_lt_zero j) hj),fun _ _ => ⟨rfl,rfl⟩⟩
  | succ p ih =>
    obtain ⟨v,s,t⟩ := r
    have f := realized_flip s h
    obtain ⟨hx,a,b,c⟩ := ih (f.table h room) (by omega) t
    refine ⟨hx,a.trans (f.weight h.nonneg).1,?_,?_⟩
    · intro j hj
      by_cases eq : j=p
      · subst j
        exact (c (p+1) (by omega)).1.trans (f.weight h.nonneg).2
      exact (b j (by omega)).trans (f.other (by omega : j≠p ∧ j≠p+1) n)
    intro j hj
    have e : j≠p ∧ j≠p+1 := by omega
    obtain ⟨u,w⟩ := c j (by omega)
    exact ⟨u.trans (f.other e n),w.trans (untouched_bin f e)⟩

theorem strip_queue (a : Table n y) (b : Full n x) (room : p<n)
    (r : rotate n p y x) :
    Stream n (bin n x 0) (feed n x p) (columns n y p) (bin n y p) := by
  induction p generalizing y with
  | zero =>
    change y=x at r
    subst y
    exact .nil _
  | succ p ih =>
    obtain ⟨v,s,t⟩ := r
    have f := realized_flip s a
    have h := f.table a room
    have g := f.inverse a.nonneg
    have hp : p<n := by omega
    obtain ⟨_,e,_,tail⟩ := onStrip h hp t
    obtain ⟨w,unchanged⟩ := tail (p+1) (by omega)
    have ordered : wt v (p+1) n ≤ wt v p n := by
      rw [←w,←e]
      exact first_weight b room
    obtain ⟨_,contact⟩ := bus_of_flip g h.nonneg ordered
    rw [←unchanged] at contact
    have fe : feed n x (p+1)=feed n x p ++ [twist n (bin n x (p+1))] := by
      simp only [feed,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    have ce : columns n y (p+1)=columns n v p ++ [bin n y p] := by
      rw [←untouched_prefix g]
      simp only [columns,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [fe,ce]
    exact push (ih h hp t) contact

theorem strip_cells (h : Horizontal p k z y) :
    columns (p+1) y p=columns (p+1) z p := by
  unfold columns
  refine List.map_congr_left ?_
  intro j hj
  have lt := List.mem_range.mp hj
  funext i
  rw [←h.base]
  simp only [bin,cut,if_pos lt]

theorem realized_data (shape : Shape k (p+1) μ)
    (t : Table p z) (c : content p z=lower μ)
    (h : Horizontal p (μ 0) z y) (r : rotate (p+1) p y x) :
    Table (p+1) x ∧ content (p+1) x=μ := by
  obtain ⟨hy,base,massAtHead⟩ := (horizontal_iff t).mp h
  obtain ⟨hx,a,b,_⟩ := onStrip hy (show p<p+1 by omega) r
  refine ⟨hx,?_⟩
  funext j
  by_cases small : j<p+1
  · cases j with
    | zero =>
      rw [←parts_wt hx] at a
      omega
    | succ j =>
      have v := (b j (by omega)).trans (cut_wt hy (show j<p by omega)).symm
      rw [base,←parts_wt t,c,←parts_wt hx] at v
      unfold lower at v
      omega
  exact (content_end hx (by omega : p+1≤j)).trans (shape.late j (by omega)).symm

theorem realized_stream (shape : Shape k (p+1) μ)
    (t : Table p z) (c : content p z=lower μ)
    (h : Horizontal p (μ 0) z y) (r : rotate (p+1) p y x) :
    Full (p+1) x ∧ content (p+1) x=μ ∧
    Stream (p+1) (bin (p+1) x 0) (feed (p+1) x p) (columns (p+1) z p)
      (bin (p+1) y p) ∧
    Valid (p+1) (mass (p+1) (bin (p+1) x 0)) (feed (p+1) x p) := by
  obtain ⟨hx,e⟩ := realized_data shape t c h r
  have full := shape.full hx e
  have room := Nat.lt_succ_self p
  have stream := strip_queue ((horizontal_iff t).mp h).1 full room r
  rw [strip_cells h] at stream
  exact ⟨full,e,stream,feed_valid full room⟩

theorem credit_exact (hx : Table (p+1) x) (e : content (p+1) x=μ) :
    bin (p+1) x 0=(fun i => if i=0 then μ 0 else 0) := by
  funext i
  by_cases hi : i=0
  · subst i
    rw [if_pos rfl]
    have q (m : ℕ) : wt x 0 (m+1)=x (0,0) := by
      induction m with
      | zero => simp [wt]
      | succ m ih => rw [wt,ih,no_small hx (m+1) 0 (by omega),Int.add_zero]
    have t := parts_wt hx 0
    rw [e,q] at t
    simp only [bin,if_pos (show 0<p+1 by omega)]
    omega
  rw [if_neg hi]
  simp [bin,no_small hx i 0 (by omega)]

theorem physical_stream (shape : Shape k (p+1) μ)
    (t : Table p z) (c : content p z=lower μ)
    (h : Horizontal p (μ 0) z y) (r : rotate (p+1) p y x) :
    Stream (p+1) (fun i => if i=0 then μ 0 else 0)
      (feed (p+1) x p) (columns (p+1) z p) (bin (p+1) y p) ∧
    Valid (p+1) (μ 0) (feed (p+1) x p) := by
  obtain ⟨full,e,s,v⟩ := realized_stream shape t c h r
  rw [credit_exact full.toTable e] at s
  have a := mass_bin full.toTable 0 (Nat.le_refl (p+1))
  rw [←parts_wt full.toTable,e] at a
  have b : mass (p+1) (bin (p+1) x 0)=μ 0 := by omega
  rw [b] at v
  exact ⟨s,v⟩
end Superatom.Bins
