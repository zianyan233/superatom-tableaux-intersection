import BMP.W85.U39

namespace Superatom.Bins
variable {n i j : ℕ} {a b d : Vec}

theorem ne_n (hn : 2≤n) (hi : i<n) : nxt n i≠i := by
  unfold nxt
  split <;> omega
end Superatom.Bins

namespace Superatom.Bins
variable {n i : ℕ} {a b d u v c : Vec}

theorem Bus.base (s : Bus n d a v c u) (h : Fits n d a) :
    v=a ∧ c=rem n d a := by
  have le : ∀ i<n, a i≤v i := by
    intro i hi
    have x := s.lower hi
    have y := h i hi
    omega
  have eq : v=a := by
    funext i
    by_cases hi : i<n
    · have x := at_mass le hi
      have y := le i hi
      have z := s.sums.1
      omega
    exact (s.outside i (by omega)).1
  refine ⟨eq,?_⟩
  funext i
  by_cases hi : i<n
  · have z := s.debit i hi
    rw [eq] at z
    have h' := h i hi
    simp only [rem,if_pos hi]
    omega
  simpa only [rem,if_neg hi] using (s.outside i (by omega)).2
variable {x y : Board} {f : Vec}

theorem Stream.length (s : Stream n d x y f) : y.length=x.length := by
  induction s with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem Stream.fixed (s : Stream n d x y f) : Peak n d x ↔ y=x := by
  induction s with
  | nil => exact ⟨fun _ => rfl,fun _ _ _ => Nat.zero_le _⟩
  | @cons d a v c u f b z h _ ih =>
    rw [peak_cons,List.cons.injEq]
    constructor
    · rintro ⟨p,q⟩
      obtain ⟨eq,e⟩ := h.base p
      rw [←e] at q
      exact ⟨eq,ih.mp q⟩
    · rintro ⟨eq,g⟩
      have p : Fits n d a := by
        intro j hj
        rw [←eq]
        exact h.room j hj
      obtain ⟨_,e⟩ := h.base p
      exact ⟨p,by rw [←e];exact ih.mpr g⟩

theorem Stream.string (s : Stream n d x y f) (hi : i<n) :
    eps n (nxt n i) (y++[f])=d (nxt n i)+(eps n i x-d i) := by
  induction s with
  | nil => simp [eps]
  | @cons d a v c u f b z h _ ih =>
    simp only [List.cons_append,eps,ih,pn hi]
    have z₁ := h.debit _ (nx hi)
    rw [pn hi] at z₁
    have z₂ := h.debit _ hi
    have z₃ := h.lower hi
    have z₄ := h.room _ hi
    have z₅ := h.room _ (nx hi)
    by_cases q : v (nxt n i)<d (nxt n i)
    · have eq := h.complete hi q
      omega
    omega
end Superatom.Bins

namespace Superatom.Bins

inductive Contact (n i : ℕ) : Vec → Board → Vec → Board → Prop
  | supply {d : Vec} {x : Board} : eps n i x≤d i → 0<d (nxt n i) →
      Contact n i d x (transfer n (nxt n i) d) x
  | body {d : Vec} {x y : Board} : d i<eps n i x → Up n i x y →
      Contact n i d x d y
variable {n i : ℕ} {a d v c u f g : Vec} {x y z : Board}

theorem head_low (s : Bus n d a v c u) (b : Stream n c x y f) (hi : i<n)
    (small : eps n i (a::x)≤d i) (q : v (nxt n i)=d (nxt n i)) :
    eps n (nxt n i) (y++[f])≤v i := by
  have e := s.debit _ (nx hi)
  rw [pn hi] at e
  have r := s.debit _ hi
  have h := s.lower hi
  rw [eps] at small
  rw [b.string hi]
  omega

theorem head_free (s : Bus n d a v c u) (b : Stream n c x y f) (hi : i<n)
    (small : eps n i (a::x)≤d i) (q : v (nxt n i)<d (nxt n i)) :
    v i<eps n (nxt n i) (y++[f]) ∧ eps n i x≤c i ∧ 0<c (nxt n i) := by
  have e := s.debit _ (nx hi)
  rw [pn hi] at e
  have r := s.debit _ hi
  have h := s.complete hi q
  rw [eps] at small
  rw [b.string hi]
  omega

theorem head_transfer (s : Bus n d a v c u) (b : Stream n c x y f) (hi : i<n)
    (large : d i<eps n i (a::x)) (first : eps n i x≤a (prev n i)) :
    v i<eps n (nxt n i) (y++[f]) ∧ eps n i x≤c i ∧ 0<c (nxt n i) ∧ d i<a i := by
  have e := s.debit _ (nx hi)
  rw [pn hi] at e
  have r := s.debit _ hi
  have h := s.room _ hi
  have q := s.room _ (nx hi)
  rw [eps] at large
  rw [b.string hi]
  omega

theorem head_later (s : Bus n d a v c u) (b : Stream n c x y f) (hi : i<n)
    (large : d i<eps n i (a::x)) (later : a (prev n i)<eps n i x) :
    v i<eps n (nxt n i) (y++[f]) ∧ c i<eps n i x := by
  have e := s.debit _ (nx hi)
  rw [pn hi] at e
  have r := s.debit _ hi
  have h := s.lower hi
  have q := s.room _ (nx hi)
  rw [eps] at large
  rw [b.string hi]
  omega

theorem Stream.cross (s : Stream n d x y f) (hn : 2≤n) (hi : i<n)
    {e : Vec} {t : Board} (r : Contact n i d x e t) :
    ∃ y' f', Stream n e t y' f' ∧ Up n (nxt n i) (y++[f]) (y'++[f']) := by
  induction s generalizing e t with
  | nil d =>
    cases r with
    | supply _ pos => exact ⟨[],_,.nil _,.here (by simp [eps]) pos⟩
    | body _ u => cases u
  | @cons d a v c u f b z h trail ih =>
    cases r with
    | supply le pos =>
      by_cases q : v (nxt n i)<d (nxt n i)
      · obtain ⟨later,cond,alive⟩ := head_free h trail hi le q
        have ai : a i≤d i := by rw [eps] at le;omega
        obtain ⟨y',f',rest,p⟩ := ih (.supply cond alive)
        exact ⟨v::y',f',.cons (h.raise_free hn hi ai q) rest,
          .later (by rw [pn hi]; exact later) p⟩
      have eq := le_antisymm (h.room _ (nx hi)) (le_of_not_gt q)
      have under := head_low h trail hi le eq
      exact ⟨transfer n (nxt n i) v::z,f,.cons (h.raise_full hn hi pos eq) trail,
        .here (by rw [pn hi];exact under) (by omega)⟩
    | body large p =>
      cases p with
      | here head _ =>
        obtain ⟨later,cond,alive,more⟩ := head_transfer h trail hi large head
        obtain ⟨y',f',rest,q⟩ := ih (.supply cond alive)
        exact ⟨v::y',f',.cons (h.raise_short hn hi more) rest,
          .later (by rw [pn hi];exact later) q⟩
      | later head move =>
        obtain ⟨later,cond⟩ := head_later h trail hi large head
        obtain ⟨y',f',rest,q⟩ := ih (.body cond move)
        exact ⟨v::y',f',.cons h rest,.later (by rw [pn hi];exact later) q⟩
end Superatom.Bins

namespace Superatom.Bins
variable {n i : ℕ} {a d v f g : Vec} {x y z : Board}

theorem eps_tail (n i : ℕ) (x : Board) (f : Vec) :
    eps n i x≤eps n i (x++[f]) := by
  induction x with
  | nil => exact Nat.zero_le _
  | cons a b ih =>
    simp only [List.cons_append,eps]
    omega

theorem last_drop (h : y.length=x.length) (e : y++[g]=x++[f]) : y=x := by
  have p := congrArg (List.take x.length) e
  rw [List.take_left,←h,List.take_left] at p
  exact p

theorem Up.project (len : y.length=x.length) (u : Up n i (x++[f]) (y++[g])) :
    y=x ∨ (Up n i x y ∧ eps n i x=eps n i (x++[f])) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact .inl rfl
    | cons => simp at len
  | cons a b ih =>
    cases y with
    | nil => simp at len
    | cons v c =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.cons_append] at u
      rcases u.inspect with ⟨e,p,rfl,last⟩ | ⟨e,w,rfl⟩
      · have s := eps_tail n i b f
        have eq := last_drop len last
        subst c
        refine .inr ⟨.here (by omega) p,?_⟩
        simp only [List.cons_append,eps]
        omega
      rcases ih len w with eq | ⟨z,q⟩
      · subst c;exact .inl rfl
      refine .inr ⟨.later (by omega) z,?_⟩
      simp only [List.cons_append,eps,q]

theorem Stream.transport (s : Stream n d x y f) (hn : 2≤n) (hi : i<n)
    (large : d i<eps n i x) (u : Up n i x z) :
    ∃ y' f', Stream n d z y' f' ∧
      (y'=y ∨ (d (nxt n i)<eps n (nxt n i) y ∧ Up n (nxt n i) y y')) := by
  obtain ⟨y',f',r,t⟩ := s.cross hn hi (.body large u)
  have same : y'.length=y.length := r.length.trans (u.length.trans s.length.symm)
  refine ⟨y',f',r,?_⟩
  rcases t.project same with eq|⟨w,e⟩
  · exact .inl eq
  refine .inr ⟨?_,w⟩
  rw [e,s.string hi]
  omega

theorem Walk.transport (w : Walk n d x z) (s : Stream n d x y f) (hn : 2≤n) :
    ∃ y' f', Stream n d z y' f' ∧ Walk n d y y' := by
  induction w generalizing y f with
  | done => exact ⟨_,_,s,.done _⟩
  | front hi large u _ ih =>
    obtain ⟨t,g,k,e⟩ := s.transport hn hi large u
    obtain ⟨y',f',r,p⟩ := ih k
    refine ⟨_,_,r,?_⟩
    rcases e with eq|⟨a,b⟩
    · subst t;exact p
    exact .front (nx hi) a b p

theorem Stream.join (s : Stream n d x y f) (hn : 2≤n) (h : Valid n (mass n d) x) :
    ∃ z, Peak n d z ∧ Walk n d x z ∧ Walk n d y z := by
  obtain ⟨z,r,hz⟩ := normalize hn x d h
  obtain ⟨z',_,k,p⟩ := r.transport s hn
  have e := k.fixed.mp hz
  subst z'
  exact ⟨z,hz,r,p⟩

def Closed (n : ℕ) (d : Vec) (Y : Board → Prop) :=
  ∀ i<n, ∀ x y, d i<eps n i x → Up n i x y → (Y x ↔ Y y)

theorem Closed.path {Y : Board → Prop} (h : Closed n d Y)
    (w : Walk n d x y) : Y x ↔ Y y := by
  induction w with
  | done => exact Iff.rfl
  | front hi le u _ ih => exact (h _ hi _ _ le u).trans ih

theorem Stream.invariant (s : Stream n d x y f) (hn : 2≤n)
    (h : Valid n (mass n d) x) {Y : Board → Prop} (c : Closed n d Y) :
    Y x ↔ Y y := by
  obtain ⟨_,_,a,b⟩ := s.join hn h
  exact (c.path a).trans (c.path b).symm
end Superatom.Bins

namespace Superatom.Tropical
variable {I J K : Type}

def eval (x : Vec I) : Expr I → ℤ
  | .zero => 0
  | .input i => x i
  | .add a b => eval x a + eval x b
  | .sub a b => eval x a - eval x b
  | .top a b => max (eval x a) (eval x b)

def compute (A : Program I J) (x : Vec I) : Vec J := fun j => eval x (A j)
end Superatom.Tropical

namespace Superatom.Tropical
variable {x y : Board} {n a : ℕ} {m : ℤ}

structure Rotation (n : ℕ) (F G : Transform) : Prop where
  forward : ∀ x, Table n x → Table n (compute F x)
  backward : ∀ x, Table n x → Table n (compute G x)
  inverse : ∀ x, Table n x → compute G (compute F x) = x
  rev_inverse : ∀ x, Table n x → compute F (compute G x) = x
  cycle_head : ∀ x, Table n x → wt (compute G x) 0 n = wt x (n-1) n
  cycle_tail : ∀ x, Table n x → ∀ j, j+1<n → wt (compute G x) (j+1) n = wt x j n
end Superatom.Tropical

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x : Board} {p n : ℕ} {F G : Transform}

theorem content_positive (h : Full n x) {j : ℕ} (hj : j<n) :
    0<content n x j := by
  have q := h.positive j hj
  rw [←parts_wt h.toTable] at q
  omega

theorem content_weak (h : Full n x) {j : ℕ} (hj : j+1<n) :
    content n x (j+1) ≤ content n x j := by
  have q := h.weak j hj
  rw [←parts_wt h.toTable,←parts_wt h.toTable] at q
  omega
end Superatom.Tableaux

namespace Superatom.Tableaux
open Tropical Rows Circuit
variable {x y z : Board} {p n k : ℕ} {F G : Transform}

def down (p : ℕ) (F : Transform) (x : Board) := cut p (compute F x)

theorem down_wt (rot : Rotation (p+1) F G) (h : Table (p+1) x)
    {j : ℕ} (hj : j<p) : wt (down p F x) j p = wt x (j+1) (p+1) := by
  have a := rot.cycle_tail _ (rot.forward x h) j (by omega)
  rw [rot.inverse _ h] at a
  exact (cut_wt (rot.forward _ h) hj).trans a.symm

theorem down_full (rot : Rotation (p+1) F G) (h : Full (p+1) x) :
    Full p (down p F x) := by
  refine ⟨cut_table (rot.forward _ h.toTable),?_,?_⟩
  · intro j hj
    rw [down_wt rot h.toTable hj]
    exact h.positive _ (by omega)
  · intro j hj
    rw [down_wt rot h.toTable hj,down_wt rot h.toTable (by omega : j<p)]
    exact h.weak (j+1) (by omega)

theorem down_content (rot : Rotation (p+1) F G) (h : Full (p+1) x) (j : ℕ) :
    content p (down p F x) j = content (p+1) x (j+1) := by
  have a := (down_full rot h).toTable
  by_cases s : j<p
  · have q := parts_wt a j
    rw [down_wt rot h.toTable s,←parts_wt h.toTable] at q
    omega
  rw [content_end a (by omega : p ≤ j),content_end h.toTable (by omega : p+1 ≤ j+1)]
end Superatom.Tableaux

namespace Superatom.Bins
open Tableaux Tropical Rows
variable {n p k : ℕ} {d f : Bins.Vec} {ds ts : List ℕ}
  {A B : Bins.Board} {z : Tropical.Board} {μ : Content}

theorem Stream.process_strict (s : Stream n d A B f) (hn : 2≤n)
    (deep : gateDeep n) (v : Valid n (mass n d) A) (t : Typed n ds B)
    (short : ds.length<n) (g : stops n ts) (len : ds.length=ts.length)
    (more : ds.sum<d 0) : process n A ts ↔ process n B ts := by
  have stable : Closed n d (Typed n ds) := by
    intro i hi U V _ m
    exact ⟨fun q => q.rise m hn hi,fun q => q.fall m hn hi⟩
  have chk : Closed n d (fun U => Typed n ds U ∧ process n U ts) := by
    intro i hi U V e m
    have w : 0<i ∨ ds.sum<eps n i V := by
      have step := m.shift hn hi
      by_cases iz : i=0
      · subst i
        exact .inr (by omega)
      exact .inl (by omega)
    exact ⟨fun j => ⟨j.1.rise m hn hi,(deep j.1 hi short m w g len).mp j.2⟩,
      fun j => ⟨j.1.fall m hn hi,(deep (j.1.fall m hn hi) hi short m w g len).mpr j.2⟩⟩
  have left := (s.invariant hn v stable).mpr t
  have eq := s.invariant hn v chk
  exact ⟨fun a => (eq.mp ⟨left,a⟩).2,fun b => (eq.mpr ⟨t,b⟩).2⟩

theorem Stream.column_strict (s : Stream (p+1) d A (columns (p+1) z p) f)
    (hp : 1≤p) (deep : gateDeep (p+1)) (v : Valid (p+1) (mass (p+1) d) A)
    (t : Table p z) (c : content p z=μ) (shape : Shape k p μ)
    (b : Bounded ts) (len : ts.length=p) (more : μ 0<d 0) :
    passes (p+1) ts A ↔ passes (p+1) ts (columns (p+1) z p) := by
  have hn : 2≤p+1 := by omega
  obtain ⟨ds,u,a,r⟩ := entry_columns t c shape
  have g : stops (p+1) ts := by
    intro j hj
    have := b.small j hj
    omega
  have w := s.process_strict hn deep v u (by omega) g (a.trans len.symm) (by omega)
  have right : ts.length=(columns (p+1) z p).length := by
    rw [columns,List.length_map,List.length_range,len]
  have left := right.trans s.length
  rw [process_exact hn g left,process_exact hn g right,band_sheet,band_sheet] at w
  exact w
end Superatom.Bins

namespace Superatom.Bins
open Tableaux Rows Tropical Circuit
variable {p n k : ℕ} {μ : Content} {x : Tropical.Board} {h : Schedule}

theorem leading_mass (s : Table (p+1) x) :
    (bin (p+1) x 0 0 : ℤ)=wt x 0 (p+1) := by
  have all (t : ℕ) : wt x 0 (t+1)=x (0,0) := by
    induction t with
    | zero => simp [wt]
    | succ t ih =>
      rw [wt,ih,no_small s (t+1) 0 (by omega),Int.add_zero]
  rw [all]
  have := s.nonneg 0 0
  simp only [bin,if_pos (by omega : 0<p+1)]
  omega

theorem local_shape (s : Full n x) : Shape (content n x 0) n (content n x) := by
  refine ⟨?_,fun j hj => content_positive s hj,fun j hj => content_weak s hj,
    fun j hj => content_end s.toTable hj⟩
  intro j hj
  have e := first_weight s hj
  rw [←parts_wt s.toTable,←parts_wt s.toTable] at e
  omega
end Superatom.Bins

namespace Superatom.Bins
open Tableaux Rows Tropical Circuit
variable {p : ℕ} {x : Tropical.Board} {ts : List ℕ} {F G : Transform} {f : Bins.Vec}

theorem intact_columns (p : ℕ) (x : Tropical.Board) :
    columns (p+1) (cut p x) p = columns (p+1) x p := by
  unfold columns
  apply List.map_congr_left
  intro j hj
  have e := List.mem_range.mp hj
  funext i
  simp only [bin,cut,if_pos e]

theorem strict_move (hp : 1≤p) (deep : gateDeep (p+1)) (rot : Rotation (p+1) F G)
    (hx : Full (p+1) x) (lt : wt x 1 (p+1)<wt x 0 (p+1))
    (s : Stream (p+1) (bin (p+1) x 0) (feed (p+1) x p)
      (columns (p+1) (compute F x) p) f)
    (b : Bounded ts) (len : ts.length=p) :
    passes (p+1) ts (feed (p+1) x p) ↔
      passes (p+1) ts (columns (p+1) (compute F x) p) := by
  have e : columns (p+1) (down p F x) p=columns (p+1) (compute F x) p :=
    intact_columns _ _
  have more : lower (content (p+1) x) 0<bin (p+1) x 0 0 := by
    have a := parts_wt hx.toTable 1
    have h := leading_mass hx.toTable
    change content (p+1) x 1<_
    omega
  rw [←e] at s ⊢
  exact s.column_strict hp deep (feed_valid hx (Nat.lt_succ_self p))
    (down_full rot hx).toTable (funext (down_content rot hx)) (local_shape hx).tail b len more
end Superatom.Bins
