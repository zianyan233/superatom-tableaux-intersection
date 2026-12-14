import BMP.W85.U30B

namespace Superatom.Signature.Binary

def spell (d : Pair) : Bits := List.replicate d.1 false ++ List.replicate d.2 true

def mirror (A : Bits) := A.reverse.map Bool.not

def Reflected (A B : Bits) := ∃ X, Clean X ∧ Joint A B X (mirror X)
variable {i j k : ℕ} {A B C D U V W X Y : Bits} {d u e v : Pair}

theorem Reflected.unique (p : Reflected A B) (q : Reflected A C) : B=C := by
  obtain ⟨_,h,r⟩ := p
  obtain ⟨_,l,s⟩ := q
  exact r.unique h s l (congrArg mirror)

theorem spelling_length (d : Pair) : (spell d).length=size d := by
  simp only [spell,List.length_append,List.length_replicate,size]

theorem reversed (d : Pair) : mirror (spell d)=spell (d.2,d.1) := by
  simp [mirror,spell]

theorem spelled_equal (h : spell d=spell e) : d=e := by
  have l := congrArg (List.count false) h
  have r := congrArg (List.count true) h
  simp [spell,List.count_replicate] at l r
  exact Prod.ext l r

theorem clean_ones (n : ℕ) : Clean (List.replicate n true) := by
  induction n with
  | zero => intro i B h;cases h
  | succ n ih =>
    intro i B h
    rw [List.replicate_succ] at h
    cases n with
    | zero =>
      cases h with
      | later q => cases q
    | succ n =>
      rw [List.replicate_succ] at h
      cases h with
      | later q => exact ih _ _ q

theorem clean_spell (d : Pair) : Clean (spell d) := by
  obtain ⟨a,b⟩ := d
  unfold spell
  change Clean (List.replicate a false ++ List.replicate b true)
  induction a with
  | zero => exact clean_ones _
  | succ a ih =>
    intro i B h
    rw [List.replicate_succ,List.cons_append] at h
    cases h with
    | later q => exact ih _ _ q

theorem Peel.prefixed (p : Peel i A B) (U : Bits) :
    Peel (i+U.length) (U++A) (U++B) := by
  induction U with
  | nil => exact p
  | cons b U ih => exact .later ih

theorem Peel.extended (p : Peel i A B) (U : Bits) : Peel i (A++U) (B++U) := by
  induction p with
  | front => exact .front
  | later _ ih => exact .later ih

theorem Joint.prepend (p : Joint A B X Y) (U V : Bits) (e : U.length=V.length) :
    Joint (U++A) (V++B) (U++X) (V++Y) := by
  induction p with
  | done => exact .done _ _
  | pair l r _ ih =>
    have h := l.prefixed U
    rw [e] at h
    exact .pair h (r.prefixed V) ih

theorem Joint.follow (p : Joint A B X Y) (U V : Bits) :
    Joint (A++U) (B++V) (X++U) (Y++V) := by
  induction p with
  | done => exact .done _ _
  | pair l r _ ih => exact .pair (l.extended _) (r.extended _) ih

theorem Joint.trans (p : Joint A B X Y) (q : Joint X Y C D) : Joint A B C D := by
  induction p with
  | done => exact q
  | pair l r _ ih => exact .pair l r (ih q)

def window (A B : Bits) (q : ℕ) : Bits :=
  A ++ List.replicate q true ++ (List.replicate q false ++ B)

theorem window_step (A B : Bits) (q : ℕ) :
    Peel (0+(A++List.replicate q true).length) (window A B (q+1)) (window A B q) := by
  unfold window
  rw [List.replicate_succ' (a:=true),List.replicate_succ (a:=false),
    ←List.append_assoc A (List.replicate q true) [true],
    List.append_assoc (A++List.replicate q true) [true]]
  exact Peel.front.prefixed _

theorem window_cancel (h : A.length=C.length) (B D : Bits) (q : ℕ) :
    Joint (window A B q) (window C D q) (A++B) (C++D) := by
  induction q with
  | zero => simp only [window,List.replicate_zero,List.append_nil,List.nil_append];exact .done _ _
  | succ q ih =>
    have l := window_step A B q
    rw [List.length_append,h,←List.length_append] at l
    exact .pair l (window_step C D q) ih

def left (d u : Pair) := spell (d.1,d.2-u.1)

def right (d u : Pair) := spell (u.1-d.2,u.2)

theorem joined (d u : Pair) :
    spell d++spell u=window (left d u) (right d u) (bridge d u) := by
  have l : d.2-u.1+bridge d u=d.2 := by unfold bridge;omega
  have r : bridge d u+(u.1-d.2)=u.1 := by unfold bridge;omega
  have lp : left d u ++ List.replicate (bridge d u) true=spell d := by
    change (List.replicate d.1 false ++ List.replicate (d.2-u.1) true) ++ _ = _
    rw [List.append_assoc,List.replicate_append_replicate,l]
    rfl
  have rp : List.replicate (bridge d u) false ++ right d u=spell u := by
    change _ ++ (List.replicate (u.1-d.2) false ++ List.replicate u.2 true) = _
    rw [←List.append_assoc,List.replicate_append_replicate,r]
    rfl
  rw [window,lp,rp]

theorem reduced (d u : Pair) : left d u++right d u=spell (append d u) := by
  unfold left right spell append
  by_cases h : d.2≤u.1
  · rw [Nat.sub_eq_zero_of_le h,List.replicate_zero,List.append_nil,
      ←List.append_assoc,List.replicate_append_replicate,Nat.add_zero]
  have f : u.1≤d.2 := by omega
  rw [Nat.sub_eq_zero_of_le f,List.replicate_zero,List.nil_append,List.append_assoc,
    List.replicate_append_replicate,Nat.add_zero,Nat.add_comm (d.2-u.1)]

theorem join_words (s : size d=size e) (h : bridge d u=bridge e v) :
    Joint (spell d++spell u) (spell e++spell v) (spell (append d u)) (spell (append e v)) := by
  have l : (left d u).length=(left e v).length := by
    rw [left,left,spelling_length,spelling_length]
    change capacity d u=capacity e v
    have a := capacity_size d u
    have b := capacity_size e v
    omega
  rw [joined,joined,←reduced,←reduced,h]
  exact window_cancel l _ _ _
end Superatom.Signature.Binary

namespace Superatom.Signature.Binary
open Tropical

def restricted (x : Board) (j : ℕ) : ℕ → ℕ → Bits
  | _,0 => []
  | i,r+1 => restricted x j (i+1) r ++ spell (pair x j i)

structure Reflect (n j : ℕ) (x y : Board) : Prop where
  nonneg : ∀ a b, 0≤y (a,b)
  outside : ∀ a b, n≤a ∨ (b≠j ∧ b≠j+1) → y (a,b)=x (a,b)
  lengths : ∀ i, i<n → size (pair y j i)=size (pair x j i)
  cancel : Reflected (restricted x j 0 n) (restricted y j 0 n)
variable {n i j r t p q : ℕ} {x y z : Board}

theorem written_fill (h : Fill x y j i r t) :
    Joint (restricted x j i r) (restricted y j i r)
      (spell (sig x j i r)) (spell (sig y j i r)) := by
  induction r generalizing i t with
  | zero => exact .done _ _
  | succ r ih =>
    have f := h.2.2
    have w := ih f
    have l : bridge (sig x j (i+1) r) (pair x j i)=
        bridge (sig y j (i+1) r) (pair y j i) := by
      rw [f.reduced,h.2.1]
      exact (bridge_fixed _ _ _).symm
    rw [restricted,restricted,sig,sig]
    exact (w.follow _ _).trans (join_words f.sameSize.symm l)

theorem reflected (h : Flip n j x y) : Reflect n j x y := by
  refine ⟨h.nonneg,h.outside,fun i l => h.fill.cell (Nat.zero_le i) (by omega),?_⟩
  refine ⟨spell (sig x j 0 n),clean_spell _,?_⟩
  have t : sig y j 0 n=((sig x j 0 n).2,(sig x j 0 n).1) := by
    rw [h.fill.reduced]
    apply Prod.ext
    · rfl
    change size (sig x j 0 n)-(sig x j 0 n).2=(sig x j 0 n).1
    rw [size,Nat.add_sub_cancel]
  rw [reversed,←t]
  exact written_fill h.fill

theorem read_back (h : restricted y j i r=restricted z j i r)
    (l : ∀ a, i≤a → a<i+r → size (pair y j a)=size (pair z j a))
    (low : i≤q) (hi : q<i+r) : pair y j q=pair z j q := by
  induction r generalizing i with
  | zero => omega
  | succ r ih =>
    rw [restricted,restricted] at h
    have s : (spell (pair y j i)).length=(spell (pair z j i)).length := by
      rw [spelling_length,spelling_length]
      exact l i le_rfl (by omega)
    obtain ⟨u,v⟩ := List.append_inj' h s
    by_cases e : q=i
    · subst q
      exact spelled_equal v
    exact ih u (fun a b c => l a (by omega) (by omega)) (by omega) (by omega)

theorem Reflect.unique (h : Reflect n j x y) (g : Reflect n j x z) : y=z := by
  funext u
  obtain ⟨a,b⟩ := u
  by_cases e : n≤a ∨ (b≠j ∧ b≠j+1)
  · exact (h.outside a b e).trans (g.outside a b e).symm
  have eq := read_back (h.cancel.unique g.cancel)
    (fun i _ t => (h.lengths i (by omega)).trans (g.lengths i (by omega)).symm)
    (Nat.zero_le a) (by omega)
  have p := h.nonneg a b
  have f := g.nonneg a b
  rcases (show b=j ∨ b=j+1 by omega) with s|s
  · subst b
    have t := congrArg Prod.fst eq
    change (y (a,j)).toNat=(z (a,j)).toNat at t
    omega
  subst b
  have t := congrArg Prod.snd eq
  change (y (a,j+1)).toNat=(z (a,j+1)).toNat at t
  omega

theorem reflect_iff (nn : ∀ a b, 0≤x (a,b)) :
    Reflect n j x y ↔ spin n j x=y := by
  have v := reflected (spin_correct nn n j)
  exact ⟨v.unique,fun e => e ▸ v⟩

def rotate (n : ℕ) : ℕ → Board → Board → Prop
  | 0,x,y => x=y
  | p+1,x,y => ∃ u, Reflect n p x u ∧ rotate n p u y
end Superatom.Signature.Binary

namespace Superatom.Rows.Insert

inductive Knuth : List ℕ → List ℕ → Prop
  | same (u) : Knuth u u
  | swap {u v} : Knuth u v → Knuth v u
  | chain {u v w} : Knuth u v → Knuth v w → Knuth u w
  | left (s) {u v} : Knuth u v → Knuth (s++u) (s++v)
  | right {u v} : Knuth u v → ∀ s, Knuth (u++s) (v++s)
  | low {a b c} : a≤b → b<c → Knuth [a,c,b] [c,a,b]
  | high {a b c} : a<b → b≤c → Knuth [b,c,a] [b,a,c]
end Superatom.Rows.Insert

namespace Superatom.Rows.Paper

def prefixLine (w : ℕ) (u : Row) : Row := fun j =>
  min w (count u (j+1)) - min w (count u j)

def slices (μ : Content) : ℕ → List Row → List Row
  | _, [] => []
  | i, u::A => prefixLine (μ i) u :: slices μ (i+1) A

def shifted (μ : Content) : ℕ → ℕ → ℕ → Row
  | _, _, 0 => fun _ => 0
  | i, b, m+1 => fun j =>
      (if j=b then μ i else 0) + shifted μ (i+1) (b+1) m j
end Superatom.Rows.Paper

namespace Superatom.Rows.Paper
open _root_.Superatom.Rows.Insert

def Represents (n : ℕ) (w : List ℕ) (l : ℕ) (U : List Row) :=
  U.length=l ∧ bounded n U ∧ Straight U ∧ Knuth w (reading n U)

def residuals (μ : Content) : ℕ → List Row → List Row
  | _, [] => []
  | i, u::A => (fun j => u j-prefixLine (μ i) u j) :: residuals μ (i+1) A

def Rectifies (n : ℕ) (μ : Content) (i : ℕ) (A B U : List Row) :=
  Represents n (reading n (residuals μ i A) ++ reading n B) (A.length+B.length) U

def HasWidths (n : ℕ) (μ : Content) : ℕ → List Row → Prop
  | _, [] => True
  | i, a::A => count a n=μ i ∧ HasWidths n μ (i+1) A

def exactBlock (n : ℕ) (μ : Content) (i : ℕ) (A : List Row) :=
  Straight (slices μ i A) ∧ HasWidths n μ i (slices μ i A) ∧
  ∃ b, ∀ j, total (slices μ i A) j=shifted μ i b A.length j

def classFilter (n : ℕ) (μ : Content) : ℕ → List Row → List ℕ → Prop
  | _, R, [] => ∀ j, total R j=0
  | i, R, m::ms =>
      m ≤ R.length ∧ exactBlock n μ i (R.take m) ∧
        ∃ U, Rectifies n μ i (R.take m) (R.drop m) U ∧ classFilter n μ (i+m) U ms
end Superatom.Rows.Paper

namespace Superatom.Tableaux.Paper
open Tropical Rows

structure Horizontal (p m : ℕ) (z y : Board) : Prop where
  base : cut p y=z
  append_nonneg : ∀ i, 0≤y (i,p)
  last_row : ∀ i, p+1≤i → y (i,p)=0
  alphabet : ∀ i j, p<j → y (i,j)=0
  size : wt y p (p+1)=(m:ℤ)
  separate : ∀ i, row y (i+1) (p+1) ≤ row z i p
variable {p n k m : ℕ} {μ : Content} {x y z : Board}

theorem Horizontal.start (h : Horizontal p m z y) {j : ℕ} (l : j≤p) (i : ℕ) :
    row y i j = row z i j := by
  rw [←h.base,cut_row,min_eq_left l]

theorem Horizontal.over (h : Horizontal p m z y) {j : ℕ} (l : p<j) (i : ℕ) :
    row y i j = row y i (p+1) := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : j=p
    · rw [e]
    rw [row,h.alphabet i j (by omega),Int.add_zero]
    exact ih (by omega)

theorem horizontal_iff (hz : Table p z) :
    Horizontal p m z y ↔ Table (p+1) y ∧ cut p y=z ∧ wt y p (p+1)=(m:ℤ) := by
  constructor
  · intro h
    have same (i j : ℕ) (lt : j<p) : y (i,j)=z (i,j) := by
      rw [←h.base]
      exact (if_pos lt).symm
    refine ⟨⟨?_,?_,?_⟩,h.base,h.size⟩
    · intro i j
      rcases lt_trichotomy j p with l|rfl|g
      · rw [same i j l]
        exact hz.nonneg i j
      · exact h.append_nonneg i
      exact Int.le_of_eq (h.alphabet i j g).symm
    · intro i j bad
      rcases lt_trichotomy j p with l|rfl|g
      · rw [same i j l]
        exact hz.bounded i j (.inl (by omega))
      · exact h.last_row i (by omega)
      exact h.alphabet i j g
    intro i j
    by_cases lt : j<p
    · rw [h.start (by omega : j+1≤p),h.start (by omega : j≤p)]
      exact hz.interlace i j
    rw [h.over (by omega : p<j+1)]
    apply Int.le_trans (h.separate i)
    by_cases e : j=p
    · subst j; exact Int.le_of_eq (h.start (Nat.le_refl p) i).symm
    rw [h.over (by omega : p<j),row_step y i p,h.start le_rfl]
    have a := h.append_nonneg i
    omega
  rintro ⟨hy,rfl,e⟩
  refine ⟨rfl,fun i => hy.nonneg i p,
    fun i hi => hy.bounded i p (.inl hi),
    fun i j hj => hy.bounded i j (.inr hj),e,?_⟩
  intro i
  rw [cut_row,min_self]
  exact hy.interlace i p
end Superatom.Tableaux.Paper

namespace Superatom.Tableaux.Paper
open Rows Tropical

def HookSplit (k : ℕ) (μ : Content) : ℕ → ℕ → List ℕ → Prop
  | _,p,[] => p=0
  | i,p,m::ms => 0<m ∧ m≤p ∧ μ i+m-1≤k ∧ (m<p → μ i+m-1=k) ∧
      HookSplit k μ (i+m) (p-m) ms

def paperAtom (k : ℕ) : ℕ → Content → Board → Prop
  | 0,_,x => ∀ i j, x (i,j)=0
  | p+1,μ,x =>
      (∃ ms, HookSplit k μ 0 (p+1) ms ∧
        Rows.Paper.classFilter (p+1) μ 0 (rows (p+1) x) ms) ∧
      ∃ z y, paperAtom k p (lower μ) z ∧ Horizontal p (μ 0) z y ∧
        Signature.Binary.rotate (p+1) p y x
variable {n k p i m : ℕ} {μ : Content} {x y z : Board} {ms : List ℕ}

theorem hook_iff (cap : ∀ j, μ j≤k) :
    HookSplit k μ i p ms ↔ Split k μ i p ms := by
  induction ms generalizing i p with
  | nil =>
    rw [HookSplit]
    constructor
    · rintro rfl
      exact .empty _
    intro h
    cases h
    rfl
  | cons m ms ih =>
    have c := cap i
    rw [HookSplit,ih]
    constructor
    · rintro ⟨a,b,u,v,w⟩
      have e : m=width k μ i p := by
        unfold width
        by_cases q : m<p
        · have z := v q
          omega
        omega
      subst m
      exact .step (by omega) w
    intro h
    cases h with
    | step pos past =>
      have s := width_size k μ i p pos
      refine ⟨s.1,s.2,?_,?_,past⟩
      · unfold width
        omega
      unfold width
      intro l
      omega
end Superatom.Tableaux.Paper
