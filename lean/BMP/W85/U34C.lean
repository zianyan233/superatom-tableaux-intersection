import BMP.W85.U34B

namespace Superatom.Rows.Insert

def top : List Row → Row
  | [] => nilRow
  | a::_ => a

def excess (n m : ℕ) : List Row → ℕ
  | [] => 0
  | a::B => (count a n-m)+excess n m B

def tier (n : ℕ) : ℕ → List Row → ℕ
  | 0,B => count (top B) n
  | _+1,[] => 0
  | k+1,_::B => tier n k B

def profile (n : ℕ) : ℕ → List Row → ℕ
  | 0,_ => 0
  | _+1,[] => 0
  | k+1,a::B => count a n+profile n k B
variable {n k m r x : ℕ} {B : List Row} {a : Row} {s : Slots} {u v : List ℕ}

theorem top_zero (n : ℕ) : count nilRow n=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [count_step,ih,nil_read]

theorem next_row (z : Straight (a::B)) : Above a (top B) ∧ Straight B := by
  cases B with
  | nil =>
    refine ⟨?_,True.intro⟩
    intro j
    rw [top,top_zero]
    exact Nat.zero_le _
  | cons => exact z

theorem Above_size {b : Row} (z : Above a b) (n : ℕ) : count b n≤count a n :=
  le_trans (count_mono b (Nat.le_succ n)) (z n)

theorem no_excess (z : Straight B) (l : count (top B) n≤m) : excess n m B=0 := by
  induction B with
  | nil => rfl
  | cons a B ih =>
    obtain ⟨u,v⟩ := next_row z
    change count a n≤m at l
    rw [excess,ih v (le_trans (Above_size u _) l),Nat.sub_eq_zero_of_le l]

theorem tier_bound (z : Straight B) (n k : ℕ) : tier n k B≤count (top B) n := by
  induction k generalizing B with
  | zero => exact le_rfl
  | succ k ih =>
    cases B with
    | nil => exact Nat.zero_le _
    | cons a B =>
      obtain ⟨u,v⟩ := next_row z
      exact le_trans (ih v) (Above_size u _)

theorem tier_identity (z : Straight B) (n k : ℕ) :
    k*tier n k B + excess n (tier n k B) B=profile n k B := by
  induction k generalizing B with
  | zero =>
    rw [tier,profile,Nat.zero_mul,Nat.zero_add]
    exact no_excess z le_rfl
  | succ k ih =>
    cases B with
    | nil => simp [tier,excess,profile]
    | cons a B =>
      obtain ⟨u,v⟩ := next_row z
      have l := le_trans (tier_bound v n k) (Above_size u n)
      have eq := ih v
      rw [tier,profile,excess,Nat.succ_mul]
      omega

theorem pay_table (k m n : ℕ) (z : Straight B) :
    ∀ w q, Pack k nilRow (reading n B++w) q →
      ∃ t d, Pack k t w d ∧ q≤score k m (top B) t+excess n m B+d := by
  induction B with
  | nil =>
    intro w q u
    exact ⟨nilRow,q,u,by omega⟩
  | cons a B ih =>
    intro w q p
    obtain ⟨u,v⟩ := next_row z
    rw [reading,List.append_assoc] at p
    obtain ⟨s,r,h,bnd⟩ := ih v _ _ p
    obtain ⟨t,d,y,c⟩ := pay_row (k:=k) (m:=m) u n s w r h
    rw [ledger_begin] at c
    have g := ledger_end k m (count a n) t u
    refine ⟨t,d,y,?_⟩
    rw [top,excess]
    omega

theorem Pack.ceiling (z : Straight B) (h : Pack k nilRow (reading n B) r) :
    r≤profile n k B := by
  have e : Pack k nilRow (reading n B++[]) r := by rw [List.append_nil];exact h
  obtain ⟨s,d,rst,b⟩ := pay_table k (tier n k B) n z [] r e
  cases rst
  have g := score_max k (tier n k B) (top B) s
  have y := tier_identity z n k
  omega

theorem Pack.ignore (k : ℕ) (s : Slots) (u : List ℕ) : Pack k s u 0 := by
  induction u with
  | nil => exact .nil _
  | cons _ _ ih => exact .skip ih

theorem Pack.free (h : Pack k s u r) (idle : s k=0)
    (next : ∀ t : Slots, t k=0 → Pack (k+1) t v m) :
    Pack (k+1) s (u++v) (r+m) := by
  induction h with
  | nil =>
    rw [Nat.zero_add]
    exact next _ idle
  | skip _ ih => exact .skip (ih idle)
  | @useAt s x w r i hi l _ ih =>
    rw [show r+1+m=r+m+1 by omega]
    refine .useAt (by omega : i<k+1) l (ih ?_)
    rw [read_other _ _ (by omega : k≠i),idle]

theorem Pack.copies (d : ℕ) (ready : s k≤x)
    (next : ∀ t : Slots, t k≤x+1 → Pack (k+1) t v r) :
    Pack (k+1) s (List.replicate d x++v) (d+r) := by
  induction d generalizing s with
  | zero =>
    rw [Nat.zero_add]
    exact next _ (by omega)
  | succ d ih =>
    rw [List.replicate_succ,List.cons_append,show d+1+r=d+r+1 by omega]
    exact .useAt (Nat.lt_succ_self k) ready (ih (by rw [read_same]))

theorem Pack.row (n : ℕ) (a : Row) (ready : s k=0) :
    ∀ w r, (∀ t : Slots, t k≤n → Pack (k+1) t w r) →
      Pack (k+1) s (written a n++w) (count a n+r) := by
  induction n with
  | zero =>
    intro w q f
    rw [count,Nat.zero_add]
    exact f s (le_of_eq ready)
  | succ n ih =>
    intro w q f
    rw [written,List.append_assoc,count_step,Nat.add_assoc]
    exact ih _ _ (fun t e => Pack.copies (a n) e f)

theorem attain (n k : ℕ) (B : List Row) : Pack k nilRow (reading n B) (profile n k B) := by
  induction k generalizing B with
  | zero => exact Pack.ignore _ _ _
  | succ k ih =>
    cases B with
    | nil => exact .nil _
    | cons a B =>
      rw [reading,profile,Nat.add_comm (count a n)]
      apply (ih B).free (nil_read k)
      intro t e
      have q := Pack.row n a e [] 0 (fun _ _ => Pack.nil _)
      rw [List.append_nil,Nat.add_zero] at q
      exact q
end Superatom.Rows.Insert

namespace Superatom.Rows.Insert
variable {x y n : ℕ} {a b : Row} {u w : List ℕ} {A B : List Row}

theorem written_same (a : Row) (small : n≤x) : written (put a x) n=written a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [written,written,ih (by omega),put_read,if_neg (by omega : n≠x),Nat.add_zero]

theorem written_last (h : Late a x) (lt : x<n) :
    written (put a x) n=written a n++[x] := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [written,written,put_read]
    by_cases e : n=x
    · subst n
      rw [if_pos rfl,written_same _ le_rfl,List.replicate_succ',←List.append_assoc]
    rw [if_neg e,h n (by omega),Nat.add_zero,List.replicate_zero,List.append_nil,
      List.append_nil,ih (by omega)]

theorem written_nil (n : ℕ) : written nilRow n=[] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [written,nil_read,List.replicate_zero,List.append_nil,ih]

theorem Asc.written_eq (s : Asc w a) (cap : ∀ j, n≤j → a j=0) :
    written a n=w := by
  induction s with
  | empty => exact written_nil _
  | @snoc w a x _ l ih =>
    have small : x<n := by
      by_contra no
      have q := raised_here a x
      rw [cap x (by omega)] at q
      omega
    have rest (j : ℕ) (le : n≤j) : a j=0 := by
      have q := cap j le
      rw [put_read] at q
      omega
    rw [written_last l small,ih rest]

theorem AddLetter.class_of (s : AddLetter x A B) (lt : x<n) (cap : bounded n A) :
    bounded n B ∧ Knuth (reading n A++[x]) (reading n B) := by
  induction s with
  | @last x c B l =>
    have u : ∀ j, n≤j → c j=0 := cap c (by simp)
    constructor
    · intro a h j hj
      rcases List.mem_cons.mp h with rfl|r
      · rw [put_read,u j hj,if_neg (by omega : j≠x)]
      exact cap a (List.mem_cons.mpr (.inr r)) j hj
    rw [reading,reading,written_last l lt,List.append_assoc]
    exact .same _
  | @bump x y c d B D f e _ ih =>
    have u : ∀ j, n≤j → c j=0 := cap c (by simp)
    have t := transfer_stop e u lt
    have yt : y<n := by
      by_contra no
      have q := f.2.1
      rw [u y (by omega)] at q
      omega
    obtain ⟨v,b,z,a,r⟩ := (actual c n u).bump f
    have eq : b=d := put_cancel (a.trans e.symm)
    subst b
    obtain ⟨bnd,k⟩ := ih yt (fun a h => cap a (List.mem_cons.mpr (.inr h)))
    constructor
    · intro a h
      rcases List.mem_cons.mp h with rfl|r'
      · exact t
      exact bnd a r'
    rw [reading,reading,List.append_assoc,z.written_eq t]
    apply (Knuth.left (reading n B) r).chain
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using k.right v

theorem Run.class_of (s : Run w A B) (lt : ∀ x∈w, x<n) (cap : bounded n A) :
    bounded n B ∧ Knuth (reading n A++w) (reading n B) := by
  induction s with
  | nil =>
    rw [List.append_nil]
    exact ⟨cap,.same _⟩
  | @cons x w A B C p _ ih =>
    obtain ⟨v,q⟩ := p.class_of (lt x (by simp)) cap
    obtain ⟨z,r⟩ := ih (fun t u => lt t (List.mem_cons.mpr (.inr u))) v
    refine ⟨z,?_⟩
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using
      (q.right w).chain r

theorem written_small (a : Row) (n : ℕ) : ∀ x∈written a n, x<n := by
  induction n with
  | zero => simp [written]
  | succ n ih =>
    intro x h
    rw [written] at h
    rcases List.mem_append.mp h with t|t
    · exact Nat.lt_succ_of_lt (ih x t)
    have q := List.eq_of_mem_replicate t
    omega

theorem reading_small (n : ℕ) (B : List Row) : ∀ x∈reading n B, x<n := by
  induction B with
  | nil => simp [reading]
  | cons b B ih =>
    intro x h
    rw [reading] at h
    rcases List.mem_append.mp h with t|t
    · exact ih x t
    exact written_small b n x t

theorem reading_nil (n d : ℕ) : reading n (List.replicate d nilRow)=[] := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [List.replicate_succ,reading,ih,written_nil,List.nil_append]

theorem glue_class (cap : ∀ j, n≤j → a j=0) (small : bounded n B) (z : Straight B) :
    bounded n (glue a B) ∧ Knuth (written a n++reading n B) (reading n (glue a B)) := by
  have w := (glue_iff (C:=glue a B) cap small z).mpr rfl
  have letters (x : ℕ) (h : x∈written a n++reading n B) : x<n := by
    rcases List.mem_append.mp h with e|e
    · exact written_small a n x e
    exact reading_small n B x e
  have f : bounded n (List.replicate (B.length+1) nilRow) := by
    intro c h j _
    rw [List.eq_of_mem_replicate h,nil_read]
  have q := w.class_of letters f
  rw [reading_nil,List.nil_append] at q
  exact q
end Superatom.Rows.Insert

namespace Superatom.Rows.Insert
variable {n t k : ℕ} {A B : List Row} {w : List ℕ}

theorem shorten_keeps (h : ∀ x∈w, x<t) : shorten t w=w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [shorten,if_pos (h x (by simp)),ih (fun j u => h j (List.mem_cons.mpr (.inr u)))]

theorem shorten_omits (h : t≤n) (m : ℕ) : shorten t (List.replicate m n)=[] := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ,shorten,if_neg (by omega : ¬n<t),ih]

theorem shorten_line (h : t≤n) (a : Row) : shorten t (written a n)=written a t := by
  induction n with
  | zero => simp [show t=0 by omega,written,shorten]
  | succ n ih =>
    by_cases e : t=n+1
    · subst t
      exact shorten_keeps (written_small _ _)
    rw [written,shorten_append,shorten_omits (by omega),List.append_nil,ih (by omega)]

theorem shorten_reading (h : t≤n) (A : List Row) :
    shorten t (reading n A)=reading t A := by
  induction A with
  | nil => rfl
  | cons a A ih =>
    rw [reading,shorten_append,ih,shorten_line h,reading]

theorem profiles (ca : Straight A) (cb : Straight B)
    (q : Knuth (reading n A) (reading n B)) (k t : ℕ) (h : t≤n) :
    profile t k A=profile t k B := by
  have rel := q.short t
  rw [shorten_reading h,shorten_reading h] at rel
  have moved (r : ℕ) :
      Pack k nilRow (reading t A) r ↔ Pack k nilRow (reading t B) r := by
    have v := rel.scores k nilRow [] r
    rw [List.append_nil,List.append_nil] at v
    exact v
  exact le_antisymm (((moved _).mp (attain t k A)).ceiling cb)
    (((moved _).mpr (attain t k B)).ceiling ca)

theorem recover (l : A.length=B.length) (sa : bounded n A) (sb : bounded n B)
    (q : ∀ k t, t≤n → profile t k A=profile t k B) : A=B := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => rfl
    | cons => simp at l
  | cons a A ih =>
    cases B with
    | nil => simp at l
    | cons b B =>
      have eq (t : ℕ) (h : t≤n) : count a t=count b t := by
        have w := q 1 t h
        simpa only [profile,Nat.add_zero] using w
      have same : a=b := by
        funext i
        by_cases e : i<n
        · have u := eq (i+1) e
          rw [count_step a i,count_step b i,eq i (by omega)] at u
          omega
        rw [sa a (by simp) i (by omega),sb b (by simp) i (by omega)]
      subst b
      apply congrArg (List.cons a)
      apply ih (by rw [List.length_cons,List.length_cons] at l;omega)
        (fun u h => sa u (List.mem_cons.mpr (.inr h)))
        (fun u h => sb u (List.mem_cons.mpr (.inr h)))
      intro k t h
      have v := q (k+1) t h
      rw [profile,profile] at v
      exact Nat.add_left_cancel v

theorem straight_unique (l : A.length=B.length) (sa : bounded n A) (sb : bounded n B)
    (ca : Straight A) (cb : Straight B)
    (q : Knuth (reading n A) (reading n B)) : A=B :=
  recover l sa sb (profiles ca cb q)
end Superatom.Rows.Insert
