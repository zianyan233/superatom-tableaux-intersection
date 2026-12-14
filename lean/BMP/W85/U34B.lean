import BMP.W85.U34A

namespace Superatom.Rows.Insert

abbrev Slots := ℕ → ℕ

def writeSlot (s : Slots) (i x : ℕ) : Slots := fun j => if j=i then x else s j

def cross (i j t : ℕ) := if t=i then j else if t=j then i else t

inductive Pack (k : ℕ) : Slots → List ℕ → ℕ → Prop
  | nil (s) : Pack k s [] 0
  | skip {s x w r} : Pack k s w r → Pack k s (x::w) r
  | useAt {s x w r i} : i<k → s i≤x → Pack k (writeSlot s i x) w r →
      Pack k s (x::w) (r+1)
variable {k r i j x y z : ℕ} {s t : Slots} {w : List ℕ}

theorem read_same (s : Slots) (i x : ℕ) : writeSlot s i x i=x := if_pos rfl

theorem read_other (s : Slots) (x : ℕ) (h : j≠i) : writeSlot s i x j=s j := if_neg h

theorem overwrite (s : Slots) (i x y : ℕ) :
    writeSlot (writeSlot s i x) i y=writeSlot s i y := by
  funext j
  by_cases h : j=i <;> simp [writeSlot,h]

theorem commute_slots (s : Slots) (x y : ℕ) (h : i≠j) :
    writeSlot (writeSlot s i x) j y=writeSlot (writeSlot s j y) i x := by
  funext a
  by_cases u : a=i
  · subst a; simp [writeSlot,h]
  simp only [writeSlot,if_neg u]

theorem Pack.first (h : Pack k s (x::w) r) :
    Pack k s w r ∨ ∃ i, i<k ∧ s i≤x ∧ ∃ m, r=m+1 ∧ Pack k (writeSlot s i x) w m := by
  cases h with
  | skip q => exact .inl q
  | useAt hi e q => exact .inr ⟨_,hi,e,_,rfl,q⟩

theorem Pack.redirect (u : Pack k s w r) (g : ℕ → ℕ) (cap : ∀ i, i<k → g i<k)
    (inj : ∀ i j, g i=g j → i=j) (ok : ∀ i, t (g i)≤s i) : Pack k t w r := by
  induction u generalizing t with
  | nil => exact .nil _
  | skip _ ih => exact .skip (ih ok)
  | @useAt s x w r i hi l _ ih =>
    refine .useAt (cap i hi) (le_trans (ok i) l) (ih ?_)
    intro j
    by_cases h : j=i
    · subst j
      rw [read_same,read_same]
    rw [read_other _ _ (fun v => h (inj j i v)),read_other _ _ h]
    exact ok j

theorem Pack.lower (u : Pack k (writeSlot s i y) w r) (le : x≤y) :
    Pack k (writeSlot s i x) w r := by
  apply u.redirect id (fun _ h => h) (fun _ _ h => h)
  intro j
  change writeSlot s i x j ≤ writeSlot s i y j
  by_cases h : j=i
  · subst j;rw [read_same,read_same];exact le
  rw [read_other _ _ h,read_other _ _ h]

theorem cross_left (i j : ℕ) : cross i j i=j := if_pos rfl

theorem cross_right (h : i≠j) : cross i j j=i := by
  rw [cross,if_neg h.symm,if_pos rfl]

theorem cross_other {a : ℕ} (h : a≠i) (g : a≠j) : cross i j a=a := by
  rw [cross,if_neg h,if_neg g]

theorem Pack.traded (hi : i<k) (hj : j<k) (ne : i≠j) (le : x≤y)
    (u : Pack k (writeSlot (writeSlot s i z) j y) w r) :
    Pack k (writeSlot (writeSlot s j z) i x) w r := by
  have invol (a : ℕ) : cross i j (cross i j a)=a := by
    by_cases f : a=i
    · subst a;rw [cross_left,cross_right ne]
    by_cases g : a=j
    · subst a;rw [cross_right ne,cross_left]
    rw [cross_other f g,cross_other f g]
  apply u.redirect (cross i j)
  · intro a ha
    unfold cross
    split
    · exact hj
    split
    · exact hi
    exact ha
  · intro a b q
    rw [←invol a,←invol b,q]
  intro a
  by_cases f : a=i
  · subst a
    rw [cross_left,read_other _ _ ne.symm,read_same,read_other _ _ ne,read_same]
  by_cases g : a=j
  · subst a;rw [cross_right ne,read_same,read_same];exact le
  rw [cross_other f g,read_other _ _ f,read_other _ _ g,read_other _ _ g,read_other _ _ f]

theorem Pack.twice (hi : i<k) (l : s i≤x) (e : x≤y)
    (u : Pack k (writeSlot s i y) w r) : Pack k s (x::y::w) (r+2) := by
  apply Pack.useAt hi l
  apply Pack.useAt hi
  · rw [read_same]
    exact e
  rw [overwrite]
  exact u

theorem Pack.switch (h : Pack k s (x::y::w) r) :
    Pack k s (y::x::w) r ∨
      ∃ i, i<k ∧ s i≤x ∧ x≤y ∧ ∃ m, r=m+2 ∧ Pack k (writeSlot s i y) w m := by
  rcases h.first with q|⟨i,hi,u,m,rfl,q⟩
  · left
    rcases q.first with v|⟨i,hi,u,m,rfl,v⟩
    · exact .skip (.skip v)
    exact .useAt hi u (.skip v)
  rcases q.first with v|⟨j,hj,g,b,rfl,v⟩
  · exact .inl (.skip (.useAt hi u v))
  by_cases c : j=i
  · subst j
    rw [read_same] at g
    rw [overwrite] at v
    exact .inr ⟨i,hi,u,g,b,rfl,v⟩
  rw [read_other _ _ c] at g
  rw [commute_slots s x y (Ne.symm c)] at v
  exact .inl (.useAt hj g (.useAt hi (by rw [read_other _ _ (Ne.symm c)];exact u) v))
end Superatom.Rows.Insert

namespace Superatom.Rows.Insert
variable {k r a b c : ℕ} {s : Slots} {w u v : List ℕ}

theorem Pack.descend (l : a<c) (h : Pack k s (c::a::w) r) :
    Pack k s (a::c::w) r := by
  rcases h.switch with t|⟨_,_,_,q,_⟩
  · exact t
  omega

theorem Pack.first_move (ab : a≤b) (bc : b<c) :
    Pack k s (a::c::b::w) r ↔ Pack k s (c::a::b::w) r := by
  refine ⟨?_,fun u => u.descend (by omega)⟩
  intro u
  rcases u.switch with e|⟨i,hi,si,_,m,rfl,y⟩
  · exact e
  rcases y.first with t|⟨j,hj,sj,q,rfl,t⟩
  · exact .skip (Pack.twice hi si ab (t.lower (le_of_lt bc)))
  have ne : i≠j := by
    intro h
    subst j
    rw [read_same] at sj
    omega
  rw [read_other _ _ ne.symm] at sj
  apply Pack.useAt hj (le_trans sj (le_of_lt bc))
  have start : writeSlot s j c i≤a := by rw [read_other _ _ ne];exact si
  exact Pack.twice hi start ab (t.traded hi hj ne le_rfl)

theorem Pack.second_move (ab : a<b) (bc : b≤c) :
    Pack k s (b::a::c::w) r ↔ Pack k s (b::c::a::w) r := by
  constructor
  · intro u
    rcases u.first with v|⟨j,hj,t,n,rfl,v⟩
    · rcases v.switch with z|⟨i,hi,l,_,m,rfl,z⟩
      · exact .skip z
      exact Pack.twice hi (le_trans l (le_of_lt ab)) bc z.skip
    rcases v.switch with z|⟨i,hi,l,_,m,rfl,z⟩
    · exact .useAt hj t z
    have ne : i≠j := by
      intro e
      subst j
      rw [read_same] at l
      omega
    rw [read_other _ _ ne] at l
    rw [commute_slots _ _ _ ne.symm] at z
    have start : writeSlot s j c i≤a := by rw [read_other _ _ ne];exact l
    exact Pack.twice hj t bc (.useAt hi start (z.traded hi hj ne (le_of_lt ab)))
  intro u
  rcases u.first with v|⟨j,hj,t,n,rfl,v⟩
  · exact .skip (v.descend (by omega))
  exact .useAt hj t (v.descend (by omega))

theorem Pack.prepend (g : ∀ t m, Pack k t u m → Pack k t v m)
    (p : Pack k s (a::u) r) : Pack k s (a::v) r := by
  rcases p.first with e|⟨i,h,f,m,rfl,e⟩
  · exact .skip (g _ _ e)
  exact .useAt h f (g _ _ e)

theorem Knuth.scores (h : Knuth u v) (k : ℕ) :
    ∀ s w r, Pack k s (u++w) r ↔ Pack k s (v++w) r := by
  induction h with
  | same => exact fun _ _ _ => Iff.rfl
  | swap _ ih => exact fun s w r => (ih s w r).symm
  | chain _ _ p q => exact fun s w r => (p s w r).trans (q s w r)
  | right _ a ih =>
    intro s w r
    rw [List.append_assoc,List.append_assoc]
    exact ih s (a++w) r
  | left a _ h =>
    induction a with
    | nil => exact h
    | cons i a ih =>
      intro s w r
      exact ⟨Pack.prepend (fun t m => (ih t w m).mp),
        Pack.prepend (fun t m => (ih t w m).mpr)⟩
  | low p q => exact fun _ _ _ => Pack.first_move p q
  | high p q => exact fun _ _ _ => (Pack.second_move p q).symm

def shorten (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | a::u => if a<n then a::shorten n u else shorten n u

theorem shorten_append (n : ℕ) (u v : List ℕ) :
    shorten n (u++v)=shorten n u++shorten n v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append,shorten,shorten,ih]
    split <;> rfl

theorem Knuth.short (h : Knuth u v) (n : ℕ) :
    Knuth (shorten n u) (shorten n v) := by
  induction h with
  | same => exact .same _
  | swap _ ih => exact ih.swap
  | chain _ _ p q => exact p.chain q
  | right _ _ ih =>
    rw [shorten_append,shorten_append]
    exact ih.right _
  | left _ _ ih =>
    rw [shorten_append,shorten_append]
    exact .left _ ih
  | @low a b c p q =>
    by_cases z : c<n
    · simp only [shorten,if_pos z,if_pos (by omega : a<n),if_pos (by omega : b<n)]
      exact .low p q
    simp only [shorten,if_neg z]
    exact .same _
  | @high a b c p q =>
    by_cases z : c<n
    · simp only [shorten,if_pos z,if_pos (by omega : a<n),if_pos (by omega : b<n)]
      exact .high p q
    simp only [shorten,if_neg z]
    exact .same _
end Superatom.Rows.Insert

namespace Superatom.Rows.Insert

def sumSlots (v : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => sumSlots v k+v k

def value (a b : Row) (m t i : ℕ) :=
  min m (max (count b (i+1)) (min t (count a (i+1))))

def score (k m : ℕ) (b : Row) (s : Slots) :=
  sumSlots (fun i => min m (count b (s i+1))) k

def ledger (k m : ℕ) (a b : Row) (t : ℕ) (s : Slots) :=
  sumSlots (fun i => value a b m t (s i)) k + (t-m)
variable {i j k m t r x : ℕ} {a b : Row} {s : Slots} {w : List ℕ}

theorem sum_mono (u v : ℕ → ℕ) (d : ℕ) (h : ∀ i, u i≤v i) :
    sumSlots u d≤sumSlots v d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [sumSlots,sumSlots]
    exact Nat.add_le_add ih (h d)

theorem sum_gain (u v : ℕ → ℕ) (h : ∀ i, u i≤v i) (hi : i<k) (z : u i<v i) :
    sumSlots u k<sumSlots v k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [sumSlots,sumSlots]
    by_cases e : i=k
    · subst i
      have q := sum_mono u v k h
      omega
    have q := ih (by omega)
    have p := h k
    omega

theorem count_mono (a : Row) (q : i≤j) : count a i≤count a j := by
  induction j with
  | zero => rw [show i=0 by omega]
  | succ j ih =>
    by_cases e : i=j+1
    · rw [e]
    have v := ih (by omega)
    rw [count_step a j]
    omega

theorem score_max (k m : ℕ) (a : Row) (s : Slots) : score k m a s≤k*m := by
  unfold score
  induction k with
  | zero => simp [sumSlots]
  | succ k ih =>
    rw [sumSlots,Nat.succ_mul]
    exact Nat.add_le_add ih (min_le_left _ _)

theorem ledger_begin (k m : ℕ) (a b : Row) (s : Slots) :
    ledger k m a b 0 s=score k m b s := by
  simp [ledger,score,value]

theorem ledger_end (k m t : ℕ) (s : Slots) (up : Above a b) :
    ledger k m a b t s≤score k m a s+(t-m) := by
  unfold ledger score
  apply Nat.add_le_add_right
  apply sum_mono
  intro i
  have q := up (s i)
  have h : count a (s i) ≤ count a (s i+1) := count_mono a (Nat.le_succ (s i))
  change value a b m t (s i)≤min m (count a (s i+1))
  unfold value
  omega

theorem value_wait (a b : Row) (m t i : ℕ) :
    value a b m t i≤value a b m (t+1) i := by
  unfold value
  omega

theorem ledger_wait (k m t : ℕ) (a b : Row) (s : Slots) :
    ledger k m a b t s≤ledger k m a b (t+1) s := by
  unfold ledger
  apply Nat.add_le_add
  · apply sum_mono
    exact fun i => value_wait _ _ _ _ _
  omega

theorem ledger_spend (up : Above a b) (lo : count a x≤t) (high : t<count a (x+1))
    (hi : i<k) (l : s i≤x) :
    ledger k m a b t s < ledger k m a b (t+1) (writeSlot s i x) := by
  let u := fun j => value a b m t (s j)
  let v := fun j => value a b m (t+1) (writeSlot s i x j)
  have old : u i≤min m t := by
    have p : count b (s i+1) ≤ count b (x+1) := count_mono b (Nat.succ_le_succ l)
    have q := up x
    unfold u value
    omega
  have new : v i=min m (t+1) := by
    have q := up x
    unfold v value
    rw [read_same]
    omega
  have all (j : ℕ) : u j≤v j := by
    by_cases h : j=i
    · subst j;omega
    unfold u v
    rw [read_other _ _ h]
    exact value_wait _ _ _ _ _
  change sumSlots u k + (t-m)<sumSlots v k + (t+1-m)
  by_cases g : t<m
  · have e := sum_gain u v all hi (by omega)
    omega
  have e := sum_mono u v k all
  omega

def Pays (k m : ℕ) (a b : Row) (p q : ℕ) (u : List ℕ) :=
  ∀ s w r, Pack k s (u++w) r →
    ∃ z v, Pack k z w v ∧ ledger k m a b p s + r ≤ ledger k m a b q z + v

theorem Pays.append {p q d : ℕ} {u v : List ℕ}
    (h : Pays k m a b p q u) (g : Pays k m a b q d v) : Pays k m a b p d (u++v) := by
  intro s w r e
  rw [List.append_assoc] at e
  obtain ⟨z,j,t,c⟩ := h s (v++w) r e
  obtain ⟨y,i,l,x⟩ := g z w j t
  exact ⟨y,i,l,by omega⟩

theorem pay_one (up : Above a b) (l : count a x≤t) (h : t<count a (x+1)) :
    Pays k m a b t (t+1) [x] := by
  intro s w r p
  change Pack k s (x::w) r at p
  rcases p.first with q|⟨i,hi,start,v,rfl,q⟩
  · have z := ledger_wait k m t a b s
    exact ⟨s,r,q,by omega⟩
  have z := ledger_spend (m:=m) up l h hi start
  exact ⟨_,v,q,by omega⟩

theorem pay_block (up : Above a b) (d : ℕ) (h : count a x≤t) (l : t+d≤count a (x+1)) :
    Pays k m a b t (t+d) (List.replicate d x) := by
  induction d generalizing t with
  | zero => exact fun s _ r p => ⟨s,r,p,le_rfl⟩
  | succ d ih =>
    rw [List.replicate_succ,show t+(d+1)=t+1+d by omega]
    exact (pay_one (m:=m) (k:=k) up h (by omega)).append
      (ih (t:=t+1) (by omega) (by omega))

theorem pay_row (up : Above a b) (n : ℕ) : Pays k m a b 0 (count a n) (written a n) := by
  induction n with
  | zero => exact fun s _ r p => ⟨s,r,p,le_rfl⟩
  | succ n ih =>
    rw [count_step a n,written]
    exact ih.append (pay_block (x:=n) (t:=count a n) up (a n) le_rfl (by rw [count_step a n]))
end Superatom.Rows.Insert
