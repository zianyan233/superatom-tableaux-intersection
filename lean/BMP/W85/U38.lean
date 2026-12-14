import BMP.W85.U37

namespace Superatom.Bins

def track (B : Board) (i : ℕ) : Rows.Row := fun j => (B[j]?.getD (fun _ => 0)) i

def budget (n i c : ℕ) (a : Vec) : ℕ := a (prev n i)+(c-a i)

def dock (n i : ℕ) : ℕ → Board → Rows.Row
  | _, [] => fun _ => 0
  | c, a::b => fun j => match j with
    | 0 => min c (a i)
    | j+1 => dock n i (budget n i c a) b j
variable {n i j c : ℕ} {a : Vec} {b t v : Board}

theorem track_zero (a : Vec) (b : Board) (i : ℕ) : track (a::b) i 0=a i := rfl

theorem track_more (a : Vec) (b : Board) (i j : ℕ) :
    track (a::b) i (j+1)=track b i j := rfl

theorem dock_zero (a : Vec) (b : Board) (n i c : ℕ) :
    dock n i c (a::b) 0=min c (a i) := rfl

theorem dock_more (a : Vec) (b : Board) (n i c j : ℕ) :
    dock n i c (a::b) (j+1)=dock n i (budget n i c a) b j := rfl

theorem track_count (a : Vec) (b : Board) (i j : ℕ) :
    Rows.count (track (a::b) i) (j+1)=a i+Rows.count (track b i) j := by
  induction j with
  | zero => simp only [Rows.count,track_zero,Nat.zero_add,Nat.add_zero]
  | succ j ih => rw [Rows.count,ih,track_more,Rows.count,Nat.add_assoc]

theorem dock_count (a : Vec) (b : Board) (n i c j : ℕ) :
    Rows.count (dock n i c (a::b)) (j+1)=
      min c (a i)+Rows.count (dock n i (budget n i c a) b) j := by
  induction j with
  | zero => simp only [Rows.count,dock_zero,Nat.zero_add,Nat.add_zero]
  | succ j ih => rw [Rows.count,ih,dock_more,Rows.count,Nat.add_assoc]

theorem dock_rec (n i : ℕ) (b : Board) (j c : ℕ) :
    Rows.count (dock n i c b) (j+1) =
      min (Rows.count (dock n i c b) j + track b i j) (c+Rows.count (track b (prev n i)) j) := by
  induction b generalizing j c with
  | nil =>
    have e (r : ℕ) : Rows.count (fun _ => 0) r=0 := by
      induction r with
      | zero => rfl
      | succ r ih => rw [Rows.count,ih,Nat.add_zero]
    change Rows.count (fun _ => 0) (j+1)=
      min (Rows.count (fun _ => 0) j + 0) (c+Rows.count (fun _ => 0) j)
    simp only [e];omega
  | cons a b ih =>
    cases j with
    | zero => simp only [Rows.count,dock_zero,track_zero];omega
    | succ j =>
      rw [dock_count,dock_count,track_more,track_count,ih]
      unfold budget
      omega

theorem dock_below (n i : ℕ) (b : Board) :
    dock n i 0 b=Rows.below (track b (prev n i)) (track b i) := by
  have cnt (j : ℕ) : Rows.count (dock n i 0 b) j =
      Rows.bumped (track b (prev n i)) (track b i) j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [dock_rec,ih,Rows.bumped,Nat.zero_add]
  funext j
  have e := cnt (j+1)
  rw [Rows.count,cnt j] at e
  rw [Rows.below];omega

theorem dock_full (h : eps n i b ≤ c) : dock n i c b=track b i := by
  induction b generalizing c with
  | nil => rfl
  | cons a b ih =>
    rw [eps] at h
    funext j
    cases j with
    | zero => rw [dock_zero,track_zero,min_eq_right (by omega)]
    | succ j =>
      rw [dock_more,track_more,ih (by unfold budget;omega)]

theorem Up.keeps (hn : 2≤n) (hi : i<n) (h : Up n i b t) (w : c < eps n i b) :
    dock n i c b=dock n i c t := by
  induction h generalizing c with
  | @here a b clear pos =>
    have e := impulse hn hi a
    rw [eps] at w
    funext j
    cases j with
    | zero => rw [dock_zero,dock_zero];omega
    | succ j =>
      rw [dock_more,dock_more,dock_full (by unfold budget;omega : eps n i b ≤ budget n i c a),
        dock_full (by unfold budget;omega : eps n i b ≤ budget n i c (transfer n i a))]
  | @later a b t q _ ih =>
    rw [eps] at w
    funext j
    cases j with
    | zero => rfl
    | succ j => rw [dock_more,dock_more,ih (by unfold budget;omega)]

theorem Up.pairSum (hn : 2≤n) (hi : i<n) (h : Up n i b t) (j : ℕ) :
    track b (prev n i) j+track b i j=track t (prev n i) j+track t i j := by
  induction h generalizing j with
  | @here a b _ pos =>
    cases j with
    | zero => simp only [track_zero];have e := impulse hn hi a;omega
    | succ j => rfl
  | later _ _ ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

theorem Up.other (h : Up n i b t) (ne : j≠i) (np' : j≠prev n i) :
    track b j=track t j := by
  induction h with
  | here =>
    funext m
    cases m with
    | zero => simp only [track_zero,transfer,if_neg ne,if_neg np']
    | succ m => rfl
  | later _ _ ih =>
    funext m
    cases m with
    | zero => rfl
    | succ m => exact congrFun ih m

theorem Sweep.transposed (hn : 2≤n) (hi : i<n) (h : Sweep n i b t) :
    track t i=Rows.below (track b (prev n i)) (track b i) ∧
    track t (prev n i)=Rows.cover (track b (prev n i)) (track b i) ∧
    ∀ j, j≠i → j≠prev n i → track t j=track b j := by
  have aux : track t i=dock n i 0 b ∧
      (∀ j, track b (prev n i) j+track b i j=track t (prev n i) j+track t i j) ∧
      ∀ j, j≠i → j≠prev n i → track t j=track b j := by
    induction h with
    | @done b e => exact ⟨(dock_full (show eps n i b ≤ 0 by omega)).symm,fun _ => rfl,fun _ _ _ => rfl⟩
    | step u _ ih =>
      have q := Up.shift hn hi u
      rw [u.keeps (c:=0) hn hi (by omega)]
      exact ⟨ih.1,fun j => (u.pairSum hn hi j).trans (ih.2.1 j),
        fun j a e => (ih.2.2 j a e).trans (u.other a e).symm⟩
  rw [dock_below] at aux
  refine ⟨aux.1,?_,aux.2.2⟩
  funext j
  have p := aux.2.1 j
  rw [aux.1] at p
  unfold Rows.cover
  omega
end Superatom.Bins

namespace Superatom.Bins
open Rows

def band (a m : ℕ) (b : Board) := (List.range' a m).map (track b)
variable {n a m i : ℕ} {b c t : Board}

theorem band_first (a m : ℕ) (b : Board) :
    band a (m+1) b=track b a::band (a+1) m b := rfl

theorem band_last (a m : ℕ) (b : Board) :
    band a (m+1) b=band a m b ++ [track b (a+m)] := by
  rw [band,List.range'_1_concat,List.map_append]
  rfl

theorem band_join (a m n : ℕ) (b : Board) :
    band a (m+n) b=band a m b ++ band (a+m) n b := by
  simp only [band,←List.map_append,List.range'_append_1]

theorem band_eq (same : ∀ i, a≤i → i<a+m → track b i=track c i) :
    band a m b=band a m c := by
  apply List.map_congr_left
  intro j hj
  obtain ⟨t,ht,e⟩ := List.mem_range'.mp hj
  rw [Nat.one_mul] at e
  exact same j (by omega) (by omega)

theorem Ladder.outside (x : Ladder n a m b t) (hn : 2≤n) (hi : a+m<n)
    (e : i<a ∨ a+m<i) : track t i=track b i := by
  induction x with
  | nil => rfl
  | @step a m b c t _ z ih =>
    have p := z.transposed hn (by omega)
    have q : prev n (a+1)=a := by simp [prev]
    exact (p.2.2 i (by omega) (by omega)).trans (ih (by omega) (by omega))

theorem Ladder.glues (x : Ladder n a m b t) (hn : 2≤n) (hi : a+m<n) :
    band a (m+1) t=glue (track b (a+m)) (band a m b) := by
  induction x with
  | nil => rfl
  | @step a m b c t u z ih =>
    have v := ih (by omega)
    rw [band_first,glue] at v
    obtain ⟨f,g⟩ := List.cons.inj v
    have stay := u.outside hn (by omega) (by omega : a<a+1 ∨ a+1+m<a)
    obtain ⟨low,up,elsewhere⟩ := z.transposed hn (by omega)
    have q : prev n (a+1)=a := by simp [prev]
    rw [q] at low up elsewhere
    have rr : band (a+1+1) m t=band (a+1+1) m c :=
      band_eq (fun j jlo _ => elsewhere j (by omega) (by omega))
    rw [band_first,band_first,band_first a m b,rr,up,low,stay,f,g,
      show a+(m+1)=a+1+m by omega]
    rfl

theorem Ladder.suffix (x : Ladder n a m b t) (hn : 2≤n) (hi : a+m<n) :
    band 0 (a+m+1) t=band 0 a b ++ glue (track b (a+m)) (band a m b) := by
  have h : band 0 a t=band 0 a b :=
    band_eq fun _ _ q => x.outside hn hi (Or.inl (by omega))
  rw [show a+m+1=a+(m+1) by omega,band_join,Nat.zero_add,x.glues hn hi,h]

theorem Triangle.transpose (x : Triangle n m b t) (hn : 2≤n) (hi : m≤n) :
    band 0 m t=rectify (band 0 m b) ∧ ∀ j, m≤j → track t j=track b j := by
  induction x with
  | nil => exact ⟨rfl,fun _ _ => rfl⟩
  | @step m b c t _ e ih =>
    obtain ⟨a,d⟩ := ih (by omega)
    constructor
    · rw [e.glues hn (by omega),a,band_last,rectify_last,Nat.zero_add,d m le_rfl]
    · exact fun j hj => (e.outside hn (by omega) (Or.inr (by omega))).trans (d j (by omega))
end Superatom.Bins

namespace Superatom.Bins
open Rows
variable {p n i j d : ℕ} {a : Vec} {b t : Board}

theorem row_mass (n : ℕ) (b : Board) (j : ℕ) :
    total (band 0 n b) j = mass n (b[j]?.getD blank) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [band_last,add_total,ih,mass,total,total,Nat.add_zero,Nat.zero_add]
    rfl

theorem roll_value (n : ℕ) (b : Board) (i j : ℕ) (hi : i<n) :
    track (roll n b) i j=track b (nxt n i) j := by
  simp only [track,roll,List.getElem?_map]
  cases b[j]? with
  | none => rfl
  | some a => exact backstep_in hi a

theorem before_last (e : first (p+1) a) (b : Board) (u : i<p) :
    inc (track (roll (p+1) b) i) = track (a::b) (i+1) := by
  funext j
  cases j with
  | zero => exact (e.only (by omega) (by omega : i+1<p+1)).symm
  | succ j =>
    rw [inc,roll_value (p+1) b i j (by omega),track_more,nxt,if_pos (by omega : i+1<p+1)]

theorem pivot (p : ℕ) (a : Vec) (b : Board) :
    inc (track (roll (p+1) b) p) = erase 0 (track (a::b) 0) := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    rw [inc,roll_value (p+1) b p j (by omega),erase,if_neg (by omega : j+1≠0),track_more,nxt,
      if_neg (by omega : ¬p+1<p+1)]

theorem before_band (e : first (p+1) a) (b : Board) (i m : ℕ) (le : i+m≤p) :
    (band i m (roll (p+1) b)).map inc=band (i+1) m (a::b) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [band_first,List.map_cons,band_first _ _ (a::b),before_last e b (by omega),
      ih (i+1) (by omega)]

theorem liftRemoval (e : first (p+1) a) (hn : 0<p) (hd : d≤p)
    (z : Ladder (p+1) d (p-d) (roll (p+1) b) t) :
    (band 0 (p+1) t).map inc =
      after (track (a::b) 0) (band 1 p (a::b)) d 0 := by
  have w := z.suffix (by omega) (by omega)
  rw [show d+(p-d)=p by omega] at w
  have split : band 1 p (a::b)=band 1 d (a::b) ++ band (d+1) (p-d) (a::b) := by
    simpa only [show d+(p-d)=p by omega,show 1+d=d+1 by omega] using
      band_join 1 d (p-d) (a::b)
  have size : (band 1 d (a::b)).length=d := by simp only [band,List.length_map,List.length_range']
  rw [w,List.map_append,←inc_glue,before_band e b 0 d (by omega),
    before_band e b d (p-d) (by omega),pivot p a,after,split]
  have q (A B : List Row) (h : A.length=d) :
      (A++B).take d=A ∧ (A++B).drop d=B := by
    rw [←h];exact ⟨List.take_left,List.drop_left⟩
  rw [(q _ _ size).1,(q _ _ size).2]

theorem tail_counts (e : first (p+1) a) (hn : 0<p) (hd : d≤p)
    (z : Ladder (p+1) d (p-d) (roll (p+1) b) t) (j : ℕ) :
    total (band 0 (p+1) (a::b)) (j+1) = total (band 0 (p+1) t) j := by
  have s := congrFun (congrArg total (liftRemoval e hn hd z)) (j+1)
  let A := band 1 p (a::b)
  have sum := add_total (A.take d) (A.drop d) (j+1)
  rw [List.take_append_drop] at sum
  rw [inc_total,inc,after,add_total,glue_total,erase,if_neg (by omega : j+1≠0)] at s
  rw [band_first,total]
  unfold A at sum
  simp only [Nat.zero_add]; omega
end Superatom.Bins

namespace Superatom.Bins
open Rows

def audit (n : ℕ) (b : Board) (ds : List ℕ) :=
  Test (total (band 0 n b)) 0 (band 0 n b) ds
variable {p n i d m : ℕ} {b c t : Board} {a : Vec} {ds : List ℕ} {μ ν : Content}

theorem Sweep.length (s : Sweep n i b t) : t.length=b.length := by
  induction s with
  | done => rfl
  | step u _ ih => exact ih.trans u.length

theorem Ladder.length (s : Ladder n i m b t) : t.length=b.length := by
  induction s with
  | nil => rfl
  | step _ u ih => exact u.length.trans ih

theorem Triangle.length (s : Triangle n m b t) : t.length=b.length := by
  induction s with
  | nil => rfl
  | step _ u ih => exact u.length.trans ih

theorem future (eq : ∀ j, i≤j → μ j=ν j) (A : List Row) (ds : List ℕ) :
    Test μ i A ds ↔ Test ν i A ds := by
  induction ds generalizing i A with
  | nil => exact Iff.rfl
  | cons d ds ih =>
    cases A with
    | nil => exact Iff.rfl
    | cons x A =>
      rw [Test,Test,eq _ le_rfl]
      exact and_congr_right fun _ => ih (fun j h => eq j (by omega)) _

theorem auditStep (hn : 0<p) (hd : d≤p)
    (e : first (p+1) a) (z : Ladder (p+1) d (p-d) (roll (p+1) b) t) :
    Test (total (band 0 (p+1) (a::b))) 1
      (after (track (a::b) 0) (band 1 p (a::b)) d 0) ds ↔ audit (p+1) t ds := by
  have v : ∀ j, 1≤j → total (band 0 (p+1) (a::b)) j=inc (total (band 0 (p+1) t)) j := by
    intro j hj
    cases j with
    | zero => omega
    | succ j => exact tail_counts e hn hd z j
  rw [←liftRemoval e hn hd z,future v]
  exact inc_test _ 0 _ _

theorem auditCons (p : ℕ) (a : Vec) (b : Board) (d : ℕ) (ds : List ℕ) :
    audit (p+1) (a::b) (d::ds) ↔ first (p+1) a ∧
      Test (total (band 0 (p+1) (a::b))) 1
        (after (track (a::b) 0) (band 1 p (a::b)) d 0) ds := by
  have q : ∀ μ, Test μ 0 (band 0 (p+1) (a::b)) (d::ds) ↔
      a 0=μ 0 ∧ Test μ 1 (after (track (a::b) 0) (band 1 p (a::b)) d 0) ds := by
    intro μ
    rw [band_first,Test]
    exact Iff.rfl
  rw [audit,q,row_mass]
  exact Iff.rfl

theorem audit_exact (hn : 2≤n) (good : stops n ds) (len : ds.length=b.length) :
    audit n b ds ↔ stages n ds b := by
  cases n with
  | zero => omega
  | succ p =>
    induction ds generalizing b with
    | nil => exact Iff.rfl
    | cons d ds ih =>
      cases b with
      | nil => simp at len
      | cons a b =>
        simp only [List.length_cons,Nat.succ.injEq] at len
        have v := good d (by simp)
        have rest : stops (p+1) ds := fun j hj => good j (List.mem_cons_of_mem _ hj)
        have onward (e : first (p+1) a) {t : Board}
            (z : Ladder (p+1) d (p-d) (roll (p+1) b) t) :
            Test (total (band 0 (p+1) (a::b))) 1
              (after (track (a::b) 0) (band 1 p (a::b)) d 0) ds ↔ stages (p+1) ds t :=
          (auditStep (by omega) (by omega) e z).trans
            (ih (b:=t) (by rw [z.length,roll,List.length_map,len]) rest)
        rw [auditCons,stages,Nat.add_sub_cancel]
        constructor
        · rintro ⟨e,tst⟩
          obtain ⟨u,z⟩ := Ladder.exists hn (by omega : d+(p-d)<p+1) (roll (p+1) b)
          exact ⟨e,u,z,(onward e z).mp tst⟩
        · rintro ⟨e,u,z,f⟩
          exact ⟨e,(onward e z).mpr f⟩

theorem process_exact (hn : 2≤n) (good : stops n ds) (len : ds.length=b.length) :
    process n b ds ↔
      Test (total (rectify (band 0 n b))) 0 (rectify (band 0 n b)) ds := by
  have one (t : Board) (x : Triangle n n b t) : stages n ds t ↔
      Test (total (rectify (band 0 n b))) 0 (rectify (band 0 n b)) ds := by
    rw [←audit_exact hn good (len.trans x.length.symm),audit,(x.transpose hn le_rfl).1]
  constructor
  · rintro ⟨t,x,h⟩
    exact (one t x).mp h
  · intro h
    obtain ⟨t,x⟩ := Triangle.exists hn (le_refl n) b
    exact ⟨t,x,(one t x).mpr h⟩
end Superatom.Bins

namespace Superatom.Bins
open Superatom.Layers (boundary)
open Rows (cuts)

def InRange (p : ℕ) (h : Schedule) :=
  ∀ i, 1≤i → i≤(p:ℤ) → i≤h i ∧ h i≤p
variable {n d a p m k : ℕ} {ds : List ℕ} {D : Panels}
  {h : Schedule} {z : ℤ} {ms : List ℕ}

theorem cut_bound (b : InRange p h) (f : z≤p) (a : ℕ) (l : a<p) (q : Bool) :
    (a:ℤ)+1≤stopAt q (a+1) z (h (a+1)) ∧ stopAt q (a+1) z (h (a+1))≤p := by
  have e := b (a+1) (by omega) (by omega)
  unfold stopAt
  split
  · split <;> omega
  omega

theorem fall_at (top : a+1<n) (u : (a:ℤ)+1≤z) (v : z<n) :
    (fall (a+1) (z-((a:ℤ)+1)).toNat (n-1-(z-((a:ℤ)+1)).toNat)).map Symbol.cmp =
      sweepWord ((a:ℤ)+1) n z := by
  rw [fall_letters,sweepWord]
  have _bound := Nat.le_of_lt top; congr 1 <;> omega

theorem cut_word (b : InRange p h) (f : z≤p) (l : a+D.length=p)
    (hn : p<n) (q : Bool) :
    recital n a (cuts h q a D.length z) D=boundary n h q ((a:ℤ)+1) z D := by
  induction D generalizing a z with
  | nil => rfl
  | cons G D ih =>
    rw [List.length_cons] at l
    have e := cut_bound b f a (by omega) q
    have t := ih (a:=a+1) e.2 (by omega)
    have ht := fall_at (n:=n) (a:=a) (by omega) e.1 (by omega)
    rw [List.length_cons,cuts,recital,boundary,ht,t,Int.natCast_succ]
end Superatom.Bins

namespace Superatom.Bins
open Tableaux Tropical Rows
variable {p n i : ℕ} {μ : Content} {h : Schedule} {f : ℤ} {T : List Row}
  {b : Bool} {x : Tropical.Board}

theorem Bound (q : Regular n h) (size : i+p=n) (safe : f≤n) (b : Bool) :
    Bounded (cuts h b i p f) ∧ (cuts h b i p f).length=p := by
  induction p generalizing i f with
  | zero => exact ⟨.nil,rfl⟩
  | succ p ih =>
    have fr := q (i+1) (by omega) (by omega)
    have v : stopAt b (i+1) f (h (i+1)) ≤ n := by
      unfold stopAt
      split
      · split <;> omega
      · omega
    obtain ⟨a,g⟩ := ih (i:=i+1) (by omega) v
    rw [cuts,List.length_cons]
    exact ⟨.step (by rw [g];omega) a,congrArg Nat.succ g⟩
end Superatom.Bins

namespace Superatom.Bins
open Rows Circuit Tableaux Tropical

def Profile (p : ℕ) (μ : Content) (B : Bins.Board) :=
  B.length=p ∧ total (record (p+1) B)=μ
variable {p n i j : ℕ} {d f : Bins.Vec} {μ : Content} {b b' : Bins.Board} {x : Tropical.Board}

theorem total_cons (u : Row) (B : List Row) (j : ℕ) : total (u::B) j=u j+total B j := rfl

theorem fold_total (B A : List Row) (j : ℕ) :
    total (B.foldl recRow A) j=total A j+total B j := by
  induction B generalizing A with
  | nil => simp [total]
  | cons u B ih =>
    rw [List.foldl_cons,ih,recRow,glue_total,total_cons u B j]
    omega

theorem rectify_total (B : List Row) : total (rectify B)=total B := by
  funext j
  rw [rectify,fold_total,total,Nat.zero_add]

theorem sheet_total (B : Bins.Board) (n j : ℕ) :
    total (sheet n B) j=mass n (B[j]?.getD blank) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : sheet (n+1) B=sheet n B ++ [rowOf B n] := by
      simp only [sheet,List.range_succ,List.map_append,List.map_cons,List.map_nil]
    rw [eq,add_total,ih,mass,total,total,Nat.add_zero]
    rfl

theorem whole_profile (h : Table p x) (eq : content p x=μ) :
    Profile p μ (columns (p+1) x p) := by
  refine ⟨by simp only [columns,List.length_map,List.length_range],?_⟩
  rw [record_whole h,←eq]
  funext j
  rw [add_total]
  change total (rows p x) j+(0+0)=total (rows p x) j
  rfl
end Superatom.Bins

namespace Superatom.Bins
open Tableaux Rows Tropical Circuit
variable {p k n i : ℕ} {A B : Bins.Board} {μ : Content} {h : Schedule} {x : Tropical.Board}
  {d : Bins.Vec}

theorem band_sheet (n : ℕ) (A : Bins.Board) : band 0 n A=sheet n A := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [band_last,ih,Nat.zero_add]
    unfold sheet
    rw [List.range_succ,List.map_append]
    rfl

theorem typed_rows (shape : Shape k p μ) (len : A.length=p) (f : bounded n A)
    (m : ∀ j, j<p → mass n (A[j]?.getD blank)=μ j) :
    ∃ ds, Typed n ds A ∧ ds.length=p ∧ ds.sum=μ 0 := by
  induction p generalizing μ A with
  | zero =>
    cases A with
    | nil => exact ⟨[],⟨f,rfl⟩,rfl,(shape.late 0 le_rfl).symm⟩
    | cons => simp at len
  | succ p ih =>
    cases A with
    | nil => simp at len
    | cons a A =>
      rw [List.length_cons] at len
      have mt : ∀ j, j<p → mass n (A[j]?.getD blank)=lower μ j := by
        intro j hj
        simpa only [List.getElem?_cons_succ,lower] using m (j+1) (by omega)
      obtain ⟨ds,q,t,z⟩ := ih shape.tail (by omega) f.rest mt
      change ds.sum=μ 1 at z
      have b : μ 1≤μ 0 := by
        by_cases y : 1<p+1
        · exact shape.weak 0 y
        rw [shape.late 1 (by omega)]
        exact Nat.zero_le _
      have e : (μ 0-μ 1)+ds.sum=μ 0 := by omega
      have w : mass n a=μ 0 := m 0 (by omega)
      refine ⟨(μ 0-μ 1)::ds,⟨f,?_⟩,by rw [List.length_cons,t],?_⟩
      · rw [List.map_cons,sizes,q.shape,e,w]
      rw [List.sum_cons,e]

theorem Profile.typed (r : Profile p μ A) (f : bounded (p+1) A) (shape : Shape k p μ) :
    ∃ ds, Typed (p+1) ds A ∧ ds.length=p ∧ ds.sum=μ 0 := by
  apply typed_rows shape r.1 f
  intro j _
  have e := congrFun r.2 j
  rwa [record,rectify_total,sheet_total] at e

theorem columns_bounded (n p : ℕ) (x : Tropical.Board) :
    bounded n (columns n x p) := by
  intro a ha j hj
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
  exact if_neg (Nat.not_lt.mpr hj)
end Superatom.Bins

namespace Superatom.Bins
open Tableaux Tropical Rows
variable {p n k : ℕ} {x : Tropical.Board} {μ : Content} {ds : List ℕ}

theorem Bounded.small (q : Bounded ds) : stops ds.length ds := by
  induction q with
  | nil => simp [stops]
  | @step a ds h _ ih =>
    intro d hd
    rw [List.length_cons]
    rcases List.mem_cons.mp hd with rfl|v
    · omega
    have := ih d v
    omega

theorem entry_columns (h : Table n x) (c : content n x=μ) (s : Shape k n μ) :
    ∃ ds, Typed (n+1) ds (columns (n+1) x n) ∧ ds.length=n ∧ ds.sum=μ 0 :=
  (whole_profile h c).typed (columns_bounded _ _ _) s

theorem process_columns (h : Table n x) (pos : 1≤n) (b : Bounded ds) (len : ds.length=n) :
    process (n+1) (columns (n+1) x n) ds ↔ Test (content n x) 0 (rows n x) ds := by
  have small : stops (n+1) ds := by
    intro d hd
    have a := b.small d hd
    omega
  have z : ds.length=(columns (n+1) x n).length := by
    rw [columns,List.length_map,List.length_range,len]
  rw [process_exact (by omega) small z,band_sheet]
  exact (bounded_test h rfl b len).symm
end Superatom.Bins

namespace Superatom.Tableaux.Paper
open Tropical Rows
open Layers (Facet readWord)
open Bins (Panels Bounded recital Bound cut_word)

theorem spoken {n : ℕ} {h : Schedule} {D : Panels}
    (z : Regular n h) (l : D.length=n) (q : Bool) :
    Bounded (cuts h q 0 n 0) ∧ (cuts h q 0 n 0).length=n ∧
    readWord (n+1:ℕ) h q D =
      Layers.insertion (n+1) ++ recital (n+1) 0 (cuts h q 0 n 0) D := by
  obtain ⟨b,e⟩ := _root_.Superatom.Bins.Bound (p:=n) (i:=0) (f:=0) z (by omega) (by omega) q
  have a := cut_word (n:=n+1) (h:=h) (a:=0) (p:=n) (D:=D) (z:=0)
    z.stops (by omega) (by omega) (by omega) q
  rw [l,Int.natCast_zero,Int.zero_add] at a
  refine ⟨b,e,?_⟩
  rw [readWord,Int.toNat_natCast,a]

theorem sameTape_of_bounded {n : ℕ} {D : Panels} {x : Board}
    (l : D.length=n)
    (f : ∀ ts : List ℕ, Bounded ts → ts.length=n →
      (Possible (n+1:ℕ) (Layers.insertion (n+1) ++ recital (n+1) 0 ts D) origin ↔
        Test (content n x) 0 (rows n x) ts)) :
    SameTape n x D := by
  refine ⟨l,?_⟩
  intro h z q
  obtain ⟨b,e,r⟩ := spoken z l q
  rw [←Int.natCast_succ,r]
  exact f _ b e
end Superatom.Tableaux.Paper

namespace Superatom.Bins

def PhysicalTape : Prop := ∀ {n : ℕ} {ds : List ℕ} {Y : Board},
  2≤n → Typed n ds Y → ds.length<n →
    ∃ D : Panels, D.length=ds.length ∧
      ∀ ts : List ℕ, ds.length=ts.length → stops n ts →
      (Possible n (Layers.insertion n ++ recital n 0 ts D) origin ↔ process n Y ts)
end Superatom.Bins

namespace Superatom.Tableaux.Paper
open Tropical Rows
open Layers (Facet readWord)

theorem obtain_tape (k : ℕ) (give : Bins.PhysicalTape) : Obtained k := by
  intro p μ x shape h c
  obtain ⟨ds,t,w,_⟩ := Bins.entry_columns h c shape
  obtain ⟨D,l,works⟩ := give (n:=p+1+1) (by omega) t (by omega)
  refine ⟨D,sameTape_of_bounded (l.trans w) ?_⟩
  intro ts b e
  have g : Bins.stops (p+1+1) ts := by
    intro j hj
    have i := b.small j hj
    omega
  exact (works ts (w.trans e.symm) g).trans (Bins.process_columns h (by omega) b e)
end Superatom.Tableaux.Paper
