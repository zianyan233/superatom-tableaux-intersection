import BMP.W85.U20

namespace Superatom.Bins

abbrev Vec := ℕ → ℕ

def prev (n i : ℕ) := if i=0 then n-1 else i-1

def nxt (n i : ℕ) := if i+1<n then i+1 else 0

def dist (n i j : ℕ) := if j≤i then i-j else n+i-j

def transfer (n i : ℕ) (a : Vec) : Vec := fun j =>
  if j=i then a j-1 else if j=prev n i then a j+1 else a j

def mass : ℕ → Vec → ℕ
  | 0, _ => 0
  | n+1, a => mass n a+a n

def Fits (n : ℕ) (d a : Vec) := ∀ i<n, a i ≤ d i

def loss (d a : Vec) : Vec := fun i => a i-d i

def excess (n : ℕ) (d a : Vec) := mass n (loss d a)
variable {n i j : ℕ} {a b d : Vec}

theorem pv (hi : i<n) : prev n i<n := by unfold prev;split <;> omega

theorem nx (hi : i<n) : nxt n i<n := by unfold nxt;split <;> omega

theorem pn (hi : i<n) : prev n (nxt n i)=i := by
  unfold prev nxt
  split <;> split <;> omega

theorem np (hi : i<n) : nxt n (prev n i)=i := by
  unfold nxt prev
  split <;> split <;> omega

theorem ne_p (hn : 2≤n) (_hi : i<n) : prev n i≠i := by
  unfold prev
  split <;> omega

theorem dec (hi : i<n) (hj : j<n) (ne : j≠i) :
    dist n (prev n i) j < dist n i j := by
  unfold dist prev
  split <;> split <;> split <;> omega

theorem mm (h : ∀ j<n, a j ≤ b j) : mass n a ≤ mass n b := by
  induction n with
  | zero => simp only [mass,le_refl]
  | succ k ih =>
    have r := ih (fun i e => h i (by omega))
    have s := h k (by omega)
    simp only [mass]
    omega

theorem at_mass (h : ∀ j<n, a j ≤ b j) (hi : i<n) :
    mass n a+b i ≤ mass n b+a i := by
  induction n with
  | zero => omega
  | succ k ih =>
    have g : ∀ j<k, a j ≤ b j := fun j e => h j (by omega)
    simp only [mass]
    by_cases eq : i=k
    · subst i; have := mm g;omega
    have r := ih g (by omega)
    have s := h k (by omega)
    omega

theorem deficit (h : mass n a ≤ mass n d) (hi : i<n) (s : d i<a i) :
    ∃ j<n, a j<d j := by
  by_contra no
  have p : ∀ j<n, d j≤a j := fun j e => Nat.le_of_not_lt (fun q => no ⟨j,e,q⟩)
  have z := at_mass p hi
  omega

theorem mass_update (hi : i<n) (e : ∀ j, j≠i → a j=b j) :
    mass n a+b i=mass n b+a i := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [mass]
    by_cases eq : i=k
    · subst i
      have r := mm (a:=a) (b:=b) (n:=k) (fun j h => le_of_eq (e j (by omega)))
      have s := mm (a:=b) (b:=a) (n:=k) (fun j h => ge_of_eq (e j (by omega)))
      omega
    have r := ih (by omega)
    rw [e k (by omega)]
    omega

theorem impulse (hn : 2≤n) (hi : i<n) (a : Vec) :
    transfer n i a i=a i-1 ∧ transfer n i a (prev n i)=a (prev n i)+1 := by
  simp [transfer,ne_p hn hi]

theorem two_mass (hn : 2≤n) (hi : i<n)
    (e : ∀ j, j≠i → j≠prev n i → a j=b j) :
    mass n a+b i+b (prev n i)=mass n b+a i+a (prev n i) := by
  let w : Vec := fun j => if j=i then b j else a j
  have u := mass_update (a:=a) (b:=w) hi (fun j x => by simp [w,x])
  have v := mass_update (a:=w) (b:=b) (pv hi) (fun j x => by
    by_cases q : j=i
    · simp [w,q]
    simp [w,q,e j q x])
  simp only [w,if_pos rfl,if_neg (ne_p hn hi)] at u v
  omega

theorem conserved (hn : 2≤n) (hi : i<n) (u : 0<a i) :
    mass n (transfer n i a) = mass n a := by
  have q := two_mass (a:=transfer n i a) (b:=a) hn hi
    (fun j x y => by simp [transfer,x,y])
  have p := impulse hn hi a
  omega

theorem nonincrease (hn : 2≤n) (hi : i<n) (u : d i<a i) :
    excess n d (transfer n i a) ≤ excess n d a ∧
      (excess n d a ≤ excess n d (transfer n i a) → d (prev n i)≤a (prev n i)) := by
  have q := two_mass (a:=loss d (transfer n i a)) (b:=loss d a) hn hi
    (fun j x y => by simp [loss,transfer,x,y])
  have p := impulse hn hi a
  unfold excess
  unfold loss at q ⊢
  omega

theorem capacity_induct (hn : 2≤n) (d : Vec) (P : Vec → Prop)
    (base : ∀ a, Fits n d a → P a)
    (step : ∀ a i, i<n → d i<a i → P (transfer n i a) → P a)
    (a : Vec) (small : mass n a≤mass n d) : P a := by
  by_contra no
  let Bad : ℕ → Prop := fun z =>
    ∃ a, mass n a≤mass n d ∧ ¬P a ∧ excess n d a=z
  have minimum : ∀ k, Bad k → ∃ m, Bad m ∧ ∀ j, Bad j → m≤j := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro h
      by_cases u : ∃ j, j<k ∧ Bad j
      · obtain ⟨j,l,hj⟩ := u
        exact ih j l hj
      exact ⟨k,h,fun j hj => Nat.le_of_not_lt (fun l => u ⟨j,l,hj⟩)⟩
  obtain ⟨m,⟨b,bm,bad,be⟩,least⟩ := minimum (excess n d a) ⟨a,small,no,rfl⟩
  have over : ∃ i<n, d i<b i := by
    by_contra ng
    exact bad (base b (fun i hi => Nat.le_of_not_lt (fun z => ng ⟨i,hi,z⟩)))
  obtain ⟨i,il,ex⟩ := over
  obtain ⟨j,jl,defi⟩ := deficit bm il ex
  suffices travel : ∀ t, ∀ a : Vec, ∀ p<n, mass n a≤mass n d → ¬P a →
      excess n d a=m → d p<a p → a j<d j → dist n p j≤t → False from
    travel _ b i il bm bad be ex defi le_rfl
  intro t
  induction t with
  | zero =>
    intro v p hp _ _ _ s e f
    unfold dist at f
    split at f
    · have h : j=p := by omega
      rw [h] at e
      omega
    omega
  | succ t ih =>
    intro v p hp mv bv eq sur defj len
    let w := transfer n p v
    have nw : ¬P w := fun h => bv (step v p hp sur h)
    have mw : mass n w≤mass n d := by
      rw [show w=transfer n p v from rfl,conserved hn hp (by omega)]
      exact mv
    have mmin := least _ ⟨w,mw,nw,rfl⟩
    obtain ⟨sm,recv⟩ := nonincrease hn hp sur
    have ge : excess n d v≤excess n d (transfer n p v) := by
      unfold w at mmin
      omega
    have fromp := recv ge
    have jnp : j≠p := by intro e;subst p;omega
    have jnr : j≠prev n p := by intro e;rw [e] at defj;omega
    have shorter := dec hp jl jnp
    refine ih w (prev n p) (pv hp) mw nw ?_ ?_ ?_ (by omega)
    · unfold w;omega
    · unfold w;rw [(impulse hn hp v).2];omega
    · simpa [w,transfer,jnp,jnr] using defj
end Superatom.Bins

namespace Superatom.Bins

abbrev Board := List Vec

def eps (n i : ℕ) : Board → ℕ
  | [] => 0
  | a::b => a i + (eps n i b - a (prev n i))

inductive Up (n i : ℕ) : Board → Board → Prop
  | here {a : Vec} {b : Board} : eps n i b ≤ a (prev n i) → 0<a i →
      Up n i (a::b) (transfer n i a::b)
  | later {a : Vec} {b c : Board} : a (prev n i)<eps n i b → Up n i b c →
      Up n i (a::b) (a::c)

inductive Walk (n : ℕ) (d : Vec) : Board → Board → Prop
  | done (b : Board) : Walk n d b b
  | front {b c z : Board} {i : ℕ} : i<n → d i<eps n i b → Up n i b c →
      Walk n d c z → Walk n d b z

def Valid (n L : ℕ) : Board → Prop
  | [] => True
  | a::b => mass n a≤L ∧ Valid n L b

def Peak (n : ℕ) (d : Vec) (b : Board) := ∀ i<n, eps n i b≤d i

def rem (n : ℕ) (d a : Vec) : Vec := fun i => if i<n then d i-a i+a (prev n i) else d i
variable {n L i : ℕ} {a d : Vec} {b c z : Board}

theorem Up.shift (hn : 2≤n) (hi : i<n) (u : Up n i b c) :
    eps n i b=eps n i c+1 := by
  induction u with
  | @here r t small pos =>
    simp only [eps]
    have p := impulse hn hi r
    omega
  | later gt _ ih =>
    simp only [eps]
    omega

theorem Up.preserves (hn : 2≤n) (hi : i<n) (u : Up n i b c)
    (h : Valid n L b) : Valid n L c := by
  induction u with
  | here _ pos =>
    rw [Valid,conserved hn hi pos]
    exact h
  | later _ _ ih => exact ⟨h.1,ih h.2⟩

theorem Up.exists (n i : ℕ) (b : Board) (h : 0<eps n i b) :
    ∃ c, Up n i b c := by
  induction b with
  | nil => simp [eps] at h
  | cons a b ih =>
    rw [eps] at h
    by_cases e : eps n i b≤a (prev n i)
    · exact ⟨_,.here e (by omega)⟩
    obtain ⟨c,r⟩ := ih (by omega)
    exact ⟨_,.later (by omega) r⟩

theorem Walk.trans (u : Walk n d b c) (v : Walk n d c z) : Walk n d b z := by
  induction u with
  | done => exact v
  | front hi q step _ ih => exact .front hi q step (ih v)

theorem Up.length (u : Up n i b c) : c.length=b.length := by
  induction u with
  | here => rfl
  | later _ _ ih => simp only [List.length_cons,ih]

theorem Walk.length (w : Walk n d b c) : c.length=b.length := by
  induction w with
  | done => rfl
  | front _ _ step _ ih => exact ih.trans step.length

theorem transfer_front (hn : 2≤n) (hi : i<n) (q : d i<a i)
    (ok : Valid n L b) : ∃ c, Valid n L c ∧ Walk n d (a::b) (transfer n i a::c) := by
  suffices claim : ∀ t, ∀ b : Board, Valid n L b → eps n i b≤t →
      ∃ c, Valid n L c ∧ Walk n d (a::b) (transfer n i a::c) from claim _ b ok le_rfl
  intro t
  induction t with
  | zero =>
    intro b vb e
    exact ⟨b,vb,.front hi (by rw [eps];omega) (.here (by omega) (by omega)) (.done _)⟩
  | succ t ih =>
    intro b vb e
    by_cases cmp : eps n i b≤a (prev n i)
    · exact ⟨b,vb,.front hi (by rw [eps];omega) (.here cmp (by omega)) (.done _)⟩
    obtain ⟨c,u⟩ := Up.exists n i b (by omega)
    have dec := u.shift hn hi
    obtain ⟨z,vz,steps⟩ := ih c (u.preserves hn hi vb) (by omega)
    exact ⟨z,vz,.front hi (by rw [eps];omega) (.later (by omega) u) steps⟩

theorem mass_step (k : ℕ) (a : Vec) : mass (k+1) a=mass k a+a k := rfl

theorem rotated_mass (n : ℕ) (a : Vec) :
    mass n (fun i => a (prev n i)) = mass n a := by
  cases n with
  | zero => rfl
  | succ k =>
    have shift : ∀ t, mass (t+1) (fun i => a (prev (k+1) i))=a k+mass t a := by
      intro t
      induction t with
      | zero => simp [mass,prev]
      | succ t ih =>
        rw [mass,ih,show prev (k+1) (t+1)=t by simp [prev],mass_step t a]
        omega
    rw [shift k,mass_step k a,Nat.add_comm]

theorem pointwise_sum (n : ℕ) (a b c e : Vec)
    (h : ∀ i<n, a i+b i=c i+e i) :
    mass n a+mass n b=mass n c+mass n e := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have x := ih (fun i hi => h i (by omega))
    have y := h k (by omega)
    simp only [mass]
    omega

theorem rem_mass (h : Fits n d a) : mass n (rem n d a)=mass n d := by
  have e := pointwise_sum n (rem n d a) a d (fun j => a (prev n j)) (by
    intro i hi
    have le := h i hi
    simp only [rem,if_pos hi]
    omega)
  rw [rotated_mass] at e
  omega

theorem peak_cons : Peak n d (a::b) ↔ Fits n d a ∧ Peak n (rem n d a) b := by
  constructor
  · intro q
    constructor
    · intro i hi
      have s := q i hi
      rw [eps] at s
      omega
    · intro i hi
      have s := q i hi
      rw [eps] at s
      simp only [rem,if_pos hi]
      omega
  · rintro ⟨r,t⟩ i hi
    have s := r i hi
    have u := t i hi
    simp only [rem,if_pos hi] at u
    rw [eps]
    omega

theorem Walk.cons (h : Fits n d a) (p : Walk n (rem n d a) b c) :
    Walk n d (a::b) (a::c) := by
  induction p with
  | done => exact .done _
  | front hi q step _ ih =>
    have le := h _ hi
    simp only [rem,if_pos hi] at q
    exact .front hi (by rw [eps];omega) (.later (by omega) step) ih

theorem normalize (hn : 2≤n) (b : Board) (d : Vec) (h : Valid n (mass n d) b) :
    ∃ c, Walk n d b c ∧ Peak n d c := by
  suffices use : ∀ t, ∀ b : Board, ∀ d, b.length=t → Valid n (mass n d) b →
      ∃ c, Walk n d b c ∧ Peak n d c from use _ b d rfl h
  intro t
  induction t with
  | zero =>
    intro b d len _
    cases b with
    | nil => exact ⟨_,.done _,fun _ _ => Nat.zero_le _⟩
    | cons a b => simp at len
  | succ t ih =>
    intro v d len ok
    cases v with
    | nil => simp at len
    | cons a b =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      let P := fun a : Vec => ∀ b : Board, b.length=t → Valid n (mass n d) b →
        ∃ c, Walk n d (a::b) c ∧ Peak n d c
      have start : ∀ a, Fits n d a → P a := by
        intro v small bs length valid
        have hv : Valid n (mass n (rem n d v)) bs := by rw [rem_mass small];exact valid
        obtain ⟨cs,w,top⟩ := ih bs (rem n d v) length hv
        exact ⟨_,w.cons small,peak_cons.mpr ⟨small,top⟩⟩
      have step : ∀ a i, i<n → d i<a i → P (transfer n i a) → P a := by
        intro v i hi surplus good tail size valid
        obtain ⟨cs,vc,w⟩ := transfer_front hn hi surplus valid
        have size' : cs.length=tail.length := by simpa using w.length
        obtain ⟨z,walk,peak⟩ := good cs (size'.trans size) vc
        exact ⟨z,w.trans walk,peak⟩
      exact (capacity_induct hn d P start step a ok.1) b len ok.2
end Superatom.Bins

namespace Superatom.Bins

structure Bus (n : ℕ) (d a v c u : Vec) : Prop where
  current : ∀ i<n, v i+u i=a i+u (nxt n i)
  room : ∀ i<n, v i≤d i
  full : ∀ i<n, v i<d i → u i=0
  debit : ∀ i<n, c i+v i=d i+a (prev n i)
  outside : ∀ i, n≤i → v i=a i ∧ c i=d i
variable {n i : ℕ} {a b d u v c : Vec}

theorem next_mass (n : ℕ) (a : Vec) : mass n (fun i => a (nxt n i))=mass n a := by
  let w : Vec := fun i => a (nxt n i)
  have x := rotated_mass n w
  have e : ∀ j<n, w (prev n j)=a j := by
    intro j hj
    unfold w
    rw [np hj]
  have p := mm (n:=n) (a:=fun j => w (prev n j)) (b:=a) (fun j h => le_of_eq (e j h))
  have q := mm (n:=n) (a:=a) (b:=fun j => w (prev n j)) (fun j h => ge_of_eq (e j h))
  change mass n w=mass n a
  omega

theorem Bus.sums (s : Bus n d a v c u) : mass n v=mass n a ∧ mass n c=mass n d := by
  have x := pointwise_sum n v u a (fun i => u (nxt n i)) s.current
  have y := pointwise_sum n c v d (fun i => a (prev n i)) s.debit
  rw [next_mass] at x
  rw [rotated_mass] at y
  omega

theorem Bus.lower (s : Bus n d a v c u) (hi : i<n) : min (a i) (d i)≤v i := by
  by_cases e : v i<d i
  · have f := s.full i hi e
    have k := s.current i hi
    omega
  omega

theorem Bus.complete (s : Bus n d a v c u) (hi : i<n) (e : v (nxt n i)<d (nxt n i)) :
    v i=min (a i) (d i) := by
  have z := s.full _ (nx hi) e
  have x := s.current i hi
  have r := s.room i hi
  have low := s.lower hi
  omega
end Superatom.Bins
