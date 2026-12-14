import BMP.W85.U36

namespace Superatom

def endpoint (n k : ℤ) (μ : ℤ → ℤ) : Schedule := fun i => min n (i+k-μ i)

structure Parts (n k : ℤ) (μ : ℤ → ℤ) : Prop where
  bounded : ∀ i, 1 ≤ i → i ≤ n → 1 ≤ μ i ∧ μ i ≤ k
  decreasing : ∀ i, 1 ≤ i → i < n → μ (i+1) ≤ μ i
variable {l n k : ℤ} {μ : ℤ → ℤ}

theorem Parts.regular (hp : Parts n k μ) : Regular n (endpoint n k μ) := by
  intro i hi hn
  have p := hp.bounded i hi hn
  unfold endpoint
  exact ⟨by omega,by omega,fun e => by have := hp.decreasing i hi e; omega⟩
end Superatom

namespace Superatom.Rows

def extend (μ : Content) : Schedule := fun j => (μ (j-1).toNat : ℤ)

def cuts (h : Schedule) (blocks : Bool) : ℕ → ℕ → ℤ → List ℕ
  | _,0,_ => []
  | i,p+1,f =>
    let r := (i:ℤ)+1
    let a := stopAt blocks r f (h r)
    (a-r).toNat :: cuts h blocks (i+1) p a

def target (n k : ℕ) (μ : Content) : Schedule := endpoint n k (extend μ)
variable {μ : Content} {h : Schedule} {k i p n m : ℕ} {ms : List ℕ}

theorem extend_at (μ : Content) (i : ℕ) : extend μ (i+1)=(μ i : ℤ) := by
  rw [extend,Int.add_sub_cancel,Int.toNat_natCast]

theorem parts (pos : ∀ i, i<n → 0 < μ i)
    (cap : ∀ i, i<n → μ i ≤ k) (weak : ∀ i, i+1<n → μ (i+1) ≤ μ i) :
    Parts n k (extend μ) := by
  constructor
  · intro i a b
    have x := pos (i-1).toNat (by omega)
    have y := cap (i-1).toNat (by omega)
    unfold extend;omega
  · intro i a b
    have x := weak (i-1).toNat (by omega)
    unfold extend
    rw [show (i+1-1).toNat=(i-1).toNat+1 by omega]
    omega

theorem target_at (size : i+p=n) (pp : 0<p) (cap : μ i ≤ k) :
    target n k μ (i+1)=(i:ℤ)+width k μ i p := by
  rw [target,endpoint,extend_at,width]
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pp); omega

theorem direct (size : i+p=n) (cap : ∀ j, j<n → μ j ≤ k) (f : ℤ)
    (agree : ∀ j : ℕ, i ≤ j → j<n → h (j+1)=target n k μ (j+1)) :
    cuts h false i p f = schedule k μ i p := by
  induction p generalizing i f with
  | zero => rfl
  | succ p ih =>
    have first := agree i le_rfl (by omega)
    rw [target_at size (by omega) (cap i (by omega)),width] at first
    simp only [cuts,stopAt,Bool.false_eq_true,if_false,first,schedule]
    exact joinEq List.cons (by omega) (ih (i:=i+1) (by omega) _
      (fun j hj jn => agree j (by omega) jn))

theorem carried (h : Schedule) (i m p : ℕ) :
    cuts h true i (m+p) ((i:ℤ)+m) =
      countdown m ++ cuts h true (i+m) p ((i:ℤ)+m) := by
  induction m generalizing i with
  | zero => simp [countdown]
  | succ m ih =>
    rw [Nat.succ_add,cuts,countdown,List.cons_append]
    have q : stopAt true ((i:ℤ)+1) ((i:ℤ)+(m+1:ℕ)) (h ((i:ℤ)+1)) = (i:ℤ)+(m+1:ℕ) := by
      unfold stopAt
      rw [if_pos rfl,if_neg (by omega)]
    have prev := ih (i+1)
    rw [show i+1+m=i+(m+1) by omega,
       show ((i+1:ℕ):ℤ)+m=(i:ℤ)+(m+1:ℕ) by omega] at prev
    simp only [q]
    exact joinEq List.cons (by omega) prev

theorem first_block (p : ℕ) (f : ℤ) (before : f ≤ i) (pos : 0<m)
    (val : h (i+1)=(i:ℤ)+m) :
    cuts h true i (m+p) f = countdown m ++ cuts h true (i+m) p ((i:ℤ)+m) := by
  rw [← carried h i m p]
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.succ_add,cuts,cuts]
    simp only [stopAt,if_pos (show f<(i:ℤ)+1 by omega),val,
      if_neg (show ¬(i:ℤ)+(m+1:ℕ)<(i:ℤ)+1 by omega)]

theorem Split.cuts_eq (s : Split k μ i p ms) (size : i+p=n)
    (cap : ∀ j, j<n → μ j ≤ k) (f : ℤ) (before : f ≤ i) :
    cuts (target n k μ) true i p f = splitSchedule ms := by
  induction s generalizing f with
  | empty => rfl
  | @step i p ms pos _ ih =>
    have q := width_size k μ i p pos
    have a := target_at size pos (cap i (by omega))
    have step := first_block (p-width k μ i p) f before q.1 a
    rw [show width k μ i p+(p-width k μ i p)=p by omega] at step
    rw [step,ih (by omega) _ (by omega)]
    rfl

theorem peeled (cap : ∀ j, j<p+1 → μ j ≤ k) :
    cuts (peel (target (p+1) k μ)) false 0 (p+1) 0 = 0 :: schedule k μ 1 p := by
  rw [cuts]
  have t : stopAt false 1 0 (peel (target (p+1) k μ) 1) = 1 := by simp [stopAt,peel]
  simp only [Int.natCast_zero,Int.zero_add,t,Int.sub_self,Int.toNat_zero,Nat.zero_add]
  exact congrArg (List.cons 0)
    (direct (by omega) cap _ (fun j hj _ => by rw [peel,if_neg (by omega)]))
end Superatom.Rows

namespace Superatom.Rows
variable {n : ℕ} {h : Schedule} {μ : Content} {B : List Row} {u : Row}

theorem regular_peel (reg : Regular n h) : Regular n (peel h) := by
  intro i lo hi
  have q := reg i lo hi
  have hi' := reg.peeled i lo hi
  refine ⟨hi'.1,le_trans hi'.2 q.2.1,?_⟩
  intro nxt
  have a := reg (i+1) (by omega) (by omega)
  have e := q.2.2 nxt
  rw [peel,peel,if_neg (by omega : i+1 ≠ 1)]
  split <;> omega
end Superatom.Rows

namespace Superatom.Tableaux.Paper
open Tropical Rows
open Layers (Facet readWord)

def SameTape (n : ℕ) (x : Board) (D : List (List Facet)) :=
  D.length=n ∧ ∀ h : Schedule, Regular n h → ∀ q : Bool,
    Possible (n+1) (readWord (n+1) h q D) origin ↔
      Test (content n x) 0 (rows n x) (cuts h q 0 n 0)

def Obtained (k : ℕ) :=
  ∀ {p : ℕ} {μ : Content} {x : Board},
    Shape k (p+1) μ → Table (p+1) x → content (p+1) x=μ →
    ∃ D, SameTape (p+1) x D

theorem meet_from_sameTape (k : ℕ) (source : Obtained k) : RowMeet k := by
  intro p μ x ms s t c b
  obtain ⟨D,l,a⟩ := source s t c
  let h := target (p+1) k μ
  have z : Regular (p+1:ℕ) h := (parts s.pos s.cap s.weak).regular
  have v := Layers.schedules (l:=(↑(p+1:ℕ):ℤ)+1) z (by omega) (by omega) D (by omega)
  have y : Regular (p+1:ℕ) (peel h) := regular_peel z
  rw [a h z false, a h z true, a (peel h) y false, c] at v
  have m : 0+(p+1)=p+1 := by omega
  have e := direct (h:=h) m s.cap 0 (fun _ _ _ => rfl)
  dsimp only [h] at e v
  rwa [e,b.cuts_eq m s.cap 0 (by omega),peeled s.cap] at v
end Superatom.Tableaux.Paper
