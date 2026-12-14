import BMP.W85.U17

namespace Superatom.Layers

abbrev Signs := ℕ × ℕ

def join (u v : Signs) : Signs := (u.1+(v.1-u.2),v.2+(u.2-v.1))

def height (u : Signs) : ℤ := (u.2:ℤ)-u.1

def gap (u : Signs) : ℕ := u.1-u.2

def Pure (u : Signs) : Prop := u.1=0 ∨ u.2=0

def scale (m : ℕ) (u : Signs) : Signs := (m*u.1,m*u.2)

def reduce : List Signs → Signs
  | [] => (0,0)
  | q::qs => join q (reduce qs)

inductive Record
  | rest (i : ℤ)
  | cell (r : ℤ) (a : Weight) (sign : Signs)

def count : Record → Signs
  | .rest _ => (0,0)
  | .cell _ _ u => u

def coherent (l s : ℤ) : Record → Prop
  | .rest _ => True
  | .cell _ a u => NN a ∧ height u=net l s a ∧ Pure u

def raw (w : List Record) := reduce (w.map count)

def ready (l s : ℤ) (w : List Record) := ∀ x ∈ w, coherent l s x

inductive Alter (l s : ℤ) : Record → Record → Prop
  | one {a : Weight} {u : Signs} (r : ℤ) (lo : 0<u.1) :
    Alter l s (.cell r a u) (.cell r (transfer l s 1 a) (u.1-1,u.2+1))

inductive Edit (l s : ℤ) : List Record → List Record → Prop
  | right {x u v} : (count x).2<(raw u).1 → Edit l s u v → Edit l s (x::u) (x::v)
  | left {x y u} : (raw u).1≤(count x).2 → Alter l s x y → Edit l s (x::u) (y::u)

inductive Journey (l s : ℤ) : List Record → ℕ → List Record → Prop
  | start (u) : Journey l s u 0 u
  | extend {u v w n} : Journey l s u n v → Edit l s v w → Journey l s u (n+1) w

inductive Counted (l s : ℤ) : Record → ℕ → Record → Prop
  | zero (x) : Counted l s x 0 x
  | cell {a : Weight} {u : Signs} (r : ℤ) (n : ℕ) (lo : n≤u.1) :
    Counted l s (.cell r a u) n (.cell r (transfer l s n a) (u.1-n,u.2+n))

inductive Plan (l s : ℤ) : List Record → ℕ → List Record → Prop
  | empty : Plan l s [] 0 []
  | step {x y a b u v} : Counted l s x a y → Plan l s u b v →
    b ≤ (raw u).1 - (count x).2 →
    (0<a → b=(raw u).1-(count x).2) → Plan l s (x::u) (a+b) (y::v)
variable {l s : ℤ} {x y z : Record} {u v w : List Record} {a b n : ℕ}

theorem Counted.signs (h : Counted l s x a y) :
    a≤(count x).1 ∧ (count y).1+a=(count x).1 ∧
    (count y).2=(count x).2+a := by
  cases h with
  | zero => simp
  | cell => exact ⟨by assumption,Nat.sub_add_cancel (by assumption),rfl⟩

theorem Counted.succ (h : Counted l s x a y) (g : Alter l s y z) :
    Counted l s x (a+1) z := by
  cases h with
  | zero =>
    cases g with
    | one r lo => exact .cell _ 1 lo
  | @cell v q r _ lo =>
    cases g with
    | one _ hi =>
      have t : transfer l s 1 (transfer l s a v)=transfer l s ((a+1:ℕ):ℤ) v := by
        funext j
        simp only [transfer,Int.natCast_succ]
        split <;> split <;> omega
      rw [t,show q.1-a-1=q.1-(a+1) by omega,show q.2+a+1=q.2+(a+1) by omega]
      exact .cell r (a+1) (by change 0<q.1-a at hi;omega)

theorem raw_cons (x : Record) (u : List Record) : raw (x::u)=join (count x) (raw u) := rfl

theorem Plan.signs (h : Plan l s u n v) :
    n≤(raw u).1 ∧ (raw v).1+n=(raw u).1 ∧ (raw v).2=(raw u).2+n := by
  induction h with
  | empty => simp [raw,reduce]
  | @step x y a b u v cell _ right prior ih =>
    have t := cell.signs
    simp only [raw_cons,join]
    by_cases pos : 0<a
    · have e := prior pos
      omega
    · omega

theorem Plan.stationary (l s : ℤ) (u : List Record) : Plan l s u 0 u := by
  induction u with
  | nil => exact .empty
  | cons x u ih =>
    exact .step (.zero x) ih (Nat.zero_le _) (fun p => by omega)

theorem Plan.succ (h : Plan l s u n v) (g : Edit l s v w) : Plan l s u (n+1) w := by
  induction h generalizing w with
  | empty => cases g
  | @step x y a b u v cell t right prior ih =>
    have st := cell.signs
    have tail := t.signs
    cases g with
    | right can move =>
      have z : a=0 := by
        by_contra nz
        have e := prior (by omega)
        omega
      rw [Nat.add_assoc]
      exact .step cell (ih move) (by omega) (fun q => by omega)
    | left last move =>
      have full : b=(raw u).1-(count x).2 := by
        by_cases pos : 0<a
        · exact prior pos
        · omega
      rw [show a+b+1=a+1+b by omega]
      exact .step (cell.succ move) t right (fun _ => full)

theorem Journey.plan (h : Journey l s u n v) : Plan l s u n v := by
  induction h with
  | start => exact Plan.stationary _ _ _
  | extend _ e ih => exact ih.succ e

def projectLetter (l : ℤ) : Record → Symbol
  | .rest t => Symbol.cmp t
  | .cell r A _ => Symbol.mark (flag l r A)

def projectTape (l : ℤ) (u : List Record) := u.map (projectLetter l)

theorem credit_budget {e f E q : ℕ} (limit : b ≤ E-f) (prior : 0<a → b=E-f)
    (all : a+b=e+(E-f)-q) : a=e-q ∧ b=E-(f+(q-e)) := by
  by_cases pos : 0<a
  · have eq := prior pos
    omega
  omega

theorem one_unit {q m : ℕ} {A B : Weight} {z : Signs} {r : ℤ} {U V : List Symbol}
    (hl : 1<l) (ha : NN A) (hb : NN B)
    (balance : height z=net l s A) (start : Pure z)
    (finish : Pure (z.1-m,z.2+m))
    (spent : m=z.1-q) (shift : B=transfer l s m A)
    (rest : Credit.Flow l s (z.2+(q-z.1)) U V) :
    Credit.Flow l s q (Symbol.mark (flag l r A)::U) (Symbol.mark (flag l r B)::V) := by
  obtain ⟨up,down⟩ := hasSigns (by omega : 0<l) ha r s
  unfold height at balance
  unfold Pure at start
  change z.1-m=0 ∨ z.2+m=0 at finish
  refine Credit.Flow.cell (e:=z.1) (f:=z.2) (t:=m)
    start finish spent ?_ ?_ ?_ ?_ ?_ rest
  · intro h
    exact down.mpr (by omega)
  · intro h
    exact up.mpr (by omega)
  · intro h p
    have v := up.mp p
    omega
  · intro he hf
    exact flag_flat hl ha (by omega : net l s A=0) r
  · by_cases zero : m=0
    · rw [if_pos zero]
      have eq : B=A := by rw [shift,zero];funext j;simp [transfer]
      rw [eq]
    rw [if_neg zero]
    have t : (m:ℤ)= -(net l s A) := by omega
    rw [t] at shift
    exact (flag_turn hl ha hb shift r).symm

theorem Counted.credit {q : ℕ} {U V : List Symbol} (c : Counted l s x a y)
    (hl : 1<l) (ok : coherent l s x) (done : coherent l s y)
    (spent : a=(count x).1-q)
    (tail : Credit.Flow l s ((count x).2+(q-(count x).1)) U V) :
    Credit.Flow l s q (projectLetter l x::U) (projectLetter l y::V) := by
  cases c with
  | zero =>
    cases x with
    | rest j =>
      simp only [count,Nat.sub_zero,Nat.zero_add] at tail
      exact .pause j tail
    | cell r A z =>
      refine one_unit (m:=0) (z:=z) (A:=A) (B:=A) (r:=r) hl
        ok.1 done.1 ok.2.1 ok.2.2 ?_ spent ?_ tail
      · rw [Nat.sub_zero,Nat.add_zero]
        exact done.2.2
      · funext j
        simp [transfer]
  | @cell A z r _ _ =>
    exact one_unit (m:=a) (z:=z) (A:=A) (r:=r) hl ok.1 done.1
      ok.2.1 ok.2.2 done.2.2 spent rfl tail

theorem Plan.credit {q : ℕ} (h : Plan l s u n v) (hl : 1<l)
    (hu : ready l s u) (hv : ready l s v) (all : n=(raw u).1-q) :
    Credit.Flow l s q (projectTape l u) (projectTape l v) := by
  induction h generalizing q with
  | empty => exact .done q
  | @step x y a b u v c _ hs hp ih =>
    rw [raw_cons] at all
    simp only [join] at all
    obtain ⟨hd,tl⟩ := credit_budget hs hp all
    have ok := hu x (by simp)
    have done := hv y (by simp)
    have tail := ih (q:=(count x).2+(q-(count x).1))
      (fun z m => hu z (List.mem_cons_of_mem _ m))
      (fun z m => hv z (List.mem_cons_of_mem _ m)) tl
    exact c.credit hl ok done hd tail

theorem Journey.consume (h : Journey l s u n v) (hl : 1<l)
    (hu : ready l s u) (hv : ready l s v) (all : n=(raw u).1) :
    Possible l (Symbol.cmp s :: projectTape l u) origin ↔ Possible l (projectTape l v) origin :=
  Credit.consume hl (h.plan.credit (q:=0) hl hu hv (by rw [Nat.sub_zero]; exact all))
end Superatom.Layers
