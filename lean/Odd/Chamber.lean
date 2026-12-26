import Odd.RadialRegions

/-! A falsification test for regional prices. Each state records both
excesses and the full weak order of X,Y,-X-Y and 0, including ties.
All tests are on the actual six-layer relation at a single rank. -/
namespace E612.Odd.Chamber
open Port Sector
set_option maxHeartbeats 4000000

/-- Ordered excesses followed by six comparisons. -/
structure Key where
  p : ℕ
  q : ℕ
  x : Ordering
  y : Ordering
  z : Ordering
  xy : Ordering
  xz : Ordering
  yz : Ordering
  deriving DecidableEq

def key (H t : ℕ) (a b : Letter) : Key :=
  let x := (a.1 : ℤ) - ↑(H*t)
  let y := (b.1 : ℤ) - ↑(H*t)
  let z := -x-y
  ⟨a.2,b.2,compare x 0,compare y 0,compare z 0,compare x y,compare x z,compare y z⟩

structure Plane where
  c : ℝ
  u : ℝ
  v : ℝ

abbrev Model := Key → Plane
def value (H t : ℕ) (M : Model) : Rate := fun a b =>
  let f := M (key H t a b)
  f.c + f.u*a.1 + f.v*b.1

structure Row where
  weight : ℕ
  a : Letter
  b : Letter
  c : Letter

structure Bill where
  k : Key
  n : ℤ
  x : ℤ
  y : ℤ

abbrev Ledger := List Bill

def total (M : Model) : Ledger → ℝ
  | [] => 0
  | j::l => j.n*(M j.k).c+j.x*(M j.k).u+j.y*(M j.k).v + total M l

def add (k : Key) (n : ℤ) (x y : ℕ) : Ledger → Ledger
  | [] => [⟨k,n,n*x,n*y⟩]
  | j::l => if k=j.k then ⟨k,j.n+n,j.x+n*x,j.y+n*y⟩::l else j::add k n x y l

theorem added (M : Model) (k : Key) (n : ℤ) (x y : ℕ) (l : Ledger) :
    total M (add k n x y l) =
      n*((M k).c+(M k).u*x+(M k).v*y) + total M l := by
  induction l with
  | nil => simp [add,total];ring
  | cons j l ih =>
    rw [add]
    split
    · next eq => subst k;simp [total];ring
    · rw [total,ih,total];ring

def post (H t : ℕ) (a b : Letter) (n : ℤ) (l : Ledger) :=
  add (key H t a b) n a.1 b.1 l

def accounts (H t : ℕ) : List Row → Ledger
  | [] => []
  | e::l =>
    let m := (e.weight : ℤ)
    post H t e.a e.b m (post H t e.b e.c (-m)
       (post H t e.c e.b m (post H t e.b e.a (-m) (accounts H t l))))

def mass (H t : ℕ) : List Row → ℤ
  | [] => 0
  | e::l => (e.weight : ℤ)*((e.b.1:ℤ)-↑(H*t))+mass H t l

def clears (l : Ledger) := l.all (fun j => decide (j.n=0 ∧ j.x=0 ∧ j.y=0))

theorem zero (M : Model) (l : Ledger) (ok : clears l=true) : total M l=0 := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    simp only [clears,List.all_cons, Bool.and_eq_true,decide_eq_true_eq] at ok
    simp [total,ih ok.2,ok.1.1,ok.1.2.1,ok.1.2.2]

def legal (H r t : ℕ) (l : List Row) :=
  l.all (fun e => decide (Port.valid r H t r e.a e.b e.c))

/-- Only the antisymmetric part has to agree with the model, and only
on the two cuts of each supplied row. -/
def matchesOn (H t : ℕ) (l : List Row) (P : Rate) (M : Model) :=
  ∀ e ∈ l, P e.a e.b - P e.b e.a + P e.c e.b - P e.b e.c =
    value H t M e.a e.b - value H t M e.b e.a +
    value H t M e.c e.b - value H t M e.b e.c

variable {H r t : ℕ} {l : List Row} {P : Rate} {M : Model}

theorem charge (h : Port.Good H r t P) (ok : legal H r t l=true) (m : matchesOn H t l P M) :
    total M (accounts H t l) ≤ 2*(mass H t l : ℝ) := by
  induction l with
  | nil => simp [accounts,total,mass]
  | cons e l ih =>
    simp only [legal,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨_,_,u,v⟩ := Port.check ok.1
    have a := h _ _ _ u
    have b := h _ _ _ v
    have rest := ih ok.2 (fun j hj => m j (List.mem_cons_of_mem _ hj))
    have s := m e (by simp)
    unfold Pays at a b
    have step : value H t M e.a e.b - value H t M e.b e.a +
        value H t M e.c e.b - value H t M e.b e.c ≤
        2*((e.b.1 : ℝ)-↑(H*t)) := by linarith only [s,a,b]
    have mul := mul_le_mul_of_nonneg_left step (Nat.cast_nonneg (α:=ℝ) e.weight)
    simp only [accounts,post,added,mass,Int.cast_add,Int.cast_mul,Int.cast_neg,
      Int.cast_natCast,Int.cast_sub]
    unfold value at mul
    linarith only [mul,rest]

def certified (H r t : ℕ) (l : List Row) :=
  legal H r t l && decide (mass H t l < 0) && clears (accounts H t l)

theorem obstruction (check : certified H r t l=true) (h : Port.Good H r t P) :
    ¬matchesOn H t l P M := by
  intro m
  simp only [certified,Bool.and_eq_true,decide_eq_true_eq] at check
  have step := charge h check.1.1 m
  rw [zero M _ check.2] at step
  have neg : (mass H t l:ℝ)<0 := by exact_mod_cast check.1.2
  linarith

theorem excludes (check : certified H r t l=true) (M : Model) :
    ¬Port.Good H r t (value H t M) :=
  fun h => obstruction (M:=M) check h (fun _ _ => rfl)

end E612.Odd.Chamber
