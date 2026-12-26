import Odd.TileTaper
import Odd.JumpBalance

/-! The radial correction from v25, with a completely arbitrary scalar
at each rank. Each row is a mixed-rank walk with two diagonal ends.
All checks use both orientations of actual six-layer contacts. -/
namespace E612.Odd.Radial
open Port Sector
open Jump.Balance (Ledger add total added zeroed)
set_option maxHeartbeats 5000000

def phi (H t : ℕ) (a b : Letter) : ℤ :=
  let x := (a.1 : ℤ) - ↑(H*t)
  let y := (b.1 : ℤ) - ↑(H*t)
  let radius := max (max x.natAbs y.natAbs) (x+y).natAbs
  let magnitude : ℤ := ↑(Taper.gap H t a b * radius)
  if 0 < Taper.signed H t a b then magnitude else -magnitude

def skew (H t : ℕ) (a b : Letter) := phi H t a b - phi H t b a

/-- Even the symmetric part of each price may be freely chosen. -/
def Fits (L H t : ℕ) (P : Sector.Family) (A : Rate) (g : ℕ → ℝ) :=
  ∀ r, L ≤ r → r ≤ H → ∀ a b, flux P r a b =
    A a b - A b a + (skew H t a b : ℝ)*g r

def adjust (H t : ℕ) (A : Rate) (g : ℕ → ℝ) (r : ℕ) : Rate :=
  fun a b => A a b + (phi H t a b : ℝ)*g r

variable {L H t : ℕ} {P : Sector.Family} {A : Rate} {g : ℕ → ℝ}

theorem adjusts (L H t : ℕ) (A : Rate) (g : ℕ → ℝ) :
    Fits L H t (adjust H t A g) A g := by
  intro r _ _ a b
  simp only [flux,adjust,skew,Int.cast_sub]
  ring

/-- A ledger key (r,0) pairs only with the coefficient g(r). -/
def account (g : ℕ → ℝ) (i j : ℕ) := if j=0 then g i else 0

def tally (H t : ℕ) : Letter → Letter → List Port.Step → Ledger
  | _,_,[] => []
  | a,b,(r,c)::l => add (r,0) (skew H t a b - skew H t b c) (tally H t b c l)

theorem path (low : 2 ≤ L) (h : ∀ r, L≤r → r≤H → Port.Good H r t (P r))
    (fit : Fits L H t P A g) (a b : Letter) (l : List Port.Step)
    (ok : walk L H t a b l = true) :
    A a b - A b a + total (account g) (tally H t a b l) + 2*↑(H*t*l.length)
      ≤ 2*(mass b l : ℝ) := by
  induction l generalizing a b with
  | nil =>
    rw [walk,decide_eq_true_eq] at ok
    simp [ok,tally,total,mass]
  | cons s l ih =>
    obtain ⟨r,c⟩ := s
    rw [walk,Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨lo,hi,i,j⟩ := Port.check ok.1
    have go := h r lo hi _ _ _ i
    have back := h r lo hi _ _ _ j
    unfold Port.Pays at go back
    have pay : flux P r a b + 2*↑(H*t) ≤ flux P r b c + 2*(b.1:ℝ) := by
      unfold flux
      linarith only [go,back]
    rw [fit r lo hi,fit r lo hi] at pay
    have key : Jump.Balance.bill (account g) (r,0) = g r := by
      simp [Jump.Balance.bill,account,show r ≠ 0 by omega]
    have tail := ih b c ok.2
    rw [tally,added,key,mass,List.length_cons,Nat.mul_succ]
    simp only [Int.cast_sub,Nat.cast_add]
    linarith only [pay,tail]

def merge (w : ℕ) : Ledger → Ledger → Ledger
  | [],v => v
  | (k,c)::l,v => add k (w*c) (merge w l v)

theorem merge_total (w : ℕ) (l v : Ledger) :
    total (account g) (merge w l v) =
      w*total (account g) l + total (account g) v := by
  induction l with
  | nil => simp [merge,total]
  | cons e l ih =>
    obtain ⟨k,c⟩ := e
    rw [merge,added,ih,total,Int.cast_mul,Int.cast_natCast]
    ring

structure Row where
  weight : ℕ
  first : Letter
  steps : List Port.Step

def accounts (H t : ℕ) : List Row → Ledger
  | [] => []
  | u::l => merge u.weight (tally H t u.first u.first u.steps) (accounts H t l)

def cost (H t : ℕ) : List Row → ℤ
  | [] => 0
  | u::l => (u.weight : ℤ)*((mass u.first u.steps:ℤ) - ↑(H*t*u.steps.length)) + cost H t l

def verified (L H t : ℕ) (rows : List Row) :=
  rows.all (fun u => walk L H t u.first u.first u.steps)

theorem combine (low : 2≤L) (h : ∀ r, L≤r → r≤H → Port.Good H r t (P r))
    (fit : Fits L H t P A g) (rows : List Row) (ok : verified L H t rows = true) :
    total (account g) (accounts H t rows) ≤ 2*(cost H t rows : ℝ) := by
  induction rows with
  | nil => simp [accounts,total,cost]
  | cons u l ih =>
    rw [verified,List.all_cons,Bool.and_eq_true] at ok
    have e := path low h fit u.first u.first u.steps ok.1
    rw [sub_self,zero_add] at e
    have z := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg u.weight)
    rw [accounts,merge_total,cost,Int.cast_add,Int.cast_mul,Int.cast_sub]
    simp only [Int.cast_natCast]
    linarith only [z,ih ok.2]

def witness (L H t : ℕ) (rows : List Row) :=
  verified L H t rows && decide (cost H t rows < 0) &&
  (accounts H t rows).all (fun e => decide (e.2=0))

theorem excludes (low : 2≤L) {rows : List Row} (ok : witness L H t rows=true)
    (h : ∀ r, L≤r → r≤H → Port.Good H r t (P r)) : ¬Fits L H t P A g := by
  intro fit
  simp only [witness,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have e := combine low h fit rows ok.1.1
  rw [zeroed (account g) ok.2] at e
  have neg : (cost H t rows:ℝ) < 0 := by exact_mod_cast ok.1.2
  linarith

/-- A small representation of a proposed path. No assumptions on the
encoder are needed. The kernel verifies the decoded rows themselves. -/
def unpack : ℕ → ℕ → List Port.Step
  | 0,_ => []
  | n+1,z => ((z/262144)%256,(z/32)%8192,z%32)::unpack n (z/67108864)

end E612.Odd.Radial
