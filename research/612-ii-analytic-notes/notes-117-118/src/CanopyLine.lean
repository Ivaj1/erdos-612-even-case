import CanopyFour
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def tick (r : Int) (w : Nat → Pt) (n : Nat) : Int :=
  if (w (n+1)).a>r-6 ∧ (w (n+2)).a>r-6 ∧ (w (n+3)).a>r-6 ∧ (w (n+4)).a>r-6 then 1 else 0

def net (r : Int) (w : Nat → Pt) (i : Nat) :=
  3*weight r*((w (i+1)).a-9*r) - rate r + 60*weight r*tick r w i

structure Track (r : Int) (w : Nat → Pt) (lev : Nat → Int) : Prop where
  hr : 16≤r
  good : ∀ i, Good r 9 (w i)
  check : Quoin.line r 9 w
  due : ∀ i, lev (i+1)=lev i + net r w i

abbrev hit (r : Int) (w : Nat → Pt) := mark w (r-6)
def passes (r : Int) (w : Nat → Pt) (lev : Nat → Int) (b : Int) (i : Nat) :=
  b≤lev i + value r (w i).a (w (i+1)).a
def ready (r : Int) (w : Nat → Pt) (lev : Nat → Int) (b : Int) (i : Nat) :=
  passes r w lev b i ∧
  (hit r w (i+2) → b≤lev (i+2)+weight r*(r-6+1))

variable (g0 : Track r w lev)
include g0

theorem add (n : Nat) :
    lev n+3*weight r*((w (n+1)).a-9*r)-rate r≤lev (n+1) := by
  rw [g0.due];unfold net tick
  have :=(rates g0.hr).2.2.2.2
  split <;> grind

theorem third (n : Nat) :
    lev n+3*weight r*((w (n+2)).u-9)-3*rate r≤lev (n+3) := by
  have :=add g0 n;have :=add g0 (n+1);have :=add g0 (n+2)
  have :=(g0.check (n+1)).2.1
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  have :=congrArg (fun z=>weight r*z)
    (show (w (n+1)).a+(w (n+2)).a+(w (n+3)).a=9*(3*r-1)+(w (n+2)).u by omega)
  grind

theorem pairSum (n : Nat) :
    lev n+3*weight r*(9*r-(w n).a+(w (n+1)).u-9)-2*rate r≤lev (n+2) := by
  have :=add g0 n;have :=add g0 (n+1)
  have :=congrArg (fun z=>weight r*z) (g0.check n).2.1
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  grind
end E612.Canopy
