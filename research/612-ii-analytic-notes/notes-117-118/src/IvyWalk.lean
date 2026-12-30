import IvyReady
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def mark (w : Nat → Pt) (D0 : Int) (i : Nat) := (w i).a≤D0
def worth (w : Nat → Pt) (M V0 W0 : Int) (i : Nat) :=
  amount M V0 W0 (w i).a (w (i+1)).a
def atLeast (w : Nat → Pt) (lev : Nat → Int) (M V0 W0 b : Int) (i : Nat) :=
  b≤lev i + worth w M V0 W0 i
def ready (w : Nat → Pt) (lev : Nat → Int) (M D0 V0 W0 b : Int) (i : Nat) :=
  atLeast w lev M V0 W0 b i ∧
  (mark w D0 (i+2) → b≤lev (i+2)+V0*(D0+1))

structure Walk (r t Q M D0 U0 V0 W0 : Int) (w : Nat → Pt) (lev : Nat → Int) : Prop where
  form : Design r t Q M D0 U0 V0 W0
  good : ∀ i, Good r t (w i)
  check : Quoin.line r t w
  add : ∀ i, lev (i+1)=lev i+3*U0*((w (i+1)).a-t*r)

variable (g0 : Walk r t Q M D0 U0 V0 W0 w lev)
include g0

theorem markApart (k : mark w D0 n) (e : mark w D0 (n+1)) :
    ¬mark w D0 (n+2) := by
  have :=g0.form.thick
  have :=(g0.check n).2.1;have :=(g0.good (n+1)).2.2.1
  unfold mark at *;(first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega)

theorem amtOne (k : mark w D0 n) (e : mark w D0 (n+1))
    (v : atLeast w lev M V0 W0 b n) : atLeast w lev M V0 W0 b (n+1) := by
  have i:=(g0.check n).2.1;have :=(g0.good (n+1)).2.2.1
  have a:=payOne g0.form (g0.good n).1 (g0.good (n+1)).1 k e
    (z:=(w (n+2)).a) (by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega))
  unfold atLeast worth at *
  rw [g0.add n]
  exact Int.le_trans v (by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega))

theorem sum3 :
    lev (n+3) = lev n + 3*U0*((w (n+2)).u-t) := by
  rw [g0.add (n+2),g0.add (n+1),g0.add n]
  have :=(g0.check (n+1)).2.1
  rw [show (w (n+2)).u=(w (n+1)).a+(w (n+2)).a+(w (n+3)).a-t*(3*r-1) by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega)]
  grind

theorem amtThree (k : mark w D0 n) (e : mark w D0 (n+3))
    (v : atLeast w lev M V0 W0 b n) :
    b+V0*((w (n+3)).u-1) ≤ lev (n+3) + worth w M V0 W0 (n+3) := by
  have s:=g0.form.limit
  have a:=bandPair g0.form.toBand (g0.check n) (g0.check (n+1)) (g0.good n).1
    (g0.good (n+3)).1 (Int.le_trans k s) (Int.le_trans e s)
  have :=(g0.check (n+1)).2.1;have :=(g0.check (n+2)).2.1
  have l:=payThree g0.form a (g0.good (n+3)).2.2.1
    (Int.le_trans (show (0:Int)≤1 by decide) (g0.good (n+4)).1) (by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega))
  unfold atLeast worth at *
  rw [sum3 g0]; (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega)

theorem forward3 (k : mark w D0 n) (e : mark w D0 (n+3))
    (v : atLeast w lev M V0 W0 b n) : atLeast w lev M V0 W0 b (n+3) := by
  have q:=amtThree g0 k e v
  have :=Int.mul_nonneg (show 0≤V0 by have :=g0.form.u;have :=g0.form.v;(first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega))
    (show 0≤(w (n+3)).u-1 by have :=(g0.good (n+3)).2.2.1;(first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega))
  unfold atLeast;(first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega)
end E612.Ivy
