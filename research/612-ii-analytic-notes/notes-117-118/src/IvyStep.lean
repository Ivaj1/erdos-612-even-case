import IvyWalk
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable (g0 : Walk r t Q M D0 U0 V0 W0 w lev)
include g0

theorem sum2 :
    lev (n+2) = lev n + 3*U0*(t*r-(w n).a+(w (n+1)).u-t) := by
  rw [g0.add (n+1),g0.add n]
  have :=(g0.check n).2.1
  rw [show (w (n+1)).u=(w n).a+(w (n+1)).a+(w (n+2)).a-t*(3*r-1) by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega)]
  grind

theorem clear (k : mark w D0 n) (e : mark w D0 (n+3))
    (l : ¬mark w D0 (n+2)) (v : atLeast w lev M V0 W0 b n) :
    ready w lev M D0 V0 W0 b (n+3) := by
  refine ⟨forward3 g0 k e v,?_⟩
  intro j
  have s:=amtThree g0 k e v
  have :=(g0.check (n+2)).2.1;have :=(g0.check (n+3)).2.1
  have :=(g0.good (n+3)).1;have :=(g0.good (n+5)).1
  have m:=high g0.form (g0.check (n+3)) e j
  unfold mark at l
  have z:=startTwo g0.form (g0.good (n+3)).1 e m (g0.good (n+4)).1
     (by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega)) (v:=(w (n+3)).u) (by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega))
  unfold worth at s
  rw [sum2 g0 (n:=n+3)];(first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega)

theorem byTwo (k : mark w D0 n) (e : mark w D0 (n+2))
    (l : ¬mark w D0 (n+3)) (v : ready w lev M D0 V0 W0 b n) :
    ready w lev M D0 V0 W0 b (n+2) := by
  have z:=v.2 e
  have u:=g0.form.u;have v0:=g0.form.v
  constructor
  · have a:=amountLow g0.form (Int.le_trans (show (0:Int)≤1 by decide) (g0.good (n+3)).1) e
    have :=Int.mul_le_mul_of_nonneg_left
      (show D0+1≤(w (n+3)).a by unfold mark at l;(first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega)) (show 0≤V0 by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega))
    unfold atLeast worth;(first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega)
  intro j
  have x:=high g0.form (g0.check (n+2)) e j
  have :=g0.form.hq;have :=g0.form.thick
  have r0:=g0.form.cut
  have i : D0≤t*r := by have :=g0.form.ht;grind
  have h : (w (n+2)).a≤D0:=e
  have :=Int.mul_nonneg (show 0≤3*U0 by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega))
    (show 0≤t*r-(w (n+2)).a+(w (n+3)).u-t by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega))
  rw [sum2 g0 (n:=n+2)];(first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega)

theorem byBoth (k : mark w D0 n) (e : mark w D0 (n+2))
    (l : mark w D0 (n+3)) (v : ready w lev M D0 V0 W0 b n) :
    ready w lev M D0 V0 W0 b (n+3) := by
  refine ⟨forward3 g0 k l v.1,?_⟩
  intro j
  have z:=v.2 e
  have u:=g0.form.u;have :=g0.form.hq
  have x:=high g0.form (g0.check (n+3)) l j
  have :=Int.mul_nonneg (show 0≤3*U0 by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega))
    (show 0≤(w (n+4)).u-t by (first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega))
  rw [sum3 g0 (n:=n+2)];(first | omega | simp only [Nat.add_assoc, Nat.reduceAdd] at * <;> omega)
end E612.Ivy
