import CanopyPrepare
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

variable (g0 : Track r w lev)
include g0

theorem markApart (k : hit r w n) (e : hit r w (n+1)) :
    ¬ hit r w (n+2) := by
  have :=g0.hr;have :=(g0.check n).2.1;have :=(g0.good (n+1)).2.2.1
  unfold hit mark at *;omega

theorem clear (k : hit r w n) (e : hit r w (n+3))
    (l : ¬hit r w (n+2)) (v : passes r w lev b n) : ready r w lev b (n+3) :=
  raised g0 (by omega) e l (triple g0 k e v)

theorem byTwo (k : hit r w n) (e : hit r w (n+2))
    (l : ¬hit r w (n+3)) (v : ready r w lev b n) :
    ready r w lev b (n+2) := by
  have z:=v.2 e;have hr:=g0.hr;have u:=rates hr
  constructor
  · have a:=valLow hr (g0.good (n+3)).1 e
    have :=Int.mul_le_mul_of_nonneg_left
      (show r-6+1≤(w (n+3)).a by unfold hit mark at l;omega) (show 0≤weight r by omega)
    unfold passes;simp only [Nat.add_assoc,Nat.reduceAdd] at *;omega
  intro j
  have x:=high (nineWide hr) (g0.check (n+2)) e j
  have h : (w (n+2)).a≤r-6:=e
  have m:=pairSum g0 (n+2)
  have :=Int.mul_le_mul_of_nonneg_left (show 1≤9*r-(w (n+2)).a+(w (n+2+1)).u-9 by omega)
    (show 0≤3*weight r by omega)
  have s : rate r≤weight r:=by unfold rate weight;omega
  grind

theorem byBoth (k : hit r w n) (e : hit r w (n+2))
    (l : hit r w (n+3)) (v : ready r w lev b n) :
    ready r w lev b (n+3) := by
  have z:=v.2 e;have hr:=g0.hr;have u:=rates hr
  constructor
  · have :=triple g0 k l v.1
    have :=Int.mul_nonneg (show 0≤weight r by omega)
      (show 0≤(w (n+3)).u-1 by have :=(g0.good (n+3)).2.2.1;omega)
    unfold passes;simp only [Nat.add_assoc,Nat.reduceAdd] at *;omega
  intro j
  have x:=high (nineWide hr) (g0.check (n+3)) l j
  have m:=third g0 (n+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  have :=Int.mul_le_mul_of_nonneg_left (show 1≤(w (n+4)).u-9 by omega)
    (show 0≤3*weight r by omega)
  have s : rate r≤weight r:=by unfold rate weight;omega
  grind
end E612.Canopy
