import CanopyLine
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

theorem raised (kn : 1≤n) (v : hit r w n) (prev : ¬ hit r w (n-1))
    (le : b+weight r*((w n).u-1)≤lev n+value r (w n).a (w (n+1)).a) :
    ready r w lev b n := by
  have x:=g0.hr;have d0:=nineWide x
  constructor
  · have :=Int.mul_nonneg (Int.le_of_lt (rates x).2.2.2.2)
      (show 0≤(w n).u-1 by have :=(g0.good n).2.2.1;omega)
    unfold passes;omega
  intro j
  have p:=high d0 (g0.check n) v j
  have o:=(g0.check (n-1)).2.1
  rw [show n-1+1=n by omega,show n-1+2=n+1 by omega] at o
  have :=(g0.check n).2.1;have :=(g0.good n).1;have :=(g0.good (n+2)).1
  unfold hit mark at prev
  have :=double x (g0.good n).1 v p (g0.good (n+1)).1
    (by omega) (v:=(w n).u) (by omega)
  have :=pairSum g0 n;omega

theorem first (k : hit r w n) (e : hit r w (n+1)) (v : passes r w lev b n) :
    passes r w lev b (n+1) := by
  have :=(g0.check n).2.1;have :=(g0.good (n+1)).2.2.1
  have :=single g0.hr (g0.good n).1 (g0.good (n+1)).1 k e
    (z:=(w (n+2)).a) (by omega)
  have :=add g0 n
  unfold passes at *
  simp only [Nat.add_assoc,Nat.reduceAdd] at *; omega

theorem triple (k : hit r w n) (e : hit r w (n+3)) (v : passes r w lev b n) :
    b+weight r*((w (n+3)).u-1)≤lev (n+3)+value r (w (n+3)).a (w (n+4)).a := by
  have d:=nineWide g0.hr
  have j:=bandPair d.toBand (g0.check n) (g0.check (n+1)) (g0.good n).1
    (g0.good (n+3)).1 (Int.le_trans k d.limit) (Int.le_trans e d.limit)
  have :=(g0.check (n+1)).2.1;have :=(g0.check (n+2)).2.1
  have :=(g0.good n).1
  unfold hit mark at k e
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  have x:=tilt g0.hr (by omega) (by omega) j (g0.good (n+3)).2.2.1
    (z:=(w (n+4)).a) (by have :=(g0.good (n+4)).1;omega) (by omega)
  have :=third g0 n;have :=rates g0.hr
  have :=congrArg (fun h=>weight r*h)
    (show (w (n+4)).a=(w (n+1)).a+(w (n+3)).u-(w (n+2)).u by omega)
  unfold passes value at *
  unfold amount at *
  grind
end E612.Canopy
