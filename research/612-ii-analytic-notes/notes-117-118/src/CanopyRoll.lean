import CanopyClose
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

theorem flowBig (h : long w (r-6) n l) (i : Nat) (hi : n≤i) (p : i+5≤l) :
    bal r w lev i + weight r*((w (i+1)).u+51) - rate r = bal r w lev (i+1) := by
  have f (j : Nat) (a : n<j) (b : j<l) : (w j).a>r-6 :=
    Int.lt_of_not_ge (h.2.2.2 j a b)
  have ct : tick r w i=1 := by
    unfold tick
    split
    · rfl
    have :=f (i+1) (by omega) (by omega);have :=f (i+2) (by omega) (by omega)
    have :=f (i+3) (by omega) (by omega);have :=f (i+4) (by omega) (by omega)
    omega
  rw [flow g0,ct];grind

theorem progress (h : long w (r-6) n l) (hi : n≤k) (p : k+4≤l)
    (u : k≤m) (z : m+4≤l) : bal r w lev k≤bal r w lev m := by
  induction m with
  | zero =>
    rw [show k=0 by omega];omega
  | succ m ih =>
    by_cases y : k=m+1
    · rw [y];omega
    have :=ih (by omega) (by omega)
    have f:=flowBig g0 h m (by omega) (by omega)
    have x:=g0.hr
    have :=Int.mul_le_mul_of_nonneg_left (g0.good (m+1)).2.2.1
      (Int.le_of_lt (rates x).2.2.2.2)
    have : rate r≤weight r:=by unfold rate weight;omega
    have :=rates x;grind

theorem bulk (h : long w (r-6) n (m+3)) (l0 : n+2≤m) :
    bal r w lev n + weight r*((w (n+2)).u+(w (m+1)).u+(w (m+3)).u+16)
       ≤ bal r w lev (m+3) := by
  have b:=flowBig g0 h n (by omega) (by omega)
  have c:=flowMin g0 (m+1);have d:=flowMin g0 (m+2)
  have e:=flowMin g0 m
  have x:=g0.hr;have y:=rates x
  have :=Int.mul_le_mul_of_nonneg_left (g0.good (n+1)).2.2.1 (show 0≤weight r by omega)
  have :=Int.mul_le_mul_of_nonneg_left (g0.good (m+2)).2.2.1 (show 0≤weight r by omega)
  have w0 : 5*rate r≤weight r:=by unfold rate weight;omega
  by_cases t0 : n+2=m
  · have a:=flowMin g0 (n+1)
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    subst m
    simp only [Int.mul_add, Int.mul_sub] at *
    omega
  have a:=flowBig g0 h (n+1) (by omega) (by omega)
  have :=progress g0 h (k:=n+2) (m:=m-1) (by omega) (by omega) (by omega) (by omega)
  have f:=flowMin g0 (m-1)
  rw [show m-1+1=m by omega] at f
  have :=Int.mul_le_mul_of_nonneg_left (g0.good m).2.2.1 (show 0≤weight r by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  grind
end E612.Canopy
