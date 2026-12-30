import IvyStep
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def Covered (w : Nat → Pt) (D0 : Int) (n l : Nat) :=
  ∀ i, n≤i → i+3≤l → mark w D0 (i+1) ∨ mark w D0 (i+2) ∨ mark w D0 (i+3)

theorem Covered.mono (h : Covered w D0 n l) (a : n≤m) : Covered w D0 m l :=
  fun i j k=>h i (Nat.le_trans a j) k

theorem route (g0 : Walk r t Q M D0 U0 V0 W0 w lev)
    {n l : Nat} (cov : Covered w D0 n l) (order : n≤l) (k0 : mark w D0 n)
    (end0 : mark w D0 l) (end1 : ¬mark w D0 (l+1)) (v : ready w lev M D0 V0 W0 b n) :
    atLeast w lev M V0 W0 b l := by
  by_cases e : l=n
  · rw [e];exact v.1
  by_cases e1 : mark w D0 (n+1)
  · have ne := markApart g0 k0 e1
    have v1:=amtOne g0 k0 e1 v.1
    by_cases i : l=n+1
    · rw [i];exact v1
    have le : n+3≤l := by
      by_cases u : l=n+2
      · rw [u] at end0;contradiction
      omega
    by_cases x : mark w D0 (n+3)
    · exact route g0 (n:=n+3) (cov.mono (by omega)) le x end0 end1 (clear g0 k0 x ne v.1)
    have j : n+4≤l := by
      by_cases u : l=n+3
      · rw [u] at end0;contradiction
      omega
    have x4 : mark w D0 (n+4):=by
      rcases cov (n+1) (by omega) j with a|a|a
      · exact False.elim (ne a)
      · exact False.elim (x a)
      exact a
    exact route g0 (n:=n+4) (cov.mono (by omega)) j x4 end0 end1 (clear g0 e1 x4 x v1)
  have le2 : n+2≤l := by
    by_cases u : l=n+1
    · rw [u] at end0;contradiction
    omega
  by_cases e2 : mark w D0 (n+2)
  · by_cases e3 : mark w D0 (n+3)
    · have i : n+3≤l := by
        by_cases u : l=n+2
        · rw [u] at end1;exact False.elim (end1 e3)
        omega
      exact route g0 (n:=n+3) (cov.mono (by omega)) i e3 end0 end1 (byBoth g0 k0 e2 e3 v)
    exact route g0 (n:=n+2) (cov.mono (by omega)) le2 e2 end0 end1 (byTwo g0 k0 e2 e3 v)
  have le3 : n+3≤l := by
    by_cases u : l=n+2
    · rw [u] at end0;contradiction
    omega
  have e3 : mark w D0 (n+3) := by
    rcases cov n (by omega) le3 with a|a|a
    · contradiction
    · contradiction
    exact a
  exact route g0 (n:=n+3) (cov.mono (by omega)) le3 e3 end0 end1 (clear g0 k0 e3 e2 v.1)
termination_by l-n
decreasing_by all_goals omega
end E612.Ivy
