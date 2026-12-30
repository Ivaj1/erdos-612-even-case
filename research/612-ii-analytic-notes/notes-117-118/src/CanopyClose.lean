import CanopyMove
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem route (g0 : Track r w lev)
    {n l : Nat} (cov : Covered w (r-6) n l) (order : n≤l) (k0 : hit r w n)
    (end0 : hit r w l) (end1 : ¬hit r w (l+1)) (v : ready r w lev b n) :
    passes r w lev b l := by
  by_cases e : l=n
  · rw [e];exact v.1
  by_cases e1 : hit r w (n+1)
  · have ne := markApart g0 k0 e1
    have v1:=first g0 k0 e1 v.1
    by_cases i : l=n+1
    · rw [i];exact v1
    have le : n+3≤l := by
      by_cases u : l=n+2
      · rw [u] at end0;contradiction
      omega
    by_cases x : hit r w (n+3)
    · exact route g0 (n:=n+3) (cov.mono (by omega)) le x end0 end1 (clear g0 k0 x ne v.1)
    have j : n+4≤l := by
      by_cases u : l=n+3
      · rw [u] at end0;contradiction
      omega
    have x4 : hit r w (n+4):=by
      rcases cov (n+1) (by omega) j with a|a|a
      · exact False.elim (ne a)
      · exact False.elim (x a)
      exact a
    exact route g0 (n:=n+4) (cov.mono (by omega)) j x4 end0 end1 (clear g0 e1 x4 x v1)
  have le2 : n+2≤l := by
    by_cases u : l=n+1
    · rw [u] at end0;contradiction
    omega
  by_cases e2 : hit r w (n+2)
  · by_cases e3 : hit r w (n+3)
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
  have e3 : hit r w (n+3) := by
    rcases cov n (by omega) le3 with a|a|a
    · contradiction
    · contradiction
    exact a
  exact route g0 (n:=n+3) (cov.mono (by omega)) le3 e3 end0 end1 (clear g0 k0 e3 e2 v.1)
termination_by l-n
decreasing_by all_goals omega

theorem jumpFour (g0 : Track r w lev) (h0 : long w (r-6) n (n+4))
    (v : passes r w lev b n) : ready r w lev b (n+4) := by
  have f0 : Walk r 9 13 (r+4) (r-6) (28*(2*r-1)) (28*(2*r-1)) 2 w
      (Height (fun i=>(w i).a) r 9 (28*(2*r-1))) :=
    ⟨nineWide g0.hr,g0.good,g0.check,fun i=>difference _ _ _ _ _⟩
  have s:=jump g0.hr (jumpIn f0 h0)
  have y:=h0.2.2.2 (n+3) (by omega) (by omega)
  refine raised g0 (by omega) h0.2.1 y ?_
  have :=third g0 n;have :=add g0 (n+3)
  unfold passes at v
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  unfold weight at *
  grind

def bal (r : Int) (w : Nat → Pt) (lev : Nat → Int) (i : Nat) :=
  lev i + weight r*((w (i+1)).a-(w i).a)

variable (g0 : Track r w lev)
include g0

theorem flow (n : Nat) :
    bal r w lev (n+1) = bal r w lev n + weight r*((w (n+1)).u-9)
      - rate r + 60*weight r*tick r w n := by
  have :=congrArg (fun x=>weight r*x) (g0.check n).2.1
  unfold bal;rw [g0.due];unfold net
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  grind

theorem flowMin (n : Nat) :
    bal r w lev n + weight r*((w (n+1)).u-9) - rate r≤bal r w lev (n+1) := by
  rw [flow g0]
  have :=rates g0.hr; unfold tick
  split <;> grind
end E612.Canopy
