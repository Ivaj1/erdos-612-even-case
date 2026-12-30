import IvyLap
namespace E612.Ivy
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q v h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {a u : HalfCore.Seq}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def phase (c x : Int) := (5*(x-173)+c)/14
def offset (c : Int) := 2208*(c-5*173)

theorem markPhase (s : (w m).a=5) (x : 1≤(w (m+1)).a) :
    integral (3*10304) (offset c) (realAt w (Height a 12 10 10304) 5 11040 27 m) =
      total a 1 m-120*(m:Int)+phase c (w (m+1)).a := by
  unfold realAt Height worth amount phi
  rw [s]

  simp only [Int.sub_self,Int.sub_zero,Int.max_eq_left (show 0≤(w (m+1)).a by omega)]
  unfold integral offset phase
  omega

theorem cleanCharge (g0 : Walk 12 10 15 5 5 10304 11040 27 w (Height a 12 10 10304))
    (p : (w m).a=5) (q : (w l).a=5) (h : 5<(w (l+2)).a) :
    charge w (Height a 12 10 10304) 5 5 11040 27 (3*10304) (offset c) m l =
    total a 1 l-total a 1 m-120*((l:Int)-m)
      +phase c (w (l+1)).a-phase c (w (m+1)).a := by
  unfold charge useAt
  rw [ite_eq_right (by omega : ¬(w (l+2)).a≤5),markPhase q (g0.good (l+1)).1,
      markPhase p (g0.good (m+1)).1]
  omega

theorem equalityPair :
    (∀ c : Int, c=3 ∨ c=10 →
      -79+phase c 284-phase c 62=0 ∧ -51+phase c 244-phase c 102=0) := by
  intro c h
  unfold phase;omega
end E612.Ivy
