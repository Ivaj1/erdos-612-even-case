import CanopyPeriod
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q v h H M g s f e j' l' D C : Int}
variable {a u : HalfCore.Seq}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem gain (hr : 16≤r) (g : Input r 9 n a u) :
    rate r*(n:Int)≤3*weight r*(total a 0 n-9*r*(n:Int))+60*weight r*total (blank r a) 0 n := by
  obtain ⟨w,h,p⟩:=existTrack hr g
  have :=sumValue p g.width h
  unfold income at this;omega

theorem density (hr : 16≤r) (g : Input r 9 n a u) :
    (n:Int)≤360*(total a 0 n-9*r*(n:Int))+7200*total (blank r a) 0 n := by
  have q:=gain hr g;have z:=rates hr
  have :=Int.mul_le_mul_of_nonneg_right z.2.2.1 (show 0≤(n:Int) by omega)
  by_cases neg : 360*(total a 0 n-9*r*(n:Int))+7200*total (blank r a) 0 n < (n:Int)
  · have :=Int.mul_lt_mul_of_pos_left neg z.2.2.2.2
    grind
  omega

theorem positive (hr : 16≤r) (g : Input r 9 n a u)
    (f : 7200*total (blank r a) 0 n ≤ (n:Int)) :
    9*r*(n:Int)≤total a 0 n := by have :=density hr g;omega

theorem required (hr : 16≤r) (c : Counter r 9) :
    ∃ (n : Nat) (a u : HalfCore.Seq), Input r 9 n a u ∧ total a 0 n<9*r*(n:Int) ∧
      (n:Int)+360*(9*r*(n:Int)-total a 0 n)≤7200*total (blank r a) 0 n := by
  obtain ⟨n,a,u,k,ha,hu,size,pos,g,ct,l⟩:=c
  have v : Input r 9 n a u :=⟨k,ha,hu,size,pos,g,ct⟩
  exact ⟨n,a,u,v,l,by have :=density hr v;omega⟩
end E612.Canopy
