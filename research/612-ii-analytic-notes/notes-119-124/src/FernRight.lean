import FernLength
namespace E612.Fern
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f j' l' D C : Int}
variable {M0 r0 v0 z0 b1 b2 h0 h1 Y0 : Int}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def sideSum (uu : HalfCore.Seq) (i : Nat) : Nat → Int
  | 0 => uu (i+1)
  | k+1 => uu (i+1)+sideSum uu (i+3) k

variable {aa uu : HalfCore.Seq} {ii jj : Nat}
variable (e : Field r aa uu lev)
include e

theorem stripe (i : Nat) (j : uu (i+1)≤8) : aa (i+1)≤16*r := by
  have v:=e.cap (i+1)
  have w:=Int.mul_le_mul_of_nonneg_left j (show 0≤2*r by have :=e.hr;omega)
  grind

theorem acrossTwo (i k : Nat) :
    (k:Int)+1≤sideSum uu i k ∧ aa i≤aa (i+3*k+2+1)+sideSum uu i k ∧
    lev (i+3*k+2)=lev i+(2*r-1)*(360*(9*r-aa i+sideSum uu i k-9*(k+1:Nat))) ∧
    (9*(k+1:Nat)≤sideSum uu i k ∨ aa i+aa (i+1)≤16*r+aa (i+3*k+2+1)+sideSum uu i k) := by
  induction k generalizing i with
  | zero =>
    have u:=e.up (i+1);have v:=e.up (i+2);have x:=turn e i
    simp only [sideSum,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.natCast_one,Nat.zero_add,
      Int.mul_one,Nat.reduceAdd,Nat.add_assoc]
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [next2 e]
    by_cases h : uu (i+1)≤8
    · have :=stripe e i h;omega
    omega
  | succ k ih =>
    rw [show i+3*(k+1)=i+3+3*k by omega, sideSum]
    obtain ⟨h,f,g,b⟩:=ih (i+3)
    have u:=e.up (i+1);have v:=e.up (i+2);have v1:=e.up (i+3)
    have x:=turn e i;have y:=turn e (i+1)
    rw [show i+1+3=i+3+1 by omega,show i+1+2=i+3 by omega,
        show i+1+1=i+2 by omega] at y
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [g,next3 e,x];simp only [Int.natCast_succ];grind
    by_cases l : uu (i+1)≤8
    · have :=stripe e i l;omega
    omega
end E612.Fern
