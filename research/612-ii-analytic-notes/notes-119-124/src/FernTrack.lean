import FernField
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

def fuel (uu : HalfCore.Seq) (i : Nat) : Nat → Int
  | 0 => 0
  | k+1 => uu (i+2)-1 + fuel uu (i+3) k

def clearLane (r : Int) (aa : HalfCore.Seq) (i k : Nat) :=
  ∀ j, j≤k → broad r (aa (i+3*j))

variable {aa uu : HalfCore.Seq} {ii jj : Nat}
variable (e : Field r aa uu lev)
include e

theorem track (i k : Nat) :
    0≤fuel uu i k ∧ aa (i+3*k)≤aa i+fuel uu i k ∧
    aa (i+1)≤aa (i+3*k+1)+fuel uu i k ∧
    lev (i+3*k)=lev i+(2*r-1)*(360*(fuel uu i k-8*k)) := by
  induction k generalizing i with
  | zero => simp [fuel]
  | succ k ih =>
    rw [show i+3*(k+1)=i+3+3*k by omega, fuel]
    obtain ⟨s,x,y,z⟩:=ih (i+3)
    have a1:=e.up (i+1);have a2:=e.up (i+2);have a3:=e.up (i+3)
    have j:=turn e i;have l:=turn e (i+1)
    rw [show i+3+1=i+4 by omega] at y
    simp only [Nat.add_assoc,Nat.reduceAdd] at l
    refine ⟨by omega,by omega,by omega,?_⟩
    rw [z,next3 e i];simp only [Int.natCast_succ];grind

theorem rangeTop (i k : Nat) (p : broad r (aa i+fuel uu i k)) : clearLane r aa i k := by
  induction k generalizing i with
  | zero =>
    intro j hj
    rw [show j=0 by omega];simpa [fuel] using p
  | succ k ih =>
    intro j hj
    have :=e.up (i+2);have :=e.up (i+1);have :=turn e i
    have :=(track e (i+3) k).1
    rw [fuel] at p;unfold broad at p
    cases j with
    | zero => simp only [Nat.mul_zero,Nat.add_zero];unfold broad;omega
    | succ j =>
      rw [show i+3*(j+1)=i+3+3*j by omega]
      exact ih (i+3) (by unfold broad;omega) j (by omega)

theorem straight (i k : Nat) (start : 1≤i) (c : clearLane r aa i k) :
    book r aa uu lev i≤book r aa uu lev (i+3*k) := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have a:=c 0 (by omega);have b:=c 1 (by omega)
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_one] at a b
    rw [show i+3*(k+1)=i+3+3*k by omega]
    refine Int.le_trans (bridge e i start a b) (ih (i+3) (by omega) ?_)
    intro j z
    rw [show i+3+3*j=i+3*(j+1) by omega]
    exact c _ (by omega)

theorem lowFuel (i k : Nat)
    (bd : aa i+aa (i+3*k+1)+2*fuel uu i k ≤ 3*r) :
    12*(k:Int)≤fuel uu i k := by
  induction k generalizing i with
  | zero => simp [fuel]
  | succ k ih =>
    rw [show i+3*(k+1)=i+3+3*k by omega,fuel] at bd
    have :=e.up (i+1);have :=e.up (i+2);have :=turn e i
    obtain ⟨s,x,y,z⟩:=track e (i+3) k
    rw [show i+3+1=i+4 by omega] at y
    have :=ih (i+3) (by omega)
    have b0:=e.tri (i+1);have t1:=turn e (i+1);have t2:=e.up (i+3)
    simp only [Nat.add_assoc,Nat.reduceAdd] at t1 b0
    have t3:=e.cap (i+2);have :=e.hr
    have q1 : 13≤uu (i+2) := by
      by_cases d : uu (i+2)≤12
      · have w:=Int.mul_le_mul_of_nonneg_left d (show 0≤2*r by omega)
        rw [show 2*r*12=24*r by grind] at w
        have cw:=Int.mul_le_mul_of_nonneg_left d (show 0≤2*r-1 by omega)
        rw [Int.sub_mul,Int.one_mul,show (2*r-1)*12=24*r-12 by grind] at cw
        omega
      omega
    rw [fuel];omega
end E612.Fern
