import HazelLayers
namespace E612.Hazel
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
variable (e : Field aa uu lev)
include e

theorem slide (i k : Nat) :
    aa i≤aa (i+3*k+2+1)+sideSum uu i k-(k+1:Nat) ∧
    lev (i+3*k+2)=lev i+30912*(120-aa i+sideSum uu i k-10*(k+1:Nat)) ∧
    ∃ b : Int, 1≤b ∧ (k+1:Nat)*b≤sideSum uu i k ∧
       aa i+aa (i+1)≤aa (i+3*k+2+1)+sideSum uu i k-(k+1:Nat)+24*b := by
  induction k generalizing i with
  | zero =>
    have u:=e.up (i+1);have v:=e.up (i+2);have x:=turn e i;have c:=e.cap (i+1)
    simp only [sideSum,Nat.mul_zero,Nat.add_zero,Int.natCast_one,Nat.zero_add,
      Int.mul_one,Nat.reduceAdd,Nat.add_assoc,Int.one_mul]
    exact ⟨by omega,by rw [next2 e],uu (i+1),u,by omega,by omega⟩
  | succ k ih =>
    rw [show i+3*(k+1)=i+3+3*k by omega, sideSum]
    obtain ⟨h,f,b,j,y,z⟩:=ih (i+3)
    have u:=e.up (i+1);have v:=e.up (i+2);have v1:=e.up (i+3)
    have x:=turn e i;have l:=turn e (i+1);have c:=e.cap (i+1)
    rw [show i+1+3=i+3+1 by omega,show i+1+2=i+3 by omega,
        show i+1+1=i+2 by omega] at l
    refine ⟨by omega,?_,?_⟩
    · rw [f,next3 e,x];omega
    rcases Int.le_total b (uu (i+1)) with p|p
    · exact ⟨b,j,by simp only [Int.natCast_succ] at *;grind,by omega⟩
    have :=Int.mul_le_mul_of_nonneg_left p (show 0≤(k:Int)+1 by omega)
    exact ⟨uu (i+1),u,by simp only [Int.natCast_succ] at *;grind,by omega⟩

theorem skip (i k : Nat) (a0 : aa i≤5) (b0 : aa (i+3*k+2)≤5)
    (s : k≤7 ∨ 10*(k+1:Nat)≤sideSum uu i k) :
    book aa uu lev i≤book aa uu lev (i+3*k+2) := by
  obtain ⟨h,f,b,j,y,z⟩:=slide e i k
  have w : 10*(k+1:Nat)≤sideSum uu i k ∨ ((k+1:Nat):Int)≤(8:Int) ∧ 1≤b ∧ b≤9 ∧
    (k+1:Nat)*b≤sideSum uu i k ∧
    aa i+aa (i+1)≤aa (i+3*k+2+1)+sideSum uu i k-(k+1:Nat)+24*b := by
    by_cases g : 10≤b
    · have :=Int.mul_le_mul_of_nonneg_left g (show 0≤((k+1:Nat):Int) by omega)
      left;grind
    omega
  have v:=taxEnd ⟨e.pos i,a0⟩ ⟨e.pos (i+3*k+2),b0⟩ (e.pos (i+1))
    ⟨e.pos (i+3*k+2+1),e.size _⟩ (e.up i) (e.up (i+3*k+2)) (by omega) w
  unfold book;rw [f];omega
end E612.Hazel
