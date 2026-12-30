import HazelField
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

variable {aa uu : HalfCore.Seq} {ii jj : Nat}
variable (e : Field aa uu lev)
include e

theorem gap1 (i : Nat) (a0 : aa i≤5) (b0 : aa (i+1)≤5) :
    book aa uu lev i≤book aa uu lev (i+1) := by
  have :=e.tri i;have :=e.up (i+1)
  have t:=one ⟨e.pos i,a0⟩ ⟨e.pos (i+1),b0⟩ (e.pos (i+2)) (e.up i) (e.up (i+1)) (by omega)
  unfold book;rw [e.adv];simp only [Nat.add_assoc,Nat.reduceAdd];omega

theorem gap4 (i : Nat) (a0 : aa i≤5) (b0 : aa (i+4)≤5) :
    book aa uu lev i≤book aa uu lev (i+4) := by
  have s:=turn e i;have t:=turn e (i+1);have j:=e.tri (i+3);have v:=e.up (i+4)
  simp only [Nat.add_assoc,Nat.reduceAdd] at t j
  have b:=four ⟨e.pos i,a0⟩ ⟨e.pos (i+4),b0⟩ (peak e i) (by omega) (by omega)
    (e.pos (i+5)) (e.up i) (e.up (i+4)) (by omega)
  unfold book;rw [e.adv (i+3),next3 e i]
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem gap6 (i : Nat) (vi : 1≤i) (a0 : aa i≤5) (b0 : aa (i+6)≤5) :
    book aa uu lev i≤book aa uu lev (i+6) := by
  by_cases c : aa (i+3)≤20
  · exact Int.le_trans (bridge e i vi (by omega) c)
      (bridge e (i+3) (by omega) c (by simp only [Nat.add_assoc,Nat.reduceAdd];omega))
  have s:=turn e i;have t:=turn e (i+1);have h:=turn e (i+3);have g:=turn e (i+4)
  have l:=(peak e (i+3)).c1
  simp only [Nat.add_assoc,Nat.reduceAdd] at t h g l
  have b:=outer ⟨e.pos i,a0⟩ ⟨e.pos (i+6),b0⟩ (e.pos (i+1)) (e.pos (i+7)) (e.up i)
    (e.up (i+6)) (z:=aa (i+3)) (by omega) (e.up (i+1)) (e.up (i+2)) (e.up (i+5))
    (e.up (i+3)) (by omega) (c:=aa (i+4)) (by omega) (s:=uu (i+4))
    (by omega) (by omega) (e.cap _) (e.pos _) (by rw [Int.mul_comm];exact l)
  unfold book;rw [next3 e (i+3),next3 e i]
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega

theorem gap7 (i : Nat) (a0 : aa i≤5) (b0 : aa (i+7)≤5) :
    book aa uu lev i≤book aa uu lev (i+7) := by
  have s:=turn e i;have t:=turn e (i+1);have h:=turn e (i+3);have g:=turn e (i+4)
  have l:=peak e (i+3);have j:=e.tri (i+6);have v:=e.up (i+7)
  simp only [Nat.add_assoc,Nat.reduceAdd] at t h g l j
  have b:=seven ⟨e.pos i,a0⟩ ⟨e.pos (i+7),b0⟩ (peak e i) l (by omega)
     (by omega) (by omega) (by omega) (e.pos (i+8)) (e.up i) (e.up (i+7)) (by omega)
  unfold book;rw [e.adv (i+6),next3 e (i+3),next3 e i]
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  omega
end E612.Hazel
