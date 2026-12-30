import FernDouble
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

def tiny (r x : Int) := 10*x≤7*r-60
def spot (r : Int) (aa : HalfCore.Seq) (i : Nat) :=
  1≤i ∧ aa i≤r-6 ∧ (tiny r (aa i) ∨
                     (¬tiny r (aa (i-1)) ∧ ¬tiny r (aa (i+1))))
def consecutive (r : Int) (aa : HalfCore.Seq) (i j : Nat) :=
  spot r aa i ∧ spot r aa j ∧ i<j ∧ ∀ l, i<l → l<j → ¬spot r aa l

theorem tinySpot {aa : HalfCore.Seq} (hr : 16≤r) (i : Nat) (a : 1≤i)
    (t : tiny r (aa i)) : spot r aa i := by
  refine ⟨a,?_,.inl t⟩
  unfold tiny at t;omega

theorem nearby {aa : HalfCore.Seq} (hr : 16≤r) (i : Nat) (a : 2≤i)
    (x : aa i≤r-6) : ∃ j, j+1≥i ∧ j≤i+1 ∧ spot r aa j := by
  by_cases c : tiny r (aa (i-1))
  · exact ⟨i-1,by omega,by omega,tinySpot hr _ (by omega) c⟩
  by_cases b : tiny r (aa (i+1))
  · exact ⟨i+1,by omega,by omega,tinySpot hr _ (by omega) b⟩
  exact ⟨i,by omega,by omega,by omega,x,.inr ⟨c,b⟩⟩

variable {aa uu : HalfCore.Seq} {ii jj : Nat}
variable (e : Field r aa uu lev)
include e

theorem noThree (i : Nat) (x : aa i≤r-6) (y : aa (i+1)≤r-6) : r-5≤aa (i+2) := by
  have :=e.hr;have :=e.tri i;have :=e.up (i+1)
  omega

theorem startLast (i j : Nat) (c : consecutive r aa i j) (k0 : i+2≤j) :
    gate r (aa i) (aa (i+1)) ∧ gate r (aa j) (aa (j-1)) := by
  obtain ⟨⟨p,q,z⟩,⟨x,y,v⟩,_,f⟩:=c
  have hr:=e.hr
  constructor
  · refine ⟨q,?_⟩
    by_cases d : tiny r (aa i)
    · exact .inl d
    by_cases h : aa (i+1)≤r-6
    · have n:=noThree e i q h
      apply False.elim
      apply f (i+1) (by omega) (by omega)
      refine ⟨by omega,h,.inr ⟨?_,?_⟩⟩
      · rw [Nat.add_sub_cancel]
        exact d
      · rw [show i+1+1=i+2 by omega];unfold tiny;omega
    exact .inr (by omega)
  refine ⟨y,?_⟩
  by_cases d : tiny r (aa j)
  · exact .inl d
  by_cases h : aa (j-1)≤r-6
  · have n:=e.tri (j-2);have :=e.up (j-1)
    rw [show j-2+1=j-1 by omega,show j-2+2=j by omega] at n
    apply False.elim
    apply f (j-1) (by omega) (by omega)
    refine ⟨by omega,h,.inr ⟨?_,?_⟩⟩
    · rw [show j-1-1=j-2 by omega];unfold tiny;omega
    · rwa [show j-1+1=j by omega]
  exact .inr (by omega)

theorem single (i : Nat) (c : consecutive r aa i (i+1)) :
    book r aa uu lev i ≤ book r aa uu lev (i+1) := by
  obtain ⟨⟨_,q,z⟩,⟨_,y,v⟩,_,f⟩:=c
  have x1 : gateS r (aa i) (aa (i+1)) 0 := by
    unfold gateS gate;unfold tiny at z;omega
  have x2 : gateS r (aa (i+1)) (aa i) 0 := by
    rw [Nat.add_sub_cancel] at v
    unfold gateS gate;unfold tiny at v;omega
  have :=e.tri i;have :=e.up (i+1)
  have t:=cross (u:=uu i) (v:=uu (i+1)) (f:=aa (i+2)) e.hr (e.pos i) (e.pos (i+1))
     (e.pos (i+1)) x1 x2 (by omega) (by omega) (by omega)
     (d:=0) (by have :=e.hr;unfold toll highCharge;omega)
  unfold book;rw [e.adv];grind
end E612.Fern
