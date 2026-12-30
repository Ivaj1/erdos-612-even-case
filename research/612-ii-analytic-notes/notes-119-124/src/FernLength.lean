import FernTrack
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

def short (r : Int) (k : Nat) := 64*(k:Int)≤r+24
theorem inside (hr : 16≤r) (k : Nat) (b : short r k)
    (a : 12*(k:Int)≤s ∨ r≤2*s) : toll r s (360*(s-8*k)) := by
  unfold short at b
  unfold toll highCharge;omega

theorem readyPrice (hr : 16≤r) (k : Nat) (b : short r k) (i : 1≤x ∧ x≤r-6)
    (j : 1≤y ∧ y≤r-6) (far : ¬broad r (x+s)) :
    131*s+240*max 0 (y-x)≤360*(s-8*k) ∧ 360*(y-x)≤360*(s-8*k) := by
  unfold broad at far;unfold short at b;omega

variable {aa uu : HalfCore.Seq} {ii jj : Nat}
variable (e : Field r aa uu lev)
include e

theorem same (i k : Nat) (start : 1≤i)
    (xi : aa i≤r-6) (xj : aa (i+3*k)≤r-6)
    (bk : short r k ∨ clearLane r aa i k) :
    book r aa uu lev i≤book r aa uu lev (i+3*k) := by
  by_cases h : clearLane r aa i k
  · exact straight e i k start h
  obtain ⟨s0,xa,ab,ht⟩:=track e i k
  have i0:=And.intro (e.pos i) xi
  have j0:=And.intro (e.pos (i+3*k)) xj
  have j:=readyPrice (s:=fuel uu i k) e.hr k (bk.resolve_right h) i0 j0
     (fun t=>h (rangeTop e i k t))
  have l:=sameShift (u:=uu i) (v:=uu (i+3*k)) e.hr i0 j0 (e.pos _) (e.pos _) ab s0 j.1 j.2
  unfold book;rw [ht];omega

theorem jump (i k : Nat)
    (xi : gate r (aa i) (aa (i+1))) (xj : gate r (aa (i+3*k+1)) (aa (i+3*k)))
    (bk : short r k ∨ ∃ s, aa (i+1)≤aa (i+3*k+1)+s ∧ aa (i+3*k)≤aa i+s ∧
            toll r s (360*(fuel uu i k-8*k))) :
    book r aa uu lev i≤book r aa uu lev (i+3*k+1) := by
  obtain ⟨s0,xa,ab,ht⟩:=track e i k
  have w:=e.tri (i+3*k); have v:=e.up (i+3*k+1)
  have bp : ∃ s, aa (i+1)≤aa (i+3*k+1)+s ∧ aa (i+3*k)≤aa i+s ∧
            toll r s (360*(fuel uu i k-8*k)) := by
    rcases bk with b|b
    · refine ⟨_,ab,xa,inside e.hr k b ?_⟩
      have :=xi.1;have :=xj.1
      by_cases t : r≤2*fuel uu i k
      · exact .inr t
      exact .inl (lowFuel e i k (by omega))
    exact b
  obtain ⟨s,j,k0,v0⟩:=bp
  have e1:=cross (u:=uu i) (v:=uu (i+3*k+1)) (f:=aa (i+3*k+2)) e.hr (e.pos _)
      (e.pos _) (e.pos _) (.inl xi) (.inl xj) j k0 (by omega) v0
  unfold book
  rw [e.adv,ht]
  grind
end E612.Fern
