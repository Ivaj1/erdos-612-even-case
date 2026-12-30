import FernSelect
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

def admits (r : Int) (aa uu : HalfCore.Seq) (i j : Nat) :=
  ∃ k : Nat,
    (j=i+3*k ∧ (short r k ∨ clearLane r aa i k)) ∨
    (j=i+3*k+1 ∧ (short r k ∨ ∃ s, aa (i+1)≤aa (i+3*k+1)+s ∧ aa (i+3*k)≤aa i+s ∧
            toll r s (360*(fuel uu i k-8*k)))) ∨
    (j=i+3*k+2 ∧ (short r k ∨ 9*(k+1:Nat)≤sideSum uu i k))

theorem quick {aa uu : HalfCore.Seq} (i j : Nat) (x : i≤j) (y : short r ((j-i)/3)) :
    admits r aa uu i j := by
  let k:=(j-i)/3
  have v : j=i+3*k ∨ j=i+3*k+1 ∨ j=i+3*k+2:=by unfold k;omega
  refine ⟨k,?_⟩
  rcases v with l|l|l
  · exact .inl ⟨l,.inl y⟩
  · exact .inr (.inl ⟨l,.inl y⟩)
  exact .inr (.inr ⟨l,.inl y⟩)

variable {aa uu : HalfCore.Seq} {ii jj : Nat}
variable (e : Field r aa uu lev)
include e

theorem every (i j : Nat) (c : consecutive r aa i j) (ok : admits r aa uu i j) :
    book r aa uu lev i≤book r aa uu lev j := by
  by_cases l : j=i+1
  · subst j;exact single e i c
  have x:=c.1.1;have ij:=c.2.2.1
  have xi:=c.1.2.1;have xj:=c.2.1.2.1
  obtain ⟨k,⟨h,s⟩|⟨h,s⟩|⟨h,s⟩⟩:=ok
  · subst j; exact same e i k x xi xj s
  · obtain ⟨a,b⟩:=startLast e i j c (by omega)
    subst j;rw [Nat.add_sub_cancel] at b
    exact jump e i k a b s
  subst j; exact double e i k xi xj s

theorem piece (i j : Nat) (p : spot r aa i) (q : spot r aa j) (v : i≤j)
    (ok : ∀ a b, i≤a → b≤j → consecutive r aa a b → admits r aa uu a b) :
    book r aa uu lev i≤book r aa uu lev j := by
  by_cases d : j=i
  · subst j;omega
  have k : ∃ b, i<b ∧ spot r aa b := ⟨j,by omega,q⟩
  obtain ⟨b,⟨hb,hc⟩,u⟩:=earliest k
  have bj : b≤j:=Nat.le_of_not_gt (fun l=>u j l ⟨by omega,q⟩)
  have c : consecutive r aa i b := ⟨p,hc,hb,fun a f g h=>u a g ⟨f,h⟩⟩
  exact Int.le_trans (every e i b c (ok i b (by omega) bj c))
    (piece b j hc q bj (fun a d g=>ok a d (by omega)))
termination_by j-i
decreasing_by all_goals omega
end E612.Fern
