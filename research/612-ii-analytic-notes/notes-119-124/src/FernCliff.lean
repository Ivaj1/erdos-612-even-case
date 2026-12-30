import FernCycle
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

theorem cliff {aa uu : HalfCore.Seq} {i : Nat} (k : Nat) (h0 : 5≤k)
    (hr : r=26*(k:Int)) (e : Field r aa uu lev)
    (f0 : aa i=r-6) (f1 : aa (i+1)=r-6+11*(k:Int))
    (f2 : aa (i+3*k)=r-6+11*(k:Int)) (f3 : aa (i+3*k+1)=r-6)
    (m : fuel uu i k=14*(k:Int)) :
    book r aa uu lev i≤book r aa uu lev (i+3*k+1) := by
  refine jump e i k (by unfold gate;omega) (by unfold gate;omega)
    (.inr ⟨11*(k:Int),by omega,by omega,?_⟩)
  unfold toll highCharge
  omega

theorem cliffCycle {aa uu : HalfCore.Seq} (k : Nat) (h0 : 5≤k)
    (hr : r=26*(k:Int)) (e : Input r 9 (3*k+8) aa uu)
    (f0 : aa 3=r-6) (f1 : aa 4=r-6+11*(k:Int))
    (f2 : aa (3+3*k)=r-6+11*(k:Int)) (f3 : aa (3+3*k+1)=r-6)
    (g1 : r-5≤aa (3+3*k+1+1)) (g2 : r-5≤aa (3+3*k+1+3*2))
    (m : fuel uu 3 k=14*(k:Int)) :
    9*r*(3*k+8:Nat)≤total aa 0 (3*k+8) := by
  have w:=setup (by omega : 16≤r) e
  have i :=cliff k h0 hr w (i:=3) f0 f1 f2 f3 m
  have d : aa (3+3*k+1+3*2+1)=r-6:=by
    rw [show 3+3*k+1+3*2+1=3+(3*k+8) by omega,e.width,f0]
  have j:=jump w (3+3*k+1) 2 (by unfold gate;omega) (by unfold gate;omega)
     (.inl (by unfold short;omega))
  apply lapCost (by omega) e 3 1 (by decide)
  rw [show 3+(3*k+8)*1=3+3*k+1+3*2+1 by omega]
  exact Int.le_trans i j
end E612.Fern
