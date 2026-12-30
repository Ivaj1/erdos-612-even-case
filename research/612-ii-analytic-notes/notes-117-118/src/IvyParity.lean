import IvyDesign
namespace E612.Ivy
open Large HalfCore Ash Oak
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q a v u h H M g s f e j' l' D C : Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem odd (hn : 1≤s) (hr : s+1≤r) :
    Design r (2*s+1) (3*s+1) (r+s) (r-1)
      ((6*s+4)*(2*r-1)) ((6*s+4)*(2*r-1)) 2 := by
  have z : 0≤(r-s-1)*s:=Int.mul_nonneg (by omega) (by omega)
  have e : 0≤s*s:=sqr s
  have l : 0≤(s-1)*r:=Int.mul_nonneg (by omega) (by omega)
  have ss:=Int.mul_nonneg (show 0≤s-1 by omega) (show 0≤s by omega)
  have oc:=Int.mul_nonneg (Int.mul_nonneg (show 0≤6*s+4 by omega)
    (show 0≤2*r-1 by omega)) (show 0≤3*s-1 by omega)
  have x : Band r (2*s+1) (3*s+1) (r+s) :=
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by grind⟩
  refine ⟨x,by omega,by omega,?_,?_,?_,by omega,by omega,?_,?_,?_,.inl ⟨?_,?_⟩,?_,?_,?_⟩
  all_goals first | grind | (unfold scale coeff;grind)

theorem even (hn : 1≤s) (hr : 2≤r) (hs : 3*s-1≤2*r) :
    Design r (2*s) (3*s) s s
      (4*r*(2*r-1)*(3*s+1)) (2*(2*r+1)*(2*r-1)*(3*s+1)) (4*r-1) := by
  have a : 0≤(r-2)*s:=Int.mul_nonneg (by omega) (by omega)
  have b : 0≤(s-1)*r:=Int.mul_nonneg (by omega) (by omega)
  have c : 0≤(s-1)*(r-2)*r:=Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have e : 0≤(r-2)*r:=Int.mul_nonneg (by omega) (by omega)
  have u : 0≤(2*r-3*s+1)*(2*r-1)*(3*s+1):=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have w : 0≤(2*r-1)*(3*s+1)*s:=Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have sm : 0≤(2*r-5)*s+2*r+1 := by grind
  have sc:=Int.mul_nonneg (Int.mul_nonneg (show 0≤2*r-1 by omega)
    (show 0≤3*s+1 by omega)) sm
  have ic:=Int.mul_nonneg (Int.mul_nonneg (show 0≤2*r-1 by omega)
    (show 0≤3*s+1 by omega)) (show 0≤r*s+2*r+2*s by grind)
  have x : Band r (2*s) (3*s) s :=
    ⟨by omega,by omega,by omega,by omega,by omega,by omega,by grind⟩
  refine ⟨x,by omega,by omega,?_,?_,?_,?_,by omega,?_,?_,?_,.inl ⟨?_,?_⟩,?_,?_,?_⟩
  all_goals first | grind | (unfold scale coeff;grind)

theorem perfect : Design 12 10 15 5 5 10304 11040 27 := by
  refine ⟨ten (by decide),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide
end E612.Ivy
