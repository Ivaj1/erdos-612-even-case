import IvyFourth
namespace E612.Ivy
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q v h H M g s f e j' l' D C : Int}
variable {lev : Nat → Int}
variable {a : Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

theorem belowNine (hr : 16≤r) (e : Jump r 9 (r-6) x a b z y f p q s v) :
    19≤p+q+s := by
  have l:=e.pos;have u:=e.extra;have m:=e.maxB;have j:=e.sides
  have k:=(bothSides e).1;have w:=e.pairs
  by_cases h0 : p+q+s≤18
  · have u1:=Int.mul_le_mul_of_nonneg_left (show 2*r-10≤a+z by omega) (show 0≤q by omega)
    have u2:=Int.mul_le_mul_of_nonneg_right (show p+s≤18-q by omega) (show 0≤2*r*q-b by omega)
    have u3:=Int.mul_le_mul_of_nonneg_left (show 2*r*q-b≤2*r*q+q-25*r-5 by omega) (show 0≤18-q by omega)
    have k0 : 0≤(q-15)*(2*q-29) ∧ 0≤(q-15)*(33*q-482) := by
      rcases Int.le_total 15 q with g|g
      · exact ⟨Int.mul_nonneg (by omega) (by omega),Int.mul_nonneg (by omega) (by omega)⟩
      by_cases p0 : q=15
      · subst q;decide
      exact ⟨Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega),
        Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)⟩
    have :=Int.mul_nonneg (show 0≤r-16 by omega) k0.1
    grind
  omega

theorem belowTen (e : Jump 12 10 5 x a b z y f p q s v) :
    210≤15*(p+s)+12*q := by
  have l:=e.pos;have u:=e.extra;have m:=e.maxB;have j:=e.sides
  have k:=(bothSides e).1;have w:=e.before
  by_cases h0 : 15*(p+s)+12*q<210
  · have h1 : p=1:=by omega
    have h2 : q=14:=by omega
    rw [h1,h2] at w;omega
  omega
end E612.Ivy
