import FirForms
namespace E612.Fir
open Large
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t p q w x y z b u g i n k R H P W D A : Int}
set_option maxHeartbeats 15000000
set_option linter.unusedSimpArgs false
variable {s w : Vector}
theorem unscale {v : Int} (e : -100000000000000000000000000000000000000000000000000000000000000000<100000000000000000000000000000000000000000000000000000000000000000*v) : 0≤v := by omega

theorem q1 (h : 130≤r) (z : band r s w) :
    0≤s.c1-1 ∧
    0≤11*r-(5+22*s.c1+19*s.c2+23*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) ∧
    0≤1*r-(5+6*s.c1) ∧
    0≤30*r-0-(5+22*s.c1+19*s.c2+23*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12)-(5) ∧
    0≤11*(4*r-18+(5))+127-6*(5+22*s.c1+19*s.c2+23*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12) ∧
    0≤1*(4*r-8+(5+6*s.c1+19*s.c2+23*s.c3+19*s.c4+23*s.c5+23*s.c6+24*s.c7+27*s.c8+30*s.c9+24*s.c10+27*s.c11+24*s.c12))+17-16*(5+6*s.c1) := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,l8,u8,l9,u9,l10,u10,l11,u11,l12,u12,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8,eq9,eq10,eq11,eq12⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (100000000000000000000000000000000000000000000000000000000000000000 : Int),
      Int.mul_sub (100000000000000000000000000000000000000000000000000000000000000000 : Int),
      Int.mul_left_comm (100000000000000000000000000000000000000000000000000000000000000000 : Int) (11 : Int),
      Int.mul_left_comm (100000000000000000000000000000000000000000000000000000000000000000 : Int) (22 : Int),
      Int.mul_left_comm (100000000000000000000000000000000000000000000000000000000000000000 : Int) (19 : Int),
      Int.mul_left_comm (100000000000000000000000000000000000000000000000000000000000000000 : Int) (23 : Int),
      Int.mul_left_comm (100000000000000000000000000000000000000000000000000000000000000000 : Int) (24 : Int),
      Int.mul_left_comm (100000000000000000000000000000000000000000000000000000000000000000 : Int) (27 : Int),
      Int.mul_left_comm (100000000000000000000000000000000000000000000000000000000000000000 : Int) (30 : Int),
      Int.mul_left_comm (100000000000000000000000000000000000000000000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (100000000000000000000000000000000000000000000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (100000000000000000000000000000000000000000000000000000000000000000 : Int) (16 : Int),
      eq1,
      eq2,
      eq3,
      eq4,
      eq5,
      eq6,
      eq7,
      eq8,
      eq9,
      eq10,
      eq11,
      eq12]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8 eq9 eq10 eq11 eq12
    omega
end E612.Fir
