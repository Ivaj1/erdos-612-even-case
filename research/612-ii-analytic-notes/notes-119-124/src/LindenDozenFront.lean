import LindenDozenRule
namespace E612.Linden
open Large
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r t p q w x y z b u g i n k R H P W D A B c j l f e : Int}

variable {s : Counts} {w : Noise}

theorem q12_1 (hr : 57≤r) (z : band12 r s w) :
    0≤s.c1+0 ∧
    0≤15*r-22*s.c1-25*s.c2-26*s.c3-30*s.c4-30*s.c5-30*s.c6-33*s.c7-36*s.c8-21 ∧
    0≤r-4*s.c1-6 ∧
    0≤36*r-22*s.c1-25*s.c2-26*s.c3-30*s.c4-30*s.c5-30*s.c6-33*s.c7-36*s.c8-25 ∧
    0≤30*r-88*s.c1-100*s.c2-104*s.c3-120*s.c4-120*s.c5-120*s.c6-132*s.c7-144*s.c8-95 ∧
    0≤2*r-68*s.c1+25*s.c2+26*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8-76 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (15 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (22 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (25 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (26 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (30 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (33 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (88 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (100 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (104 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (120 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (132 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (144 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (2 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (68 : Int),
      eq1,
      eq2,
      eq3,
      eq4,
      eq5,
      eq6,
      eq7,
      eq8]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8
    omega

theorem q12_2 (hr : 57≤r) (z : band12 r s w) :
    0≤s.c2+0 ∧
    0≤14*r-4*s.c1-25*s.c2-26*s.c3-30*s.c4-30*s.c5-30*s.c6-33*s.c7-36*s.c8-21 ∧
    0≤r-4*s.c1-6*s.c2-6 ∧
    0≤36*r-8*s.c1-25*s.c2-26*s.c3-30*s.c4-30*s.c5-30*s.c6-33*s.c7-36*s.c8-26 ∧
    0≤56*r+32*s.c1-150*s.c2-156*s.c3-180*s.c4-180*s.c5-180*s.c6-198*s.c7-216*s.c8-148 ∧
    0≤4*r-72*s.c1-108*s.c2+26*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8-82 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (14 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (25 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (26 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (30 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (33 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (8 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (56 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (32 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (150 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (156 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (180 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (198 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (216 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (72 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (108 : Int),
      eq1,
      eq2,
      eq3,
      eq4,
      eq5,
      eq6,
      eq7,
      eq8]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8
    omega

theorem q12_3 (hr : 57≤r) (z : band12 r s w) :
    0≤s.c3+0 ∧
    0≤12*r-4*s.c1-6*s.c2-26*s.c3-30*s.c4-30*s.c5-30*s.c6-33*s.c7-36*s.c8-21 ∧
    0≤2*r-4*s.c1-6*s.c2-8*s.c3-6 ∧
    0≤36*r-8*s.c1-12*s.c2-26*s.c3-30*s.c4-30*s.c5-30*s.c6-33*s.c7-36*s.c8-28 ∧
    0≤48*r+16*s.c1+24*s.c2-208*s.c3-240*s.c4-240*s.c5-240*s.c6-264*s.c7-288*s.c8-184 ∧
    0≤8*r-64*s.c1-96*s.c2-128*s.c3+60*s.c4+60*s.c5+60*s.c6+66*s.c7+72*s.c8-64 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (26 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (30 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (33 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (2 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (8 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (48 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (16 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (24 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (208 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (240 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (264 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (288 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (64 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (96 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (128 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (60 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (66 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (72 : Int),
      eq1,
      eq2,
      eq3,
      eq4,
      eq5,
      eq6,
      eq7,
      eq8]
    clear eq1 eq2 eq3 eq4 eq5 eq6 eq7 eq8
    omega
end E612.Linden
