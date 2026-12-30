import LindenDozenFront
namespace E612.Linden
open Large
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r t p q w x y z b u g i n k R H P W D A B c j l f e : Int}

variable {s : Counts} {w : Noise}

theorem q12_4 (hr : 57≤r) (z : band12 r s w) :
    0≤s.c4+0 ∧
    0≤10*r-4*s.c1-6*s.c2-8*s.c3-30*s.c4-30*s.c5-30*s.c6-33*s.c7-36*s.c8-21 ∧
    0≤2*r-4*s.c1-6*s.c2-8*s.c3-11*s.c4-6 ∧
    0≤36*r-8*s.c1-12*s.c2-16*s.c3-30*s.c4-30*s.c5-30*s.c6-33*s.c7-36*s.c8-30 ∧
    0≤60*r-4*s.c1-6*s.c2-8*s.c3-330*s.c4-330*s.c5-330*s.c6-363*s.c7-396*s.c8-250 ∧
    0≤12*r-68*s.c1-102*s.c2-136*s.c3-187*s.c4+60*s.c5+60*s.c6+66*s.c7+72*s.c8-71 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (10 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (8 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (30 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (33 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (2 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (11 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (16 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (60 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (330 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (363 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (396 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (68 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (102 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (136 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (187 : Int),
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

theorem q12_5 (hr : 57≤r) (z : band12 r s w) :
    0≤s.c5+0 ∧
    0≤9*r-4*s.c1-6*s.c2-8*s.c3-11*s.c4-30*s.c5-30*s.c6-33*s.c7-36*s.c8-21 ∧
    0≤3*r-4*s.c1-6*s.c2-8*s.c3-11*s.c4-12*s.c5-6 ∧
    0≤36*r-8*s.c1-12*s.c2-16*s.c3-22*s.c4-30*s.c5-30*s.c6-33*s.c7-36*s.c8-31 ∧
    0≤54*r-12*s.c1-18*s.c2-24*s.c3-33*s.c4-360*s.c5-360*s.c6-396*s.c7-432*s.c8-267 ∧
    0≤18*r-60*s.c1-90*s.c2-120*s.c3-165*s.c4-180*s.c5+90*s.c6+99*s.c7+108*s.c8-54 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (9 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (8 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (11 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (30 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (33 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (3 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (16 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (22 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (54 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (18 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (24 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (360 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (396 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (432 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (60 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (90 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (120 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (165 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (180 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (99 : Int),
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

theorem q12_6 (hr : 57≤r) (z : band12 r s w) :
    0≤s.c6+0 ∧
    0≤8*r-4*s.c1-6*s.c2-8*s.c3-11*s.c4-12*s.c5-30*s.c6-33*s.c7-36*s.c8-21 ∧
    0≤4*r-4*s.c1-6*s.c2-8*s.c3-11*s.c4-12*s.c5-13*s.c6-6 ∧
    0≤36*r-8*s.c1-12*s.c2-16*s.c3-22*s.c4-24*s.c5-30*s.c6-33*s.c7-36*s.c8-32 ∧
    0≤48*r-20*s.c1-30*s.c2-40*s.c3-55*s.c4-60*s.c5-390*s.c6-429*s.c7-468*s.c8-284 ∧
    0≤24*r-52*s.c1-78*s.c2-104*s.c3-143*s.c4-156*s.c5-169*s.c6+132*s.c7+144*s.c8-37 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (8 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (11 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (30 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (33 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (13 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (16 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (22 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (24 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (48 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (20 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (40 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (55 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (60 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (390 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (429 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (468 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (52 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (78 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (104 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (143 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (156 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (169 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (132 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (144 : Int),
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
