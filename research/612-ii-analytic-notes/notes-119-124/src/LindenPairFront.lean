import LindenPairRule
namespace E612.Linden
open Large
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r t p q w x y z b u g i n k R H P W D A B c j l f e : Int}

variable {s : Counts} {w : Noise}

theorem q14_1 (hr : 58≤r) (z : band14 r s w) :
    0≤s.c1+0 ∧
    0≤17*r-28*s.c1-25*s.c2-29*s.c3-34*s.c4-34*s.c5-40*s.c6-34*s.c7-31*s.c8-26 ∧
    0≤r-6*s.c1-7 ∧
    0≤42*r-28*s.c1-25*s.c2-29*s.c3-34*s.c4-34*s.c5-40*s.c6-34*s.c7-31*s.c8-31 ∧
    0≤68*r-168*s.c1-150*s.c2-174*s.c3-204*s.c4-204*s.c5-240*s.c6-204*s.c7-186*s.c8-184 ∧
    0≤4*r-126*s.c1+25*s.c2+29*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8-115 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (17 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (28 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (25 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (29 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (34 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (40 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (31 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (42 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (68 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (168 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (150 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (174 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (204 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (240 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (186 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (126 : Int),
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

theorem q14_2 (hr : 58≤r) (z : band14 r s w) :
    0≤s.c2+0 ∧
    0≤17*r-6*s.c1-25*s.c2-29*s.c3-34*s.c4-34*s.c5-40*s.c6-34*s.c7-31*s.c8-26 ∧
    0≤2*r-6*s.c1-5*s.c2-7 ∧
    0≤42*r-12*s.c1-25*s.c2-29*s.c3-34*s.c4-34*s.c5-40*s.c6-34*s.c7-31*s.c8-31 ∧
    0≤34*r+72*s.c1-125*s.c2-145*s.c3-170*s.c4-170*s.c5-200*s.c6-170*s.c7-155*s.c8-142 ∧
    0≤4*r-108*s.c1-90*s.c2+58*s.c3+68*s.c4+68*s.c5+80*s.c6+68*s.c7+62*s.c8-84 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (17 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (25 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (29 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (34 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (40 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (31 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (2 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (5 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (42 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (72 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (125 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (145 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (170 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (200 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (155 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (108 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (90 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (58 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (68 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (80 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (62 : Int),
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

theorem q14_3 (hr : 58≤r) (z : band14 r s w) :
    0≤s.c3+0 ∧
    0≤14*r-6*s.c1-5*s.c2-29*s.c3-34*s.c4-34*s.c5-40*s.c6-34*s.c7-31*s.c8-26 ∧
    0≤3*r-6*s.c1-5*s.c2-9*s.c3-7 ∧
    0≤42*r-12*s.c1-10*s.c2-29*s.c3-34*s.c4-34*s.c5-40*s.c6-34*s.c7-31*s.c8-34 ∧
    0≤56*r+30*s.c1+25*s.c2-261*s.c3-306*s.c4-306*s.c5-360*s.c6-306*s.c7-279*s.c8-253 ∧
    0≤12*r-102*s.c1-85*s.c2-153*s.c3+102*s.c4+102*s.c5+120*s.c6+102*s.c7+93*s.c8-69 := by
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
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (5 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (29 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (34 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (40 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (31 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (3 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (9 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (42 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (10 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (56 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (30 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (25 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (261 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (306 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (360 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (279 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (102 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (85 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (153 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (120 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (93 : Int),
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
