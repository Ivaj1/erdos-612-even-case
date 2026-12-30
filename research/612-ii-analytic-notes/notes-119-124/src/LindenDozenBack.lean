import LindenDozenMiddle
namespace E612.Linden
open Large
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r t p q w x y z b u g i n k R H P W D A B c j l f e : Int}

variable {s : Counts} {w : Noise}

theorem q12_7 (hr : 57≤r) (z : band12 r s w) :
    0≤s.c7+0 ∧
    0≤7*r-4*s.c1-6*s.c2-8*s.c3-11*s.c4-12*s.c5-13*s.c6-33*s.c7-36*s.c8-21 ∧
    0≤4*r-4*s.c1-6*s.c2-8*s.c3-11*s.c4-12*s.c5-13*s.c6-15*s.c7-6 ∧
    0≤36*r-8*s.c1-12*s.c2-16*s.c3-22*s.c4-24*s.c5-26*s.c6-33*s.c7-36*s.c8-33 ∧
    0≤56*r-32*s.c1-48*s.c2-64*s.c3-88*s.c4-96*s.c5-104*s.c6-495*s.c7-540*s.c8-328 ∧
    0≤32*r-56*s.c1-84*s.c2-112*s.c3-154*s.c4-168*s.c5-182*s.c6-210*s.c7+144*s.c8-46 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (7 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (8 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (11 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (13 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (33 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (15 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (16 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (22 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (24 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (26 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (56 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (32 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (48 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (64 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (88 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (96 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (104 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (495 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (540 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (84 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (112 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (154 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (168 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (182 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (210 : Int),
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

theorem q12_8 (hr : 57≤r) (z : band12 r s w) :
    0≤s.c8+0 ∧
    0≤6*r-4*s.c1-6*s.c2-8*s.c3-11*s.c4-12*s.c5-13*s.c6-15*s.c7-36*s.c8-21 ∧
    0≤4*r-4*s.c1-6*s.c2-8*s.c3-11*s.c4-12*s.c5-13*s.c6-15*s.c7-17*s.c8-6 ∧
    0≤36*r-8*s.c1-12*s.c2-16*s.c3-22*s.c4-24*s.c5-26*s.c6-30*s.c7-36*s.c8-34 ∧
    0≤60*r-44*s.c1-66*s.c2-88*s.c3-121*s.c4-132*s.c5-143*s.c6-165*s.c7-612*s.c8-370 ∧
    0≤40*r-60*s.c1-90*s.c2-120*s.c3-165*s.c4-180*s.c5-195*s.c6-225*s.c7-255*s.c8-55 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (8 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (11 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (13 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (15 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (17 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (16 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (22 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (24 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (26 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (30 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (60 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (44 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (66 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (88 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (121 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (132 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (143 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (165 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (612 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (40 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (90 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (120 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (180 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (195 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (225 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (255 : Int),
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

theorem q12_9 (hr : 57≤r) (z : band12 r s w) :
    0≤36*r-44*s.c1-50*s.c2-52*s.c3-60*s.c4-60*s.c5-60*s.c6-66*s.c7-72*s.c8-59 ∧
    0≤22*s.c1+25*s.c2+26*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8-70 ∧
    0≤6*r-4*s.c1-6*s.c2-8*s.c3-11*s.c4-12*s.c5-13*s.c6-15*s.c7-17*s.c8-21 ∧
    0≤36*r-36*s.c1-54*s.c2-72*s.c3-99*s.c4-108*s.c5-117*s.c6-135*s.c7-153*s.c8-318 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (44 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (50 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (52 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (60 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (66 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (72 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (22 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (25 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (26 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (30 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (33 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (8 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (11 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (13 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (15 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (17 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (54 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (99 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (108 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (117 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (135 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (153 : Int),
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
