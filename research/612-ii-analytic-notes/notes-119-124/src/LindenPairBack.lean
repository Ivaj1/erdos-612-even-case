import LindenPairMiddle
namespace E612.Linden
open Large
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r t p q w x y z b u g i n k R H P W D A B c j l f e : Int}

variable {s : Counts} {w : Noise}

theorem q14_7 (hr : 58≤r) (z : band14 r s w) :
    0≤s.c7+0 ∧
    0≤8*r-6*s.c1-5*s.c2-9*s.c3-13*s.c4-14*s.c5-18*s.c6-34*s.c7-31*s.c8-26 ∧
    0≤6*r-6*s.c1-5*s.c2-9*s.c3-13*s.c4-14*s.c5-18*s.c6-16*s.c7-7 ∧
    0≤42*r-12*s.c1-10*s.c2-18*s.c3-26*s.c4-28*s.c5-36*s.c6-34*s.c7-31*s.c8-40 ∧
    0≤48*r-48*s.c1-40*s.c2-72*s.c3-104*s.c4-112*s.c5-144*s.c6-544*s.c7-496*s.c8-424 ∧
    0≤36*r-72*s.c1-60*s.c2-108*s.c3-156*s.c4-168*s.c5-216*s.c6-192*s.c7+186*s.c8-12 := by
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
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (5 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (9 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (13 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (14 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (18 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (34 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (31 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (16 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (42 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (10 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (26 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (28 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (48 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (40 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (72 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (104 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (112 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (144 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (544 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (496 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (60 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (108 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (156 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (168 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (216 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (192 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (186 : Int),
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

theorem q14_8 (hr : 58≤r) (z : band14 r s w) :
    0≤s.c8+0 ∧
    0≤8*r-6*s.c1-5*s.c2-9*s.c3-13*s.c4-14*s.c5-18*s.c6-16*s.c7-31*s.c8-26 ∧
    0≤7*r-6*s.c1-5*s.c2-9*s.c3-13*s.c4-14*s.c5-18*s.c6-16*s.c7-15*s.c8-7 ∧
    0≤42*r-12*s.c1-10*s.c2-18*s.c3-26*s.c4-28*s.c5-36*s.c6-32*s.c7-31*s.c8-40 ∧
    0≤32*r-42*s.c1-35*s.c2-63*s.c3-91*s.c4-98*s.c5-126*s.c6-112*s.c7-465*s.c8-391 ∧
    0≤28*r-54*s.c1-45*s.c2-81*s.c3-117*s.c4-126*s.c5-162*s.c6-144*s.c7-135*s.c8+23 := by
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
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (5 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (9 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (13 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (14 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (18 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (16 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (31 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (7 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (15 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (42 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (10 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (26 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (28 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (32 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (35 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (63 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (91 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (98 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (126 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (112 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (465 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (54 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (45 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (81 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (117 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (162 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (144 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (135 : Int),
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

theorem q14_9 (hr : 58≤r) (z : band14 r s w) :
    0≤42*r-56*s.c1-50*s.c2-58*s.c3-68*s.c4-68*s.c5-80*s.c6-68*s.c7-62*s.c8-72 ∧
    0≤28*s.c1+25*s.c2+29*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8-101 ∧
    0≤6*r-6*s.c1-5*s.c2-9*s.c3-13*s.c4-14*s.c5-18*s.c6-16*s.c7-15*s.c8-26 ∧
    0≤48*r-78*s.c1-65*s.c2-117*s.c3-169*s.c4-182*s.c5-234*s.c6-208*s.c7-195*s.c8-499 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (42 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (56 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (50 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (58 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (68 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (80 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (62 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (28 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (25 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (29 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (34 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (40 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (31 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (5 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (9 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (13 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (14 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (18 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (16 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (15 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (48 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (78 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (65 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (117 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (169 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (182 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (234 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (208 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (195 : Int),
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
