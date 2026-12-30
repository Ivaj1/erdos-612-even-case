import LindenPairFront
namespace E612.Linden
open Large
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r t p q w x y z b u g i n k R H P W D A B c j l f e : Int}

variable {s : Counts} {w : Noise}

theorem q14_4 (hr : 58≤r) (z : band14 r s w) :
    0≤s.c4+0 ∧
    0≤11*r-6*s.c1-5*s.c2-9*s.c3-34*s.c4-34*s.c5-40*s.c6-34*s.c7-31*s.c8-26 ∧
    0≤3*r-6*s.c1-5*s.c2-9*s.c3-13*s.c4-7 ∧
    0≤42*r-12*s.c1-10*s.c2-18*s.c3-34*s.c4-34*s.c5-40*s.c6-34*s.c7-31*s.c8-37 ∧
    0≤66*r-12*s.c1-10*s.c2-18*s.c3-442*s.c4-442*s.c5-520*s.c6-442*s.c7-403*s.c8-358 ∧
    0≤18*r-108*s.c1-90*s.c2-162*s.c3-234*s.c4+102*s.c5+120*s.c6+102*s.c7+93*s.c8-78 := by
  obtain ⟨l1,u1,l2,u2,l3,u3,l4,u4,l5,u5,l6,u6,l7,u7,eq1,eq2,eq3,eq4,eq5,eq6,eq7,eq8⟩:=z
  repeat' constructor
  all_goals
    apply unscale
    simp only [Int.one_mul,
      Int.mul_add (1000000000000000000000000 : Int),
      Int.mul_sub (1000000000000000000000000 : Int),
      Int.mul_neg (1000000000000000000000000 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (1 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (11 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (5 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (9 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (34 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (40 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (31 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (3 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (13 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (42 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (10 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (18 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (66 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (442 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (520 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (403 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (108 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (90 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (162 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (234 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (102 : Int),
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

theorem q14_5 (hr : 58≤r) (z : band14 r s w) :
    0≤s.c5+0 ∧
    0≤10*r-6*s.c1-5*s.c2-9*s.c3-13*s.c4-34*s.c5-40*s.c6-34*s.c7-31*s.c8-26 ∧
    0≤4*r-6*s.c1-5*s.c2-9*s.c3-13*s.c4-14*s.c5-7 ∧
    0≤42*r-12*s.c1-10*s.c2-18*s.c3-26*s.c4-34*s.c5-40*s.c6-34*s.c7-31*s.c8-38 ∧
    0≤60*r-24*s.c1-20*s.c2-36*s.c3-52*s.c4-476*s.c5-560*s.c6-476*s.c7-434*s.c8-380 ∧
    0≤24*r-96*s.c1-80*s.c2-144*s.c3-208*s.c4-224*s.c5+160*s.c6+136*s.c7+124*s.c8-56 := by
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
      Int.mul_left_comm (1000000000000000000000000 : Int) (6 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (5 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (9 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (13 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (34 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (40 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (31 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (14 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (42 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (18 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (26 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (60 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (24 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (20 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (36 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (52 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (476 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (560 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (434 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (96 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (80 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (144 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (208 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (224 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (160 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (136 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (124 : Int),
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

theorem q14_6 (hr : 58≤r) (z : band14 r s w) :
    0≤s.c6+0 ∧
    0≤8*r-6*s.c1-5*s.c2-9*s.c3-13*s.c4-14*s.c5-40*s.c6-34*s.c7-31*s.c8-26 ∧
    0≤4*r-6*s.c1-5*s.c2-9*s.c3-13*s.c4-14*s.c5-18*s.c6-7 ∧
    0≤42*r-12*s.c1-10*s.c2-18*s.c3-26*s.c4-28*s.c5-40*s.c6-34*s.c7-31*s.c8-40 ∧
    0≤80*r-60*s.c1-50*s.c2-90*s.c3-130*s.c4-140*s.c5-720*s.c6-612*s.c7-558*s.c8-490 ∧
    0≤40*r-108*s.c1-90*s.c2-162*s.c3-234*s.c4-252*s.c5-324*s.c6+136*s.c7+124*s.c8-76 := by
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
      Int.mul_left_comm (1000000000000000000000000 : Int) (40 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (34 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (31 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (4 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (18 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (42 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (12 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (10 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (26 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (28 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (80 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (60 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (50 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (90 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (130 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (140 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (720 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (612 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (558 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (108 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (162 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (234 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (252 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (324 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (136 : Int),
      Int.mul_left_comm (1000000000000000000000000 : Int) (124 : Int),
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
