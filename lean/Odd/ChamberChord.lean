import Odd.Chamber

/-! Rank sensitivity on five cuts with the same complete key.
A walk changing rank three times forces a positive deviation from
linear interpolation between two inexpensive comparison cuts. -/
namespace E612.Odd.Chamber.Chord
open Port Sector
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
set_option Elab.async false

abbrev Cut := Letter × Letter
def flow (P : Family) (r : ℕ) (c : Cut) := flux P r c.1 c.2
def shift (P : Family) (r s : ℕ) (c : Cut) := flow P r c - flow P s c
def segment (r H t : ℕ) : Cut → List Letter → Cut → ℤ → Bool
  | a,[],b,m => decide (a=b ∧ m=0)
  | (a,b),c::l,d,m => decide (valid r H t r a b c) &&
      segment r H t (b,c) l d (m+↑(H*t)-b.1)

def probes (r H t : ℕ) (a : Cut) :=
  valid r H t r a.1 a.1 a.2 ∧ valid r H t r a.1 a.2 a.1
instance (r H t a) : Decidable (probes r H t a) := by unfold probes;infer_instance

variable {r H t : ℕ} {P : Family} {a b : Cut} {l : List Letter} {m : ℤ}

theorem bound (h : Port.Good H r t (P r)) (s : segment r H t a l b m = true) :
    flow P r a - flow P r b ≤ 2*(m:ℝ) := by
  induction l generalizing a m with
  | nil =>
    rw [segment,decide_eq_true_eq] at s
    simp [s.1,s.2]
  | cons c l ih =>
    obtain ⟨x,y⟩ := a
    rw [segment,Bool.and_eq_true,decide_eq_true_eq] at s
    obtain ⟨_,_,v,w⟩ := Port.check s.1
    have go := h _ _ _ v
    have rev := h _ _ _ w
    have rest := ih s.2
    simp only [flow,flux,Pays,Int.cast_add,Int.cast_sub,Int.cast_natCast] at go rev rest ⊢
    linarith only [go,rev,rest]

theorem probe (h : Port.Good H r t (P r)) (s : probes r H t a) :
    2*((↑(H*t):ℝ)-a.1.1) ≤ flow P r a ∧ flow P r a ≤ (a.2.1:ℝ)-↑(H*t) := by
  have g := h _ _ _ (Port.check s.1).2.2.1
  have k := h _ _ _ (Port.check s.1).2.2.2
  have j := h _ _ _ (Port.check s.2).2.2.1
  unfold Pays at g k j
  unfold flow flux
  constructor <;> linarith only [g,k,j]

def residual (P : Family) (r s : ℕ) (a b c : Cut) (k : ℕ) : ℝ :=
  1050 * shift P r s c - (1050-(k:ℝ))*shift P r s a - k*shift P r s b

/-- No regularity at other cuts is required. The common base cancels. -/
def affine (P : Family) (r s : ℕ) (l : List Cut) (u : ℝ) :=
  ∃ α β : ℝ, ∀ c ∈ l, shift P r s c = α+β*((c.2.1:ℝ)-c.1.1)+u*(2*(c.1.1:ℝ)+c.2.1)

theorem calc_residual {s k h : ℕ} {c : Cut} {u : ℝ}
    (f : affine P r s [a,b,c] u)
    (gap : b.2.1+a.1.1=a.2.1+b.1.1+1050)
    (pos : c.2.1+a.1.1=a.2.1+c.1.1+k)
    (flat : 2*b.1.1+b.2.1=2*a.1.1+a.2.1)
    (height : 2*c.1.1+c.2.1=2*a.1.1+a.2.1+h) :
    residual P r s a b c k = 1050*(h:ℝ)*u := by
  obtain ⟨α,β,f⟩ := f
  have d : (b.2.1:ℝ)-b.1.1 = (a.2.1:ℝ)-a.1.1+1050 := by
    have g : (b.2.1:ℝ)+a.1.1 = (a.2.1:ℝ)+b.1.1+1050 := by exact_mod_cast gap
    linarith
  have e : (c.2.1:ℝ)-c.1.1 = (a.2.1:ℝ)-a.1.1+k := by
    have g : (c.2.1:ℝ)+a.1.1 = (a.2.1:ℝ)+c.1.1+k := by exact_mod_cast pos
    linarith
  have y : 2*(b.1.1:ℝ)+b.2.1 = 2*(a.1.1:ℝ)+a.2.1 := by exact_mod_cast flat
  have z : 2*(c.1.1:ℝ)+c.2.1 = 2*(a.1.1:ℝ)+a.2.1+h := by exact_mod_cast height
  rw [residual,f a (by simp),f b (by simp),f c (by simp),d,e,y,z]
  ring

/- t=9 and reference rank 56. -/
def cut9_0 : Cut := ((755,14),(755,14))
def cut9_1 : Cut := ((499,14),(969,14))
def cut9_2 : Cut := ((390,14),(1053,14))
def cut9_3 : Cut := ((264,14),(1126,14))
def cut9_4 : Cut := ((179,2),(179,2))
def left9 : Cut := ((503,14),(511,14))
def right9 : Cut := ((153,14),(1211,14))

theorem shared9 : [right9,cut9_1,cut9_2,cut9_3].all
    (fun c => decide (key 56 9 c.1 c.2 = key 56 9 left9.1 left9.2)) = true :=
  by decide +kernel

def part9_0 : List Letter := [
  (7,1),(742,13),(767,14),(8,1),(729,13),(779,14),(9,1),(716,13),
  (791,14),(10,1),(703,13),(803,14),(11,1),(690,13),(815,14),(12,1),
  (677,13),(827,14),(13,1),(664,13),(839,14),(14,1),(651,13),(851,14),
  (15,1),(638,13),(863,14),(16,1),(625,13),(875,14),(17,1),(612,12),
  (886,15),(20,1),(598,11),(896,16),(25,1),(583,10),(905,17),(32,1),
  (567,10),(914,17),(39,1),(551,12),(925,14),(41,1),(538,12),(936,14),
  (43,1),(525,11),(946,15),(47,1),(511,12),(957,14),(49,2),(499,14),
  (969,14)]

private theorem leg9_0 : segment 56 56 9 cut9_0 part9_0 cut9_1 (-151) = true :=
  by decide +kernel

def part9_1 : List Letter := [
  (49,1),(486,11),(979,15),(53,1),(472,11),(989,15),(57,1),(458,11),
  (999,15),(61,1),(444,12),(1010,14),(63,1),(431,12),(1021,14),(65,1),
  (418,12),(1032,14),(67,1),(405,9),(1040,16),(74,1),(390,14),(1053,14)]

private theorem leg9_1 : segment 52 56 9 cut9_1 part9_1 cut9_2 (-64) = true :=
  by decide +kernel

def part9_2 : List Letter := [
  (74,1),(377,9),(1061,16),(81,1),(362,10),(1070,15),(86,1),(348,10),
  (1079,15),(91,1),(334,10),(1088,15),(96,1),(320,8),(1095,16),(104,1),
  (305,9),(1103,15),(110,2),(292,8),(1109,16),(118,2),(278,7),(1114,16),
  (127,2),(264,14),(1126,14)]

private theorem leg9_2 : segment 48 56 9 cut9_2 part9_2 cut9_3 (-69) = true :=
  by decide +kernel

def part9_3 : List Letter := [
  (127,1),(251,8),(1133,15),(134,1),(237,7),(1139,15),(142,1),(223,5),
  (1143,16),(153,2),(209,5),(1146,16),(164,2),(195,3),(1147,18),(179,2),
  (179,2)]

private theorem leg9_3 : segment 42 56 9 cut9_3 part9_3 cut9_4 (280) = true :=
  by decide +kernel

theorem chord9 (h : ∀ r, 42≤r → r≤56 → Port.Good 56 r 9 (P r)) :
    1190 ≤ residual P 56 52 left9 right9 cut9_1 462 +
      residual P 52 48 left9 right9 cut9_2 655 +
      residual P 48 42 left9 right9 cut9_3 854 := by
  have g0 := h 56 (by decide) (by decide)
  have b0 := bound g0 leg9_0
  have l0 := probe g0 (a:=left9) (by decide +kernel)
  have u0 := probe g0 (a:=right9) (by decide +kernel)
  have g1 := h 52 (by decide) (by decide)
  have b1 := bound g1 leg9_1
  have l1 := probe g1 (a:=left9) (by decide +kernel)
  have u1 := probe g1 (a:=right9) (by decide +kernel)
  have g2 := h 48 (by decide) (by decide)
  have b2 := bound g2 leg9_2
  have l2 := probe g2 (a:=left9) (by decide +kernel)
  have u2 := probe g2 (a:=right9) (by decide +kernel)
  have g3 := h 42 (by decide) (by decide)
  have b3 := bound g3 leg9_3
  have l3 := probe g3 (a:=left9) (by decide +kernel)
  have u3 := probe g3 (a:=right9) (by decide +kernel)
  have w0 : flow P 56 cut9_0 = 0 := by simp [flow,flux,cut9_0]
  have w4 : flow P 42 cut9_4 = 0 := by simp [flow,flux,cut9_4]
  rw [w0] at b0
  rw [w4] at b3
  unfold residual shift
  norm_num [left9,right9] at l0 l1 l2 l3 u0 u1 u2 u3 ⊢
  norm_num at b0 b1 b2 b3
  linarith only [b0,b1,b2,b3,l0.2,l1.1,l2.1,l3.1,u0.2,u1.2,u2.2,u3.1]

theorem normal9 (h : ∀ r, 42≤r → r≤56 → Port.Good 56 r 9 (P r)) {u v w : ℝ}
    (a0 : affine P 56 52 [left9,right9,cut9_1] u)
    (a1 : affine P 52 48 [left9,right9,cut9_2] v)
    (a2 : affine P 48 42 [left9,right9,cut9_3] w)
    : 1190 ≤ 1050*(450*u+316*v+137*w) := by
  have z := chord9 h
  rw [calc_residual (k:=462) (h:=450) a0 (by decide) (by decide) (by decide) (by decide)] at z
  rw [calc_residual (k:=655) (h:=316) a1 (by decide) (by decide) (by decide) (by decide)] at z
  rw [calc_residual (k:=854) (h:=137) a2 (by decide) (by decide) (by decide) (by decide)] at z
  norm_num at z
  linarith only [z]

theorem no_gap9 (h : ∀ r, 42≤r → r≤56 → Port.Good 56 r 9 (P r)) :
    ¬(affine P 56 52 [left9,right9,cut9_1] 0 ∧
      affine P 52 48 [left9,right9,cut9_2] 0 ∧
      affine P 48 42 [left9,right9,cut9_3] 0) := by
  rintro ⟨a,b,c⟩
  have z := normal9 h a b c
  norm_num at z

/- t=8 and reference rank 61. -/
def cut8_0 : Cut := ((732,12),(732,12))
def cut8_1 : Cut := ((460,12),(959,12))
def cut8_2 : Cut := ((350,12),(1037,12))
def cut8_3 : Cut := ((242,12),(1100,12))
def cut8_4 : Cut := ((170,2),(170,2))
def left8 : Cut := ((487,12),(494,12))
def right8 : Cut := ((137,12),(1194,12))

theorem shared8 : [right8,cut8_1,cut8_2,cut8_3].all
    (fun c => decide (key 61 8 c.1 c.2 = key 61 8 left8.1 left8.2)) = true :=
  by decide +kernel

def part8_0 : List Letter := [
  (4,1),(721,12),(743,12),(4,1),(710,12),(754,12),(4,1),(699,12),
  (765,12),(4,1),(688,12),(776,12),(4,1),(677,12),(787,12),(4,1),
  (666,12),(798,12),(4,1),(655,12),(809,12),(4,1),(644,12),(820,12),
  (4,1),(633,12),(831,12),(4,1),(622,12),(842,12),(4,1),(611,11),
  (852,13),(6,1),(599,10),(861,14),(10,1),(586,10),(870,14),(14,1),
  (573,10),(879,14),(18,1),(560,9),(887,15),(24,1),(546,9),(895,15),
  (30,1),(532,9),(903,15),(36,1),(518,10),(912,13),(39,1),(506,10),
  (921,13),(42,1),(494,10),(930,13),(45,1),(482,10),(939,13),(48,1),
  (470,11),(949,12),(49,2),(460,12),(959,12)]

private theorem leg8_0 : segment 61 61 8 cut8_0 part8_0 cut8_1 (-160) = true :=
  by decide +kernel

def part8_1 : List Letter := [
  (49,1),(449,9),(967,14),(54,1),(436,10),(976,13),(57,1),(424,10),
  (985,13),(60,1),(412,10),(994,13),(63,1),(400,10),(1003,13),(66,1),
  (388,10),(1012,13),(69,1),(376,8),(1019,14),(75,1),(363,8),(1026,14),
  (81,1),(350,12),(1037,12)]

private theorem leg8_1 : segment 56 61 8 cut8_1 part8_1 cut8_2 (-63) = true :=
  by decide +kernel

def part8_2 : List Letter := [
  (81,1),(339,8),(1044,14),(87,1),(326,9),(1052,13),(91,1),(314,9),
  (1060,13),(95,1),(302,9),(1068,13),(99,1),(290,6),(1073,15),(108,1),
  (276,8),(1080,13),(113,2),(265,8),(1086,13),(118,2),(254,6),(1090,14),
  (126,2),(242,12),(1100,12)]

private theorem leg8_2 : segment 52 61 8 cut8_2 part8_2 cut8_3 (-60) = true :=
  by decide +kernel

def part8_3 : List Letter := [
  (126,1),(231,7),(1106,13),(132,1),(219,5),(1110,14),(141,1),(206,6),
  (1115,13),(148,2),(195,4),(1117,14),(158,2),(183,3),(1118,15),(170,2),
  (170,2)]

private theorem leg8_3 : segment 46 61 8 cut8_3 part8_3 cut8_4 (279) = true :=
  by decide +kernel

theorem chord8 (h : ∀ r, 46≤r → r≤61 → Port.Good 61 r 8 (P r)) :
    2764 ≤ residual P 61 56 left8 right8 cut8_1 492 +
      residual P 56 52 left8 right8 cut8_2 680 +
      residual P 52 46 left8 right8 cut8_3 851 := by
  have g0 := h 61 (by decide) (by decide)
  have b0 := bound g0 leg8_0
  have l0 := probe g0 (a:=left8) (by decide +kernel)
  have u0 := probe g0 (a:=right8) (by decide +kernel)
  have g1 := h 56 (by decide) (by decide)
  have b1 := bound g1 leg8_1
  have l1 := probe g1 (a:=left8) (by decide +kernel)
  have u1 := probe g1 (a:=right8) (by decide +kernel)
  have g2 := h 52 (by decide) (by decide)
  have b2 := bound g2 leg8_2
  have l2 := probe g2 (a:=left8) (by decide +kernel)
  have u2 := probe g2 (a:=right8) (by decide +kernel)
  have g3 := h 46 (by decide) (by decide)
  have b3 := bound g3 leg8_3
  have l3 := probe g3 (a:=left8) (by decide +kernel)
  have u3 := probe g3 (a:=right8) (by decide +kernel)
  have w0 : flow P 61 cut8_0 = 0 := by simp [flow,flux,cut8_0]
  have w4 : flow P 46 cut8_4 = 0 := by simp [flow,flux,cut8_4]
  rw [w0] at b0
  rw [w4] at b3
  unfold residual shift
  norm_num [left8,right8] at l0 l1 l2 l3 u0 u1 u2 u3 ⊢
  norm_num at b0 b1 b2 b3
  linarith only [b0,b1,b2,b3,l0.2,l1.1,l2.1,l3.1,u0.2,u1.2,u2.2,u3.1]

theorem normal8 (h : ∀ r, 46≤r → r≤61 → Port.Good 61 r 8 (P r)) {u v w : ℝ}
    (a0 : affine P 61 56 [left8,right8,cut8_1] u)
    (a1 : affine P 56 52 [left8,right8,cut8_2] v)
    (a2 : affine P 52 46 [left8,right8,cut8_3] w)
    : 2764 ≤ 1050*(411*u+269*v+116*w) := by
  have z := chord8 h
  rw [calc_residual (k:=492) (h:=411) a0 (by decide) (by decide) (by decide) (by decide)] at z
  rw [calc_residual (k:=680) (h:=269) a1 (by decide) (by decide) (by decide) (by decide)] at z
  rw [calc_residual (k:=851) (h:=116) a2 (by decide) (by decide) (by decide) (by decide)] at z
  norm_num at z
  linarith only [z]

theorem no_gap8 (h : ∀ r, 46≤r → r≤61 → Port.Good 61 r 8 (P r)) :
    ¬(affine P 61 56 [left8,right8,cut8_1] 0 ∧
      affine P 56 52 [left8,right8,cut8_2] 0 ∧
      affine P 52 46 [left8,right8,cut8_3] 0) := by
  rintro ⟨a,b,c⟩
  have z := normal8 h a b c
  norm_num at z

end E612.Odd.Chamber.Chord
