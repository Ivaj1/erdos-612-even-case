import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s42 : Stream := keelInput% 42 42 ".lake/keel/42-42.bin"
theorem grid42 : grid 42 = true := by decide +kernel
theorem page42 : pages s42 42 42 = true := by decide +kernel
theorem cap42 : SharpR s42 42 42 := by unfold SharpR; decide +kernel
private theorem u42_7_0 : Slice9R s42 42 42 7 0 1296 := certify9R (by decide +kernel)
private theorem run42_7 : Slice9R s42 42 42 7 0 1296 := u42_7_0
private theorem u42_8_0 : Slice9R s42 42 42 8 0 1296 := certify9R (by decide +kernel)
private theorem run42_8 : Slice9R s42 42 42 8 0 1296 := u42_8_0
private theorem u42_9_0 : Slice9R s42 42 42 9 0 901 := certify9R (by decide +kernel)
private theorem u42_9_1 : Slice9R s42 42 42 9 901 1296 := certify9R (by decide +kernel)
private theorem run42_9 : Slice9R s42 42 42 9 0 1296 := (link9R u42_9_0 u42_9_1)
private theorem u42_10_0 : Slice9R s42 42 42 10 0 26 := certify9R (by decide +kernel)
private theorem u42_10_1 : Slice9R s42 42 42 10 26 57 := certify9R (by decide +kernel)
private theorem u42_10_2 : Slice9R s42 42 42 10 57 91 := certify9R (by decide +kernel)
private theorem u42_10_3 : Slice9R s42 42 42 10 91 127 := certify9R (by decide +kernel)
private theorem u42_10_4 : Slice9R s42 42 42 10 127 685 := certify9R (by decide +kernel)
private theorem u42_10_5 : Slice9R s42 42 42 10 685 1296 := certify9R (by decide +kernel)
private theorem run42_10 : Slice9R s42 42 42 10 0 1296 := (link9R (link9R u42_10_0 (link9R u42_10_1 u42_10_2)) (link9R u42_10_3 (link9R u42_10_4 u42_10_5)))
private theorem u42_11_0 : Slice9R s42 42 42 11 0 21 := certify9R (by decide +kernel)
private theorem u42_11_1 : Slice9R s42 42 42 11 21 26 := certify9R (by decide +kernel)
private theorem u42_11_2 : Slice9R s42 42 42 11 26 55 := certify9R (by decide +kernel)
private theorem u42_11_3 : Slice9R s42 42 42 11 55 60 := certify9R (by decide +kernel)
private theorem u42_11_4 : Slice9R s42 42 42 11 60 91 := certify9R (by decide +kernel)
private theorem u42_11_5 : Slice9R s42 42 42 11 91 124 := certify9R (by decide +kernel)
private theorem u42_11_6 : Slice9R s42 42 42 11 124 191 := certify9R (by decide +kernel)
private theorem u42_11_7 : Slice9R s42 42 42 11 191 648 := certify9R (by decide +kernel)
private theorem u42_11_8 : Slice9R s42 42 42 11 648 1296 := certify9R (by decide +kernel)
private theorem run42_11 : Slice9R s42 42 42 11 0 1296 := (link9R (link9R (link9R u42_11_0 u42_11_1) (link9R u42_11_2 u42_11_3)) (link9R (link9R u42_11_4 u42_11_5) (link9R u42_11_6 (link9R u42_11_7 u42_11_8))))
private theorem u42_12_0 : Slice9R s42 42 42 12 0 18 := certify9R (by decide +kernel)
private theorem u42_12_1 : Slice9R s42 42 42 12 18 22 := certify9R (by decide +kernel)
private theorem u42_12_2 : Slice9R s42 42 42 12 22 51 := certify9R (by decide +kernel)
private theorem u42_12_3 : Slice9R s42 42 42 12 51 55 := certify9R (by decide +kernel)
private theorem u42_12_4 : Slice9R s42 42 42 12 55 86 := certify9R (by decide +kernel)
private theorem u42_12_5 : Slice9R s42 42 42 12 86 90 := certify9R (by decide +kernel)
private theorem u42_12_6 : Slice9R s42 42 42 12 90 122 := certify9R (by decide +kernel)
private theorem u42_12_7 : Slice9R s42 42 42 12 122 156 := certify9R (by decide +kernel)
private theorem u42_12_8 : Slice9R s42 42 42 12 156 469 := certify9R (by decide +kernel)
private theorem u42_12_9 : Slice9R s42 42 42 12 469 650 := certify9R (by decide +kernel)
private theorem u42_12_10 : Slice9R s42 42 42 12 650 1296 := certify9R (by decide +kernel)
private theorem run42_12 : Slice9R s42 42 42 12 0 1296 := (link9R (link9R (link9R u42_12_0 u42_12_1) (link9R u42_12_2 (link9R u42_12_3 u42_12_4))) (link9R (link9R u42_12_5 (link9R u42_12_6 u42_12_7)) (link9R u42_12_8 (link9R u42_12_9 u42_12_10))))
private theorem u42_13_0 : Slice9R s42 42 42 13 0 17 := certify9R (by decide +kernel)
private theorem u42_13_1 : Slice9R s42 42 42 13 17 21 := certify9R (by decide +kernel)
private theorem u42_13_2 : Slice9R s42 42 42 13 21 50 := certify9R (by decide +kernel)
private theorem u42_13_3 : Slice9R s42 42 42 13 50 54 := certify9R (by decide +kernel)
private theorem u42_13_4 : Slice9R s42 42 42 13 54 85 := certify9R (by decide +kernel)
private theorem u42_13_5 : Slice9R s42 42 42 13 85 118 := certify9R (by decide +kernel)
private theorem u42_13_6 : Slice9R s42 42 42 13 118 153 := certify9R (by decide +kernel)
private theorem u42_13_7 : Slice9R s42 42 42 13 153 258 := certify9R (by decide +kernel)
private theorem u42_13_8 : Slice9R s42 42 42 13 258 505 := certify9R (by decide +kernel)
private theorem u42_13_9 : Slice9R s42 42 42 13 505 1296 := certify9R (by decide +kernel)
private theorem run42_13 : Slice9R s42 42 42 13 0 1296 := (link9R (link9R (link9R u42_13_0 u42_13_1) (link9R u42_13_2 (link9R u42_13_3 u42_13_4))) (link9R (link9R u42_13_5 u42_13_6) (link9R u42_13_7 (link9R u42_13_8 u42_13_9))))
private theorem u42_14_0 : Slice9R s42 42 42 14 0 14 := certify9R (by decide +kernel)
private theorem u42_14_1 : Slice9R s42 42 42 14 14 17 := certify9R (by decide +kernel)
private theorem u42_14_2 : Slice9R s42 42 42 14 17 20 := certify9R (by decide +kernel)
private theorem u42_14_3 : Slice9R s42 42 42 14 20 48 := certify9R (by decide +kernel)
private theorem u42_14_4 : Slice9R s42 42 42 14 48 51 := certify9R (by decide +kernel)
private theorem u42_14_5 : Slice9R s42 42 42 14 51 81 := certify9R (by decide +kernel)
private theorem u42_14_6 : Slice9R s42 42 42 14 81 85 := certify9R (by decide +kernel)
private theorem u42_14_7 : Slice9R s42 42 42 14 85 117 := certify9R (by decide +kernel)
private theorem u42_14_8 : Slice9R s42 42 42 14 117 150 := certify9R (by decide +kernel)
private theorem u42_14_9 : Slice9R s42 42 42 14 150 187 := certify9R (by decide +kernel)
private theorem u42_14_10 : Slice9R s42 42 42 14 187 288 := certify9R (by decide +kernel)
private theorem u42_14_11 : Slice9R s42 42 42 14 288 396 := certify9R (by decide +kernel)
private theorem u42_14_12 : Slice9R s42 42 42 14 396 613 := certify9R (by decide +kernel)
private theorem u42_14_13 : Slice9R s42 42 42 14 613 1296 := certify9R (by decide +kernel)
private theorem run42_14 : Slice9R s42 42 42 14 0 1296 := (link9R (link9R (link9R u42_14_0 (link9R u42_14_1 u42_14_2)) (link9R (link9R u42_14_3 u42_14_4) (link9R u42_14_5 u42_14_6))) (link9R (link9R u42_14_7 (link9R u42_14_8 u42_14_9)) (link9R (link9R u42_14_10 u42_14_11) (link9R u42_14_12 u42_14_13))))
private theorem u42_15_0 : Slice9R s42 42 42 15 0 12 := certify9R (by decide +kernel)
private theorem u42_15_1 : Slice9R s42 42 42 15 12 15 := certify9R (by decide +kernel)
private theorem u42_15_2 : Slice9R s42 42 42 15 15 18 := certify9R (by decide +kernel)
private theorem u42_15_3 : Slice9R s42 42 42 15 18 46 := certify9R (by decide +kernel)
private theorem u42_15_4 : Slice9R s42 42 42 15 46 50 := certify9R (by decide +kernel)
private theorem u42_15_5 : Slice9R s42 42 42 15 50 81 := certify9R (by decide +kernel)
private theorem u42_15_6 : Slice9R s42 42 42 15 81 85 := certify9R (by decide +kernel)
private theorem u42_15_7 : Slice9R s42 42 42 15 85 117 := certify9R (by decide +kernel)
private theorem u42_15_8 : Slice9R s42 42 42 15 117 151 := certify9R (by decide +kernel)
private theorem u42_15_9 : Slice9R s42 42 42 15 151 187 := certify9R (by decide +kernel)
private theorem u42_15_10 : Slice9R s42 42 42 15 187 290 := certify9R (by decide +kernel)
private theorem u42_15_11 : Slice9R s42 42 42 15 290 432 := certify9R (by decide +kernel)
private theorem u42_15_12 : Slice9R s42 42 42 15 432 1296 := certify9R (by decide +kernel)
private theorem run42_15 : Slice9R s42 42 42 15 0 1296 := (link9R (link9R (link9R u42_15_0 (link9R u42_15_1 u42_15_2)) (link9R u42_15_3 (link9R u42_15_4 u42_15_5))) (link9R (link9R u42_15_6 (link9R u42_15_7 u42_15_8)) (link9R (link9R u42_15_9 u42_15_10) (link9R u42_15_11 u42_15_12))))
private theorem u42_16_0 : Slice9R s42 42 42 16 0 11 := certify9R (by decide +kernel)
private theorem u42_16_1 : Slice9R s42 42 42 16 11 14 := certify9R (by decide +kernel)
private theorem u42_16_2 : Slice9R s42 42 42 16 14 42 := certify9R (by decide +kernel)
private theorem u42_16_3 : Slice9R s42 42 42 16 42 47 := certify9R (by decide +kernel)
private theorem u42_16_4 : Slice9R s42 42 42 16 47 78 := certify9R (by decide +kernel)
private theorem u42_16_5 : Slice9R s42 42 42 16 78 83 := certify9R (by decide +kernel)
private theorem u42_16_6 : Slice9R s42 42 42 16 83 115 := certify9R (by decide +kernel)
private theorem u42_16_7 : Slice9R s42 42 42 16 115 149 := certify9R (by decide +kernel)
private theorem u42_16_8 : Slice9R s42 42 42 16 149 186 := certify9R (by decide +kernel)
private theorem u42_16_9 : Slice9R s42 42 42 16 186 291 := certify9R (by decide +kernel)
private theorem u42_16_10 : Slice9R s42 42 42 16 291 469 := certify9R (by decide +kernel)
private theorem u42_16_11 : Slice9R s42 42 42 16 469 1296 := certify9R (by decide +kernel)
private theorem run42_16 : Slice9R s42 42 42 16 0 1296 := (link9R (link9R (link9R u42_16_0 (link9R u42_16_1 u42_16_2)) (link9R u42_16_3 (link9R u42_16_4 u42_16_5))) (link9R (link9R u42_16_6 (link9R u42_16_7 u42_16_8)) (link9R u42_16_9 (link9R u42_16_10 u42_16_11))))
private theorem u42_17_0 : Slice9R s42 42 42 17 0 10 := certify9R (by decide +kernel)
private theorem u42_17_1 : Slice9R s42 42 42 17 10 13 := certify9R (by decide +kernel)
private theorem u42_17_2 : Slice9R s42 42 42 17 13 44 := certify9R (by decide +kernel)
private theorem u42_17_3 : Slice9R s42 42 42 17 44 48 := certify9R (by decide +kernel)
private theorem u42_17_4 : Slice9R s42 42 42 17 48 79 := certify9R (by decide +kernel)
private theorem u42_17_5 : Slice9R s42 42 42 17 79 83 := certify9R (by decide +kernel)
private theorem u42_17_6 : Slice9R s42 42 42 17 83 116 := certify9R (by decide +kernel)
private theorem u42_17_7 : Slice9R s42 42 42 17 116 151 := certify9R (by decide +kernel)
private theorem u42_17_8 : Slice9R s42 42 42 17 151 254 := certify9R (by decide +kernel)
private theorem u42_17_9 : Slice9R s42 42 42 17 254 398 := certify9R (by decide +kernel)
private theorem u42_17_10 : Slice9R s42 42 42 17 398 1296 := certify9R (by decide +kernel)
private theorem run42_17 : Slice9R s42 42 42 17 0 1296 := (link9R (link9R (link9R u42_17_0 u42_17_1) (link9R u42_17_2 (link9R u42_17_3 u42_17_4))) (link9R (link9R u42_17_5 (link9R u42_17_6 u42_17_7)) (link9R u42_17_8 (link9R u42_17_9 u42_17_10))))
private theorem u42_18_0 : Slice9R s42 42 42 18 0 10 := certify9R (by decide +kernel)
private theorem u42_18_1 : Slice9R s42 42 42 18 10 13 := certify9R (by decide +kernel)
private theorem u42_18_2 : Slice9R s42 42 42 18 13 44 := certify9R (by decide +kernel)
private theorem u42_18_3 : Slice9R s42 42 42 18 44 48 := certify9R (by decide +kernel)
private theorem u42_18_4 : Slice9R s42 42 42 18 48 80 := certify9R (by decide +kernel)
private theorem u42_18_5 : Slice9R s42 42 42 18 80 113 := certify9R (by decide +kernel)
private theorem u42_18_6 : Slice9R s42 42 42 18 113 149 := certify9R (by decide +kernel)
private theorem u42_18_7 : Slice9R s42 42 42 18 149 254 := certify9R (by decide +kernel)
private theorem u42_18_8 : Slice9R s42 42 42 18 254 1296 := certify9R (by decide +kernel)
private theorem run42_18 : Slice9R s42 42 42 18 0 1296 := (link9R (link9R (link9R u42_18_0 u42_18_1) (link9R u42_18_2 u42_18_3)) (link9R (link9R u42_18_4 u42_18_5) (link9R u42_18_6 (link9R u42_18_7 u42_18_8))))
private theorem u42_19_0 : Slice9R s42 42 42 19 0 10 := certify9R (by decide +kernel)
private theorem u42_19_1 : Slice9R s42 42 42 19 10 41 := certify9R (by decide +kernel)
private theorem u42_19_2 : Slice9R s42 42 42 19 41 46 := certify9R (by decide +kernel)
private theorem u42_19_3 : Slice9R s42 42 42 19 46 78 := certify9R (by decide +kernel)
private theorem u42_19_4 : Slice9R s42 42 42 19 78 112 := certify9R (by decide +kernel)
private theorem u42_19_5 : Slice9R s42 42 42 19 112 180 := certify9R (by decide +kernel)
private theorem u42_19_6 : Slice9R s42 42 42 19 180 324 := certify9R (by decide +kernel)
private theorem u42_19_7 : Slice9R s42 42 42 19 324 1296 := certify9R (by decide +kernel)
private theorem run42_19 : Slice9R s42 42 42 19 0 1296 := (link9R (link9R (link9R u42_19_0 u42_19_1) (link9R u42_19_2 u42_19_3)) (link9R (link9R u42_19_4 u42_19_5) (link9R u42_19_6 u42_19_7)))
private theorem u42_20_0 : Slice9R s42 42 42 20 0 9 := certify9R (by decide +kernel)
private theorem u42_20_1 : Slice9R s42 42 42 20 9 12 := certify9R (by decide +kernel)
private theorem u42_20_2 : Slice9R s42 42 42 20 12 44 := certify9R (by decide +kernel)
private theorem u42_20_3 : Slice9R s42 42 42 20 44 77 := certify9R (by decide +kernel)
private theorem u42_20_4 : Slice9R s42 42 42 20 77 113 := certify9R (by decide +kernel)
private theorem u42_20_5 : Slice9R s42 42 42 20 113 219 := certify9R (by decide +kernel)
private theorem u42_20_6 : Slice9R s42 42 42 20 219 1296 := certify9R (by decide +kernel)
private theorem run42_20 : Slice9R s42 42 42 20 0 1296 := (link9R (link9R u42_20_0 (link9R u42_20_1 u42_20_2)) (link9R (link9R u42_20_3 u42_20_4) (link9R u42_20_5 u42_20_6)))
private theorem u42_21_0 : Slice9R s42 42 42 21 0 9 := certify9R (by decide +kernel)
private theorem u42_21_1 : Slice9R s42 42 42 21 9 41 := certify9R (by decide +kernel)
private theorem u42_21_2 : Slice9R s42 42 42 21 41 74 := certify9R (by decide +kernel)
private theorem u42_21_3 : Slice9R s42 42 42 21 74 112 := certify9R (by decide +kernel)
private theorem u42_21_4 : Slice9R s42 42 42 21 112 288 := certify9R (by decide +kernel)
private theorem u42_21_5 : Slice9R s42 42 42 21 288 1296 := certify9R (by decide +kernel)
private theorem run42_21 : Slice9R s42 42 42 21 0 1296 := (link9R (link9R u42_21_0 (link9R u42_21_1 u42_21_2)) (link9R u42_21_3 (link9R u42_21_4 u42_21_5)))
private theorem u42_22_0 : Slice9R s42 42 42 22 0 9 := certify9R (by decide +kernel)
private theorem u42_22_1 : Slice9R s42 42 42 22 9 42 := certify9R (by decide +kernel)
private theorem u42_22_2 : Slice9R s42 42 42 22 42 77 := certify9R (by decide +kernel)
private theorem u42_22_3 : Slice9R s42 42 42 22 77 182 := certify9R (by decide +kernel)
private theorem u42_22_4 : Slice9R s42 42 42 22 182 1296 := certify9R (by decide +kernel)
private theorem run42_22 : Slice9R s42 42 42 22 0 1296 := (link9R (link9R u42_22_0 u42_22_1) (link9R u42_22_2 (link9R u42_22_3 u42_22_4)))
private theorem u42_23_0 : Slice9R s42 42 42 23 0 9 := certify9R (by decide +kernel)
private theorem u42_23_1 : Slice9R s42 42 42 23 9 43 := certify9R (by decide +kernel)
private theorem u42_23_2 : Slice9R s42 42 42 23 43 180 := certify9R (by decide +kernel)
private theorem u42_23_3 : Slice9R s42 42 42 23 180 1296 := certify9R (by decide +kernel)
private theorem run42_23 : Slice9R s42 42 42 23 0 1296 := (link9R (link9R u42_23_0 u42_23_1) (link9R u42_23_2 u42_23_3))
private theorem u42_24_0 : Slice9R s42 42 42 24 0 37 := certify9R (by decide +kernel)
private theorem u42_24_1 : Slice9R s42 42 42 24 37 110 := certify9R (by decide +kernel)
private theorem u42_24_2 : Slice9R s42 42 42 24 110 1296 := certify9R (by decide +kernel)
private theorem run42_24 : Slice9R s42 42 42 24 0 1296 := (link9R u42_24_0 (link9R u42_24_1 u42_24_2))
private theorem u42_25_0 : Slice9R s42 42 42 25 0 40 := certify9R (by decide +kernel)
private theorem u42_25_1 : Slice9R s42 42 42 25 40 1296 := certify9R (by decide +kernel)
private theorem run42_25 : Slice9R s42 42 42 25 0 1296 := (link9R u42_25_0 u42_25_1)
private theorem u42_26_0 : Slice9R s42 42 42 26 0 74 := certify9R (by decide +kernel)
private theorem u42_26_1 : Slice9R s42 42 42 26 74 1296 := certify9R (by decide +kernel)
private theorem run42_26 : Slice9R s42 42 42 26 0 1296 := (link9R u42_26_0 u42_26_1)
private theorem u42_27_0 : Slice9R s42 42 42 27 0 1296 := certify9R (by decide +kernel)
private theorem run42_27 : Slice9R s42 42 42 27 0 1296 := u42_27_0
private theorem u42_28_0 : Slice9R s42 42 42 28 0 1296 := certify9R (by decide +kernel)
private theorem run42_28 : Slice9R s42 42 42 28 0 1296 := u42_28_0
private theorem u42_29_0 : Slice9R s42 42 42 29 0 1296 := certify9R (by decide +kernel)
private theorem run42_29 : Slice9R s42 42 42 29 0 1296 := u42_29_0
private theorem u42_30_0 : Slice9R s42 42 42 30 0 1296 := certify9R (by decide +kernel)
private theorem run42_30 : Slice9R s42 42 42 30 0 1296 := u42_30_0
private theorem u42_31_0 : Slice9R s42 42 42 31 0 1296 := certify9R (by decide +kernel)
private theorem run42_31 : Slice9R s42 42 42 31 0 1296 := u42_31_0
private theorem u42_32_0 : Slice9R s42 42 42 32 0 1296 := certify9R (by decide +kernel)
private theorem run42_32 : Slice9R s42 42 42 32 0 1296 := u42_32_0
theorem full42 : Full9R s42 42 42 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run42_7
  by_cases e8 : q = 8
  · subst q; exact run42_8
  by_cases e9 : q = 9
  · subst q; exact run42_9
  by_cases e10 : q = 10
  · subst q; exact run42_10
  by_cases e11 : q = 11
  · subst q; exact run42_11
  by_cases e12 : q = 12
  · subst q; exact run42_12
  by_cases e13 : q = 13
  · subst q; exact run42_13
  by_cases e14 : q = 14
  · subst q; exact run42_14
  by_cases e15 : q = 15
  · subst q; exact run42_15
  by_cases e16 : q = 16
  · subst q; exact run42_16
  by_cases e17 : q = 17
  · subst q; exact run42_17
  by_cases e18 : q = 18
  · subst q; exact run42_18
  by_cases e19 : q = 19
  · subst q; exact run42_19
  by_cases e20 : q = 20
  · subst q; exact run42_20
  by_cases e21 : q = 21
  · subst q; exact run42_21
  by_cases e22 : q = 22
  · subst q; exact run42_22
  by_cases e23 : q = 23
  · subst q; exact run42_23
  by_cases e24 : q = 24
  · subst q; exact run42_24
  by_cases e25 : q = 25
  · subst q; exact run42_25
  by_cases e26 : q = 26
  · subst q; exact run42_26
  by_cases e27 : q = 27
  · subst q; exact run42_27
  by_cases e28 : q = 28
  · subst q; exact run42_28
  by_cases e29 : q = 29
  · subst q; exact run42_29
  by_cases e30 : q = 30
  · subst q; exact run42_30
  by_cases e31 : q = 31
  · subst q; exact run42_31
  by_cases e32 : q = 32
  · subst q; exact run42_32
  omega
end E612.Odd.Keel.Low
