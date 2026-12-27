import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s43 : Stream := keelInput% 43 43 ".lake/keel/43-43.bin"
theorem grid43 : grid 43 = true := by decide +kernel
theorem page43 : pages s43 43 43 = true := by decide +kernel
theorem cap43 : SharpR s43 43 43 := by unfold SharpR; decide +kernel
private theorem u43_7_0 : Slice9R s43 43 43 7 0 1296 := certify9R (by decide +kernel)
private theorem run43_7 : Slice9R s43 43 43 7 0 1296 := u43_7_0
private theorem u43_8_0 : Slice9R s43 43 43 8 0 1296 := certify9R (by decide +kernel)
private theorem run43_8 : Slice9R s43 43 43 8 0 1296 := u43_8_0
private theorem u43_9_0 : Slice9R s43 43 43 9 0 97 := certify9R (by decide +kernel)
private theorem u43_9_1 : Slice9R s43 43 43 9 97 1296 := certify9R (by decide +kernel)
private theorem run43_9 : Slice9R s43 43 43 9 0 1296 := (link9R u43_9_0 u43_9_1)
private theorem u43_10_0 : Slice9R s43 43 43 10 0 26 := certify9R (by decide +kernel)
private theorem u43_10_1 : Slice9R s43 43 43 10 26 57 := certify9R (by decide +kernel)
private theorem u43_10_2 : Slice9R s43 43 43 10 57 90 := certify9R (by decide +kernel)
private theorem u43_10_3 : Slice9R s43 43 43 10 90 126 := certify9R (by decide +kernel)
private theorem u43_10_4 : Slice9R s43 43 43 10 126 651 := certify9R (by decide +kernel)
private theorem u43_10_5 : Slice9R s43 43 43 10 651 1008 := certify9R (by decide +kernel)
private theorem u43_10_6 : Slice9R s43 43 43 10 1008 1296 := certify9R (by decide +kernel)
private theorem run43_10 : Slice9R s43 43 43 10 0 1296 := (link9R (link9R u43_10_0 (link9R u43_10_1 u43_10_2)) (link9R (link9R u43_10_3 u43_10_4) (link9R u43_10_5 u43_10_6)))
private theorem u43_11_0 : Slice9R s43 43 43 11 0 21 := certify9R (by decide +kernel)
private theorem u43_11_1 : Slice9R s43 43 43 11 21 26 := certify9R (by decide +kernel)
private theorem u43_11_2 : Slice9R s43 43 43 11 26 54 := certify9R (by decide +kernel)
private theorem u43_11_3 : Slice9R s43 43 43 11 54 59 := certify9R (by decide +kernel)
private theorem u43_11_4 : Slice9R s43 43 43 11 59 90 := certify9R (by decide +kernel)
private theorem u43_11_5 : Slice9R s43 43 43 11 90 123 := certify9R (by decide +kernel)
private theorem u43_11_6 : Slice9R s43 43 43 11 123 158 := certify9R (by decide +kernel)
private theorem u43_11_7 : Slice9R s43 43 43 11 158 579 := certify9R (by decide +kernel)
private theorem u43_11_8 : Slice9R s43 43 43 11 579 865 := certify9R (by decide +kernel)
private theorem u43_11_9 : Slice9R s43 43 43 11 865 1296 := certify9R (by decide +kernel)
private theorem run43_11 : Slice9R s43 43 43 11 0 1296 := (link9R (link9R (link9R u43_11_0 u43_11_1) (link9R u43_11_2 (link9R u43_11_3 u43_11_4))) (link9R (link9R u43_11_5 u43_11_6) (link9R u43_11_7 (link9R u43_11_8 u43_11_9))))
private theorem u43_12_0 : Slice9R s43 43 43 12 0 18 := certify9R (by decide +kernel)
private theorem u43_12_1 : Slice9R s43 43 43 12 18 22 := certify9R (by decide +kernel)
private theorem u43_12_2 : Slice9R s43 43 43 12 22 50 := certify9R (by decide +kernel)
private theorem u43_12_3 : Slice9R s43 43 43 12 50 54 := certify9R (by decide +kernel)
private theorem u43_12_4 : Slice9R s43 43 43 12 54 84 := certify9R (by decide +kernel)
private theorem u43_12_5 : Slice9R s43 43 43 12 84 89 := certify9R (by decide +kernel)
private theorem u43_12_6 : Slice9R s43 43 43 12 89 121 := certify9R (by decide +kernel)
private theorem u43_12_7 : Slice9R s43 43 43 12 121 155 := certify9R (by decide +kernel)
private theorem u43_12_8 : Slice9R s43 43 43 12 155 365 := certify9R (by decide +kernel)
private theorem u43_12_9 : Slice9R s43 43 43 12 365 579 := certify9R (by decide +kernel)
private theorem u43_12_10 : Slice9R s43 43 43 12 579 1296 := certify9R (by decide +kernel)
private theorem run43_12 : Slice9R s43 43 43 12 0 1296 := (link9R (link9R (link9R u43_12_0 u43_12_1) (link9R u43_12_2 (link9R u43_12_3 u43_12_4))) (link9R (link9R u43_12_5 (link9R u43_12_6 u43_12_7)) (link9R u43_12_8 (link9R u43_12_9 u43_12_10))))
private theorem u43_13_0 : Slice9R s43 43 43 13 0 16 := certify9R (by decide +kernel)
private theorem u43_13_1 : Slice9R s43 43 43 13 16 19 := certify9R (by decide +kernel)
private theorem u43_13_2 : Slice9R s43 43 43 13 19 22 := certify9R (by decide +kernel)
private theorem u43_13_3 : Slice9R s43 43 43 13 22 51 := certify9R (by decide +kernel)
private theorem u43_13_4 : Slice9R s43 43 43 13 51 54 := certify9R (by decide +kernel)
private theorem u43_13_5 : Slice9R s43 43 43 13 54 85 := certify9R (by decide +kernel)
private theorem u43_13_6 : Slice9R s43 43 43 13 85 88 := certify9R (by decide +kernel)
private theorem u43_13_7 : Slice9R s43 43 43 13 88 121 := certify9R (by decide +kernel)
private theorem u43_13_8 : Slice9R s43 43 43 13 121 189 := certify9R (by decide +kernel)
private theorem u43_13_9 : Slice9R s43 43 43 13 189 433 := certify9R (by decide +kernel)
private theorem u43_13_10 : Slice9R s43 43 43 13 433 684 := certify9R (by decide +kernel)
private theorem u43_13_11 : Slice9R s43 43 43 13 684 1296 := certify9R (by decide +kernel)
private theorem run43_13 : Slice9R s43 43 43 13 0 1296 := (link9R (link9R (link9R u43_13_0 (link9R u43_13_1 u43_13_2)) (link9R u43_13_3 (link9R u43_13_4 u43_13_5))) (link9R (link9R u43_13_6 (link9R u43_13_7 u43_13_8)) (link9R u43_13_9 (link9R u43_13_10 u43_13_11))))
private theorem u43_14_0 : Slice9R s43 43 43 14 0 14 := certify9R (by decide +kernel)
private theorem u43_14_1 : Slice9R s43 43 43 14 14 17 := certify9R (by decide +kernel)
private theorem u43_14_2 : Slice9R s43 43 43 14 17 20 := certify9R (by decide +kernel)
private theorem u43_14_3 : Slice9R s43 43 43 14 20 48 := certify9R (by decide +kernel)
private theorem u43_14_4 : Slice9R s43 43 43 14 48 51 := certify9R (by decide +kernel)
private theorem u43_14_5 : Slice9R s43 43 43 14 51 81 := certify9R (by decide +kernel)
private theorem u43_14_6 : Slice9R s43 43 43 14 81 85 := certify9R (by decide +kernel)
private theorem u43_14_7 : Slice9R s43 43 43 14 85 117 := certify9R (by decide +kernel)
private theorem u43_14_8 : Slice9R s43 43 43 14 117 150 := certify9R (by decide +kernel)
private theorem u43_14_9 : Slice9R s43 43 43 14 150 186 := certify9R (by decide +kernel)
private theorem u43_14_10 : Slice9R s43 43 43 14 186 257 := certify9R (by decide +kernel)
private theorem u43_14_11 : Slice9R s43 43 43 14 257 363 := certify9R (by decide +kernel)
private theorem u43_14_12 : Slice9R s43 43 43 14 363 541 := certify9R (by decide +kernel)
private theorem u43_14_13 : Slice9R s43 43 43 14 541 1296 := certify9R (by decide +kernel)
private theorem run43_14 : Slice9R s43 43 43 14 0 1296 := (link9R (link9R (link9R u43_14_0 (link9R u43_14_1 u43_14_2)) (link9R (link9R u43_14_3 u43_14_4) (link9R u43_14_5 u43_14_6))) (link9R (link9R u43_14_7 (link9R u43_14_8 u43_14_9)) (link9R (link9R u43_14_10 u43_14_11) (link9R u43_14_12 u43_14_13))))
private theorem u43_15_0 : Slice9R s43 43 43 15 0 12 := certify9R (by decide +kernel)
private theorem u43_15_1 : Slice9R s43 43 43 15 12 15 := certify9R (by decide +kernel)
private theorem u43_15_2 : Slice9R s43 43 43 15 15 18 := certify9R (by decide +kernel)
private theorem u43_15_3 : Slice9R s43 43 43 15 18 46 := certify9R (by decide +kernel)
private theorem u43_15_4 : Slice9R s43 43 43 15 46 49 := certify9R (by decide +kernel)
private theorem u43_15_5 : Slice9R s43 43 43 15 49 79 := certify9R (by decide +kernel)
private theorem u43_15_6 : Slice9R s43 43 43 15 79 84 := certify9R (by decide +kernel)
private theorem u43_15_7 : Slice9R s43 43 43 15 84 116 := certify9R (by decide +kernel)
private theorem u43_15_8 : Slice9R s43 43 43 15 116 148 := certify9R (by decide +kernel)
private theorem u43_15_9 : Slice9R s43 43 43 15 148 185 := certify9R (by decide +kernel)
private theorem u43_15_10 : Slice9R s43 43 43 15 185 257 := certify9R (by decide +kernel)
private theorem u43_15_11 : Slice9R s43 43 43 15 257 397 := certify9R (by decide +kernel)
private theorem u43_15_12 : Slice9R s43 43 43 15 397 1296 := certify9R (by decide +kernel)
private theorem run43_15 : Slice9R s43 43 43 15 0 1296 := (link9R (link9R (link9R u43_15_0 (link9R u43_15_1 u43_15_2)) (link9R u43_15_3 (link9R u43_15_4 u43_15_5))) (link9R (link9R u43_15_6 (link9R u43_15_7 u43_15_8)) (link9R (link9R u43_15_9 u43_15_10) (link9R u43_15_11 u43_15_12))))
private theorem u43_16_0 : Slice9R s43 43 43 16 0 11 := certify9R (by decide +kernel)
private theorem u43_16_1 : Slice9R s43 43 43 16 11 14 := certify9R (by decide +kernel)
private theorem u43_16_2 : Slice9R s43 43 43 16 14 42 := certify9R (by decide +kernel)
private theorem u43_16_3 : Slice9R s43 43 43 16 42 47 := certify9R (by decide +kernel)
private theorem u43_16_4 : Slice9R s43 43 43 16 47 78 := certify9R (by decide +kernel)
private theorem u43_16_5 : Slice9R s43 43 43 16 78 83 := certify9R (by decide +kernel)
private theorem u43_16_6 : Slice9R s43 43 43 16 83 115 := certify9R (by decide +kernel)
private theorem u43_16_7 : Slice9R s43 43 43 16 115 148 := certify9R (by decide +kernel)
private theorem u43_16_8 : Slice9R s43 43 43 16 148 185 := certify9R (by decide +kernel)
private theorem u43_16_9 : Slice9R s43 43 43 16 185 288 := certify9R (by decide +kernel)
private theorem u43_16_10 : Slice9R s43 43 43 16 288 432 := certify9R (by decide +kernel)
private theorem u43_16_11 : Slice9R s43 43 43 16 432 1296 := certify9R (by decide +kernel)
private theorem run43_16 : Slice9R s43 43 43 16 0 1296 := (link9R (link9R (link9R u43_16_0 (link9R u43_16_1 u43_16_2)) (link9R u43_16_3 (link9R u43_16_4 u43_16_5))) (link9R (link9R u43_16_6 (link9R u43_16_7 u43_16_8)) (link9R u43_16_9 (link9R u43_16_10 u43_16_11))))
private theorem u43_17_0 : Slice9R s43 43 43 17 0 10 := certify9R (by decide +kernel)
private theorem u43_17_1 : Slice9R s43 43 43 17 10 13 := certify9R (by decide +kernel)
private theorem u43_17_2 : Slice9R s43 43 43 17 13 43 := certify9R (by decide +kernel)
private theorem u43_17_3 : Slice9R s43 43 43 17 43 47 := certify9R (by decide +kernel)
private theorem u43_17_4 : Slice9R s43 43 43 17 47 77 := certify9R (by decide +kernel)
private theorem u43_17_5 : Slice9R s43 43 43 17 77 82 := certify9R (by decide +kernel)
private theorem u43_17_6 : Slice9R s43 43 43 17 82 115 := certify9R (by decide +kernel)
private theorem u43_17_7 : Slice9R s43 43 43 17 115 150 := certify9R (by decide +kernel)
private theorem u43_17_8 : Slice9R s43 43 43 17 150 220 := certify9R (by decide +kernel)
private theorem u43_17_9 : Slice9R s43 43 43 17 220 361 := certify9R (by decide +kernel)
private theorem u43_17_10 : Slice9R s43 43 43 17 361 1296 := certify9R (by decide +kernel)
private theorem run43_17 : Slice9R s43 43 43 17 0 1296 := (link9R (link9R (link9R u43_17_0 u43_17_1) (link9R u43_17_2 (link9R u43_17_3 u43_17_4))) (link9R (link9R u43_17_5 (link9R u43_17_6 u43_17_7)) (link9R u43_17_8 (link9R u43_17_9 u43_17_10))))
private theorem u43_18_0 : Slice9R s43 43 43 18 0 10 := certify9R (by decide +kernel)
private theorem u43_18_1 : Slice9R s43 43 43 18 10 13 := certify9R (by decide +kernel)
private theorem u43_18_2 : Slice9R s43 43 43 18 13 44 := certify9R (by decide +kernel)
private theorem u43_18_3 : Slice9R s43 43 43 18 44 48 := certify9R (by decide +kernel)
private theorem u43_18_4 : Slice9R s43 43 43 18 48 80 := certify9R (by decide +kernel)
private theorem u43_18_5 : Slice9R s43 43 43 18 80 113 := certify9R (by decide +kernel)
private theorem u43_18_6 : Slice9R s43 43 43 18 113 149 := certify9R (by decide +kernel)
private theorem u43_18_7 : Slice9R s43 43 43 18 149 253 := certify9R (by decide +kernel)
private theorem u43_18_8 : Slice9R s43 43 43 18 253 1296 := certify9R (by decide +kernel)
private theorem run43_18 : Slice9R s43 43 43 18 0 1296 := (link9R (link9R (link9R u43_18_0 u43_18_1) (link9R u43_18_2 u43_18_3)) (link9R (link9R u43_18_4 u43_18_5) (link9R u43_18_6 (link9R u43_18_7 u43_18_8))))
private theorem u43_19_0 : Slice9R s43 43 43 19 0 9 := certify9R (by decide +kernel)
private theorem u43_19_1 : Slice9R s43 43 43 19 9 12 := certify9R (by decide +kernel)
private theorem u43_19_2 : Slice9R s43 43 43 19 12 44 := certify9R (by decide +kernel)
private theorem u43_19_3 : Slice9R s43 43 43 19 44 72 := certify9R (by decide +kernel)
private theorem u43_19_4 : Slice9R s43 43 43 19 72 81 := certify9R (by decide +kernel)
private theorem u43_19_5 : Slice9R s43 43 43 19 81 144 := certify9R (by decide +kernel)
private theorem u43_19_6 : Slice9R s43 43 43 19 144 219 := certify9R (by decide +kernel)
private theorem u43_19_7 : Slice9R s43 43 43 19 219 1296 := certify9R (by decide +kernel)
private theorem run43_19 : Slice9R s43 43 43 19 0 1296 := (link9R (link9R (link9R u43_19_0 u43_19_1) (link9R u43_19_2 u43_19_3)) (link9R (link9R u43_19_4 u43_19_5) (link9R u43_19_6 u43_19_7)))
private theorem u43_20_0 : Slice9R s43 43 43 20 0 9 := certify9R (by decide +kernel)
private theorem u43_20_1 : Slice9R s43 43 43 20 9 12 := certify9R (by decide +kernel)
private theorem u43_20_2 : Slice9R s43 43 43 20 12 44 := certify9R (by decide +kernel)
private theorem u43_20_3 : Slice9R s43 43 43 20 44 77 := certify9R (by decide +kernel)
private theorem u43_20_4 : Slice9R s43 43 43 20 77 113 := certify9R (by decide +kernel)
private theorem u43_20_5 : Slice9R s43 43 43 20 113 218 := certify9R (by decide +kernel)
private theorem u43_20_6 : Slice9R s43 43 43 20 218 1296 := certify9R (by decide +kernel)
private theorem run43_20 : Slice9R s43 43 43 20 0 1296 := (link9R (link9R u43_20_0 (link9R u43_20_1 u43_20_2)) (link9R (link9R u43_20_3 u43_20_4) (link9R u43_20_5 u43_20_6)))
private theorem u43_21_0 : Slice9R s43 43 43 21 0 9 := certify9R (by decide +kernel)
private theorem u43_21_1 : Slice9R s43 43 43 21 9 40 := certify9R (by decide +kernel)
private theorem u43_21_2 : Slice9R s43 43 43 21 40 45 := certify9R (by decide +kernel)
private theorem u43_21_3 : Slice9R s43 43 43 21 45 79 := certify9R (by decide +kernel)
private theorem u43_21_4 : Slice9R s43 43 43 21 79 183 := certify9R (by decide +kernel)
private theorem u43_21_5 : Slice9R s43 43 43 21 183 1296 := certify9R (by decide +kernel)
private theorem run43_21 : Slice9R s43 43 43 21 0 1296 := (link9R (link9R u43_21_0 (link9R u43_21_1 u43_21_2)) (link9R u43_21_3 (link9R u43_21_4 u43_21_5)))
private theorem u43_22_0 : Slice9R s43 43 43 22 0 9 := certify9R (by decide +kernel)
private theorem u43_22_1 : Slice9R s43 43 43 22 9 42 := certify9R (by decide +kernel)
private theorem u43_22_2 : Slice9R s43 43 43 22 42 77 := certify9R (by decide +kernel)
private theorem u43_22_3 : Slice9R s43 43 43 22 77 182 := certify9R (by decide +kernel)
private theorem u43_22_4 : Slice9R s43 43 43 22 182 1296 := certify9R (by decide +kernel)
private theorem run43_22 : Slice9R s43 43 43 22 0 1296 := (link9R (link9R u43_22_0 u43_22_1) (link9R u43_22_2 (link9R u43_22_3 u43_22_4)))
private theorem u43_23_0 : Slice9R s43 43 43 23 0 9 := certify9R (by decide +kernel)
private theorem u43_23_1 : Slice9R s43 43 43 23 9 43 := certify9R (by decide +kernel)
private theorem u43_23_2 : Slice9R s43 43 43 23 43 146 := certify9R (by decide +kernel)
private theorem u43_23_3 : Slice9R s43 43 43 23 146 1296 := certify9R (by decide +kernel)
private theorem run43_23 : Slice9R s43 43 43 23 0 1296 := (link9R (link9R u43_23_0 u43_23_1) (link9R u43_23_2 u43_23_3))
private theorem u43_24_0 : Slice9R s43 43 43 24 0 8 := certify9R (by decide +kernel)
private theorem u43_24_1 : Slice9R s43 43 43 24 8 75 := certify9R (by decide +kernel)
private theorem u43_24_2 : Slice9R s43 43 43 24 75 1296 := certify9R (by decide +kernel)
private theorem run43_24 : Slice9R s43 43 43 24 0 1296 := (link9R u43_24_0 (link9R u43_24_1 u43_24_2))
private theorem u43_25_0 : Slice9R s43 43 43 25 0 40 := certify9R (by decide +kernel)
private theorem u43_25_1 : Slice9R s43 43 43 25 40 1296 := certify9R (by decide +kernel)
private theorem run43_25 : Slice9R s43 43 43 25 0 1296 := (link9R u43_25_0 u43_25_1)
private theorem u43_26_0 : Slice9R s43 43 43 26 0 74 := certify9R (by decide +kernel)
private theorem u43_26_1 : Slice9R s43 43 43 26 74 1296 := certify9R (by decide +kernel)
private theorem run43_26 : Slice9R s43 43 43 26 0 1296 := (link9R u43_26_0 u43_26_1)
private theorem u43_27_0 : Slice9R s43 43 43 27 0 1296 := certify9R (by decide +kernel)
private theorem run43_27 : Slice9R s43 43 43 27 0 1296 := u43_27_0
private theorem u43_28_0 : Slice9R s43 43 43 28 0 1296 := certify9R (by decide +kernel)
private theorem run43_28 : Slice9R s43 43 43 28 0 1296 := u43_28_0
private theorem u43_29_0 : Slice9R s43 43 43 29 0 1296 := certify9R (by decide +kernel)
private theorem run43_29 : Slice9R s43 43 43 29 0 1296 := u43_29_0
private theorem u43_30_0 : Slice9R s43 43 43 30 0 1296 := certify9R (by decide +kernel)
private theorem run43_30 : Slice9R s43 43 43 30 0 1296 := u43_30_0
private theorem u43_31_0 : Slice9R s43 43 43 31 0 1296 := certify9R (by decide +kernel)
private theorem run43_31 : Slice9R s43 43 43 31 0 1296 := u43_31_0
private theorem u43_32_0 : Slice9R s43 43 43 32 0 1296 := certify9R (by decide +kernel)
private theorem run43_32 : Slice9R s43 43 43 32 0 1296 := u43_32_0
theorem full43 : Full9R s43 43 43 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run43_7
  by_cases e8 : q = 8
  · subst q; exact run43_8
  by_cases e9 : q = 9
  · subst q; exact run43_9
  by_cases e10 : q = 10
  · subst q; exact run43_10
  by_cases e11 : q = 11
  · subst q; exact run43_11
  by_cases e12 : q = 12
  · subst q; exact run43_12
  by_cases e13 : q = 13
  · subst q; exact run43_13
  by_cases e14 : q = 14
  · subst q; exact run43_14
  by_cases e15 : q = 15
  · subst q; exact run43_15
  by_cases e16 : q = 16
  · subst q; exact run43_16
  by_cases e17 : q = 17
  · subst q; exact run43_17
  by_cases e18 : q = 18
  · subst q; exact run43_18
  by_cases e19 : q = 19
  · subst q; exact run43_19
  by_cases e20 : q = 20
  · subst q; exact run43_20
  by_cases e21 : q = 21
  · subst q; exact run43_21
  by_cases e22 : q = 22
  · subst q; exact run43_22
  by_cases e23 : q = 23
  · subst q; exact run43_23
  by_cases e24 : q = 24
  · subst q; exact run43_24
  by_cases e25 : q = 25
  · subst q; exact run43_25
  by_cases e26 : q = 26
  · subst q; exact run43_26
  by_cases e27 : q = 27
  · subst q; exact run43_27
  by_cases e28 : q = 28
  · subst q; exact run43_28
  by_cases e29 : q = 29
  · subst q; exact run43_29
  by_cases e30 : q = 30
  · subst q; exact run43_30
  by_cases e31 : q = 31
  · subst q; exact run43_31
  by_cases e32 : q = 32
  · subst q; exact run43_32
  omega
end E612.Odd.Keel.Low
