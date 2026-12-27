import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s45 : Stream := keelInput% 45 45 ".lake/keel/45-45.bin"
theorem grid45 : grid 45 = true := by decide +kernel
theorem page45 : pages s45 45 45 = true := by decide +kernel
theorem cap45 : SharpR s45 45 45 := by unfold SharpR; decide +kernel
private theorem u45_7_0 : Slice9R s45 45 45 7 0 1296 := certify9R (by decide +kernel)
private theorem run45_7 : Slice9R s45 45 45 7 0 1296 := u45_7_0
private theorem u45_8_0 : Slice9R s45 45 45 8 0 1296 := certify9R (by decide +kernel)
private theorem run45_8 : Slice9R s45 45 45 8 0 1296 := u45_8_0
private theorem u45_9_0 : Slice9R s45 45 45 9 0 96 := certify9R (by decide +kernel)
private theorem u45_9_1 : Slice9R s45 45 45 9 96 1296 := certify9R (by decide +kernel)
private theorem run45_9 : Slice9R s45 45 45 9 0 1296 := (link9R u45_9_0 u45_9_1)
private theorem u45_10_0 : Slice9R s45 45 45 10 0 26 := certify9R (by decide +kernel)
private theorem u45_10_1 : Slice9R s45 45 45 10 26 57 := certify9R (by decide +kernel)
private theorem u45_10_2 : Slice9R s45 45 45 10 57 90 := certify9R (by decide +kernel)
private theorem u45_10_3 : Slice9R s45 45 45 10 90 126 := certify9R (by decide +kernel)
private theorem u45_10_4 : Slice9R s45 45 45 10 126 650 := certify9R (by decide +kernel)
private theorem u45_10_5 : Slice9R s45 45 45 10 650 972 := certify9R (by decide +kernel)
private theorem u45_10_6 : Slice9R s45 45 45 10 972 1296 := certify9R (by decide +kernel)
private theorem run45_10 : Slice9R s45 45 45 10 0 1296 := (link9R (link9R u45_10_0 (link9R u45_10_1 u45_10_2)) (link9R (link9R u45_10_3 u45_10_4) (link9R u45_10_5 u45_10_6)))
private theorem u45_11_0 : Slice9R s45 45 45 11 0 21 := certify9R (by decide +kernel)
private theorem u45_11_1 : Slice9R s45 45 45 11 21 26 := certify9R (by decide +kernel)
private theorem u45_11_2 : Slice9R s45 45 45 11 26 54 := certify9R (by decide +kernel)
private theorem u45_11_3 : Slice9R s45 45 45 11 54 59 := certify9R (by decide +kernel)
private theorem u45_11_4 : Slice9R s45 45 45 11 59 89 := certify9R (by decide +kernel)
private theorem u45_11_5 : Slice9R s45 45 45 11 89 121 := certify9R (by decide +kernel)
private theorem u45_11_6 : Slice9R s45 45 45 11 121 156 := certify9R (by decide +kernel)
private theorem u45_11_7 : Slice9R s45 45 45 11 156 543 := certify9R (by decide +kernel)
private theorem u45_11_8 : Slice9R s45 45 45 11 543 757 := certify9R (by decide +kernel)
private theorem u45_11_9 : Slice9R s45 45 45 11 757 1296 := certify9R (by decide +kernel)
private theorem run45_11 : Slice9R s45 45 45 11 0 1296 := (link9R (link9R (link9R u45_11_0 u45_11_1) (link9R u45_11_2 (link9R u45_11_3 u45_11_4))) (link9R (link9R u45_11_5 u45_11_6) (link9R u45_11_7 (link9R u45_11_8 u45_11_9))))
private theorem u45_12_0 : Slice9R s45 45 45 12 0 18 := certify9R (by decide +kernel)
private theorem u45_12_1 : Slice9R s45 45 45 12 18 22 := certify9R (by decide +kernel)
private theorem u45_12_2 : Slice9R s45 45 45 12 22 50 := certify9R (by decide +kernel)
private theorem u45_12_3 : Slice9R s45 45 45 12 50 54 := certify9R (by decide +kernel)
private theorem u45_12_4 : Slice9R s45 45 45 12 54 84 := certify9R (by decide +kernel)
private theorem u45_12_5 : Slice9R s45 45 45 12 84 88 := certify9R (by decide +kernel)
private theorem u45_12_6 : Slice9R s45 45 45 12 88 119 := certify9R (by decide +kernel)
private theorem u45_12_7 : Slice9R s45 45 45 12 119 124 := certify9R (by decide +kernel)
private theorem u45_12_8 : Slice9R s45 45 45 12 124 189 := certify9R (by decide +kernel)
private theorem u45_12_9 : Slice9R s45 45 45 12 189 506 := certify9R (by decide +kernel)
private theorem u45_12_10 : Slice9R s45 45 45 12 506 757 := certify9R (by decide +kernel)
private theorem u45_12_11 : Slice9R s45 45 45 12 757 1296 := certify9R (by decide +kernel)
private theorem run45_12 : Slice9R s45 45 45 12 0 1296 := (link9R (link9R (link9R u45_12_0 (link9R u45_12_1 u45_12_2)) (link9R u45_12_3 (link9R u45_12_4 u45_12_5))) (link9R (link9R u45_12_6 (link9R u45_12_7 u45_12_8)) (link9R u45_12_9 (link9R u45_12_10 u45_12_11))))
private theorem u45_13_0 : Slice9R s45 45 45 13 0 16 := certify9R (by decide +kernel)
private theorem u45_13_1 : Slice9R s45 45 45 13 16 19 := certify9R (by decide +kernel)
private theorem u45_13_2 : Slice9R s45 45 45 13 19 22 := certify9R (by decide +kernel)
private theorem u45_13_3 : Slice9R s45 45 45 13 22 50 := certify9R (by decide +kernel)
private theorem u45_13_4 : Slice9R s45 45 45 13 50 53 := certify9R (by decide +kernel)
private theorem u45_13_5 : Slice9R s45 45 45 13 53 83 := certify9R (by decide +kernel)
private theorem u45_13_6 : Slice9R s45 45 45 13 83 87 := certify9R (by decide +kernel)
private theorem u45_13_7 : Slice9R s45 45 45 13 87 120 := certify9R (by decide +kernel)
private theorem u45_13_8 : Slice9R s45 45 45 13 120 155 := certify9R (by decide +kernel)
private theorem u45_13_9 : Slice9R s45 45 45 13 155 329 := certify9R (by decide +kernel)
private theorem u45_13_10 : Slice9R s45 45 45 13 329 540 := certify9R (by decide +kernel)
private theorem u45_13_11 : Slice9R s45 45 45 13 540 1296 := certify9R (by decide +kernel)
private theorem run45_13 : Slice9R s45 45 45 13 0 1296 := (link9R (link9R (link9R u45_13_0 (link9R u45_13_1 u45_13_2)) (link9R u45_13_3 (link9R u45_13_4 u45_13_5))) (link9R (link9R u45_13_6 (link9R u45_13_7 u45_13_8)) (link9R u45_13_9 (link9R u45_13_10 u45_13_11))))
private theorem u45_14_0 : Slice9R s45 45 45 14 0 13 := certify9R (by decide +kernel)
private theorem u45_14_1 : Slice9R s45 45 45 14 13 16 := certify9R (by decide +kernel)
private theorem u45_14_2 : Slice9R s45 45 45 14 16 19 := certify9R (by decide +kernel)
private theorem u45_14_3 : Slice9R s45 45 45 14 19 47 := certify9R (by decide +kernel)
private theorem u45_14_4 : Slice9R s45 45 45 14 47 50 := certify9R (by decide +kernel)
private theorem u45_14_5 : Slice9R s45 45 45 14 50 53 := certify9R (by decide +kernel)
private theorem u45_14_6 : Slice9R s45 45 45 14 53 83 := certify9R (by decide +kernel)
private theorem u45_14_7 : Slice9R s45 45 45 14 83 86 := certify9R (by decide +kernel)
private theorem u45_14_8 : Slice9R s45 45 45 14 86 118 := certify9R (by decide +kernel)
private theorem u45_14_9 : Slice9R s45 45 45 14 118 151 := certify9R (by decide +kernel)
private theorem u45_14_10 : Slice9R s45 45 45 14 151 187 := certify9R (by decide +kernel)
private theorem u45_14_11 : Slice9R s45 45 45 14 187 257 := certify9R (by decide +kernel)
private theorem u45_14_12 : Slice9R s45 45 45 14 257 363 := certify9R (by decide +kernel)
private theorem u45_14_13 : Slice9R s45 45 45 14 363 541 := certify9R (by decide +kernel)
private theorem u45_14_14 : Slice9R s45 45 45 14 541 1296 := certify9R (by decide +kernel)
private theorem run45_14 : Slice9R s45 45 45 14 0 1296 := (link9R (link9R (link9R u45_14_0 (link9R u45_14_1 u45_14_2)) (link9R (link9R u45_14_3 u45_14_4) (link9R u45_14_5 u45_14_6))) (link9R (link9R (link9R u45_14_7 u45_14_8) (link9R u45_14_9 u45_14_10)) (link9R (link9R u45_14_11 u45_14_12) (link9R u45_14_13 u45_14_14))))
private theorem u45_15_0 : Slice9R s45 45 45 15 0 12 := certify9R (by decide +kernel)
private theorem u45_15_1 : Slice9R s45 45 45 15 12 15 := certify9R (by decide +kernel)
private theorem u45_15_2 : Slice9R s45 45 45 15 15 18 := certify9R (by decide +kernel)
private theorem u45_15_3 : Slice9R s45 45 45 15 18 46 := certify9R (by decide +kernel)
private theorem u45_15_4 : Slice9R s45 45 45 15 46 49 := certify9R (by decide +kernel)
private theorem u45_15_5 : Slice9R s45 45 45 15 49 78 := certify9R (by decide +kernel)
private theorem u45_15_6 : Slice9R s45 45 45 15 78 83 := certify9R (by decide +kernel)
private theorem u45_15_7 : Slice9R s45 45 45 15 83 114 := certify9R (by decide +kernel)
private theorem u45_15_8 : Slice9R s45 45 45 15 114 119 := certify9R (by decide +kernel)
private theorem u45_15_9 : Slice9R s45 45 45 15 119 153 := certify9R (by decide +kernel)
private theorem u45_15_10 : Slice9R s45 45 45 15 153 220 := certify9R (by decide +kernel)
private theorem u45_15_11 : Slice9R s45 45 45 15 220 324 := certify9R (by decide +kernel)
private theorem u45_15_12 : Slice9R s45 45 45 15 324 468 := certify9R (by decide +kernel)
private theorem u45_15_13 : Slice9R s45 45 45 15 468 1296 := certify9R (by decide +kernel)
private theorem run45_15 : Slice9R s45 45 45 15 0 1296 := (link9R (link9R (link9R u45_15_0 (link9R u45_15_1 u45_15_2)) (link9R (link9R u45_15_3 u45_15_4) (link9R u45_15_5 u45_15_6))) (link9R (link9R u45_15_7 (link9R u45_15_8 u45_15_9)) (link9R (link9R u45_15_10 u45_15_11) (link9R u45_15_12 u45_15_13))))
private theorem u45_16_0 : Slice9R s45 45 45 16 0 11 := certify9R (by decide +kernel)
private theorem u45_16_1 : Slice9R s45 45 45 16 11 14 := certify9R (by decide +kernel)
private theorem u45_16_2 : Slice9R s45 45 45 16 14 41 := certify9R (by decide +kernel)
private theorem u45_16_3 : Slice9R s45 45 45 16 41 47 := certify9R (by decide +kernel)
private theorem u45_16_4 : Slice9R s45 45 45 16 47 77 := certify9R (by decide +kernel)
private theorem u45_16_5 : Slice9R s45 45 45 16 77 82 := certify9R (by decide +kernel)
private theorem u45_16_6 : Slice9R s45 45 45 16 82 113 := certify9R (by decide +kernel)
private theorem u45_16_7 : Slice9R s45 45 45 16 113 118 := certify9R (by decide +kernel)
private theorem u45_16_8 : Slice9R s45 45 45 16 118 152 := certify9R (by decide +kernel)
private theorem u45_16_9 : Slice9R s45 45 45 16 152 220 := certify9R (by decide +kernel)
private theorem u45_16_10 : Slice9R s45 45 45 16 220 325 := certify9R (by decide +kernel)
private theorem u45_16_11 : Slice9R s45 45 45 16 325 1296 := certify9R (by decide +kernel)
private theorem run45_16 : Slice9R s45 45 45 16 0 1296 := (link9R (link9R (link9R u45_16_0 (link9R u45_16_1 u45_16_2)) (link9R u45_16_3 (link9R u45_16_4 u45_16_5))) (link9R (link9R u45_16_6 (link9R u45_16_7 u45_16_8)) (link9R u45_16_9 (link9R u45_16_10 u45_16_11))))
private theorem u45_17_0 : Slice9R s45 45 45 17 0 10 := certify9R (by decide +kernel)
private theorem u45_17_1 : Slice9R s45 45 45 17 10 13 := certify9R (by decide +kernel)
private theorem u45_17_2 : Slice9R s45 45 45 17 13 43 := certify9R (by decide +kernel)
private theorem u45_17_3 : Slice9R s45 45 45 17 43 47 := certify9R (by decide +kernel)
private theorem u45_17_4 : Slice9R s45 45 45 17 47 76 := certify9R (by decide +kernel)
private theorem u45_17_5 : Slice9R s45 45 45 17 76 82 := certify9R (by decide +kernel)
private theorem u45_17_6 : Slice9R s45 45 45 17 82 114 := certify9R (by decide +kernel)
private theorem u45_17_7 : Slice9R s45 45 45 17 114 148 := certify9R (by decide +kernel)
private theorem u45_17_8 : Slice9R s45 45 45 17 148 185 := certify9R (by decide +kernel)
private theorem u45_17_9 : Slice9R s45 45 45 17 185 291 := certify9R (by decide +kernel)
private theorem u45_17_10 : Slice9R s45 45 45 17 291 1296 := certify9R (by decide +kernel)
private theorem run45_17 : Slice9R s45 45 45 17 0 1296 := (link9R (link9R (link9R u45_17_0 u45_17_1) (link9R u45_17_2 (link9R u45_17_3 u45_17_4))) (link9R (link9R u45_17_5 (link9R u45_17_6 u45_17_7)) (link9R u45_17_8 (link9R u45_17_9 u45_17_10))))
private theorem u45_18_0 : Slice9R s45 45 45 18 0 10 := certify9R (by decide +kernel)
private theorem u45_18_1 : Slice9R s45 45 45 18 10 13 := certify9R (by decide +kernel)
private theorem u45_18_2 : Slice9R s45 45 45 18 13 44 := certify9R (by decide +kernel)
private theorem u45_18_3 : Slice9R s45 45 45 18 44 47 := certify9R (by decide +kernel)
private theorem u45_18_4 : Slice9R s45 45 45 18 47 78 := certify9R (by decide +kernel)
private theorem u45_18_5 : Slice9R s45 45 45 18 78 82 := certify9R (by decide +kernel)
private theorem u45_18_6 : Slice9R s45 45 45 18 82 115 := certify9R (by decide +kernel)
private theorem u45_18_7 : Slice9R s45 45 45 18 115 150 := certify9R (by decide +kernel)
private theorem u45_18_8 : Slice9R s45 45 45 18 150 255 := certify9R (by decide +kernel)
private theorem u45_18_9 : Slice9R s45 45 45 18 255 1296 := certify9R (by decide +kernel)
private theorem run45_18 : Slice9R s45 45 45 18 0 1296 := (link9R (link9R (link9R u45_18_0 u45_18_1) (link9R u45_18_2 (link9R u45_18_3 u45_18_4))) (link9R (link9R u45_18_5 u45_18_6) (link9R u45_18_7 (link9R u45_18_8 u45_18_9))))
private theorem u45_19_0 : Slice9R s45 45 45 19 0 9 := certify9R (by decide +kernel)
private theorem u45_19_1 : Slice9R s45 45 45 19 9 12 := certify9R (by decide +kernel)
private theorem u45_19_2 : Slice9R s45 45 45 19 12 44 := certify9R (by decide +kernel)
private theorem u45_19_3 : Slice9R s45 45 45 19 44 47 := certify9R (by decide +kernel)
private theorem u45_19_4 : Slice9R s45 45 45 19 47 79 := certify9R (by decide +kernel)
private theorem u45_19_5 : Slice9R s45 45 45 19 79 113 := certify9R (by decide +kernel)
private theorem u45_19_6 : Slice9R s45 45 45 19 113 181 := certify9R (by decide +kernel)
private theorem u45_19_7 : Slice9R s45 45 45 19 181 325 := certify9R (by decide +kernel)
private theorem u45_19_8 : Slice9R s45 45 45 19 325 1296 := certify9R (by decide +kernel)
private theorem run45_19 : Slice9R s45 45 45 19 0 1296 := (link9R (link9R (link9R u45_19_0 u45_19_1) (link9R u45_19_2 u45_19_3)) (link9R (link9R u45_19_4 u45_19_5) (link9R u45_19_6 (link9R u45_19_7 u45_19_8))))
private theorem u45_20_0 : Slice9R s45 45 45 20 0 9 := certify9R (by decide +kernel)
private theorem u45_20_1 : Slice9R s45 45 45 20 9 12 := certify9R (by decide +kernel)
private theorem u45_20_2 : Slice9R s45 45 45 20 12 44 := certify9R (by decide +kernel)
private theorem u45_20_3 : Slice9R s45 45 45 20 44 76 := certify9R (by decide +kernel)
private theorem u45_20_4 : Slice9R s45 45 45 20 76 111 := certify9R (by decide +kernel)
private theorem u45_20_5 : Slice9R s45 45 45 20 111 183 := certify9R (by decide +kernel)
private theorem u45_20_6 : Slice9R s45 45 45 20 183 1296 := certify9R (by decide +kernel)
private theorem run45_20 : Slice9R s45 45 45 20 0 1296 := (link9R (link9R u45_20_0 (link9R u45_20_1 u45_20_2)) (link9R (link9R u45_20_3 u45_20_4) (link9R u45_20_5 u45_20_6)))
private theorem u45_21_0 : Slice9R s45 45 45 21 0 9 := certify9R (by decide +kernel)
private theorem u45_21_1 : Slice9R s45 45 45 21 9 40 := certify9R (by decide +kernel)
private theorem u45_21_2 : Slice9R s45 45 45 21 40 45 := certify9R (by decide +kernel)
private theorem u45_21_3 : Slice9R s45 45 45 21 45 79 := certify9R (by decide +kernel)
private theorem u45_21_4 : Slice9R s45 45 45 21 79 182 := certify9R (by decide +kernel)
private theorem u45_21_5 : Slice9R s45 45 45 21 182 1296 := certify9R (by decide +kernel)
private theorem run45_21 : Slice9R s45 45 45 21 0 1296 := (link9R (link9R u45_21_0 (link9R u45_21_1 u45_21_2)) (link9R u45_21_3 (link9R u45_21_4 u45_21_5)))
private theorem u45_22_0 : Slice9R s45 45 45 22 0 9 := certify9R (by decide +kernel)
private theorem u45_22_1 : Slice9R s45 45 45 22 9 42 := certify9R (by decide +kernel)
private theorem u45_22_2 : Slice9R s45 45 45 22 42 77 := certify9R (by decide +kernel)
private theorem u45_22_3 : Slice9R s45 45 45 22 77 182 := certify9R (by decide +kernel)
private theorem u45_22_4 : Slice9R s45 45 45 22 182 1296 := certify9R (by decide +kernel)
private theorem run45_22 : Slice9R s45 45 45 22 0 1296 := (link9R (link9R u45_22_0 u45_22_1) (link9R u45_22_2 (link9R u45_22_3 u45_22_4)))
private theorem u45_23_0 : Slice9R s45 45 45 23 0 8 := certify9R (by decide +kernel)
private theorem u45_23_1 : Slice9R s45 45 45 23 8 42 := certify9R (by decide +kernel)
private theorem u45_23_2 : Slice9R s45 45 45 23 42 111 := certify9R (by decide +kernel)
private theorem u45_23_3 : Slice9R s45 45 45 23 111 1296 := certify9R (by decide +kernel)
private theorem run45_23 : Slice9R s45 45 45 23 0 1296 := (link9R (link9R u45_23_0 u45_23_1) (link9R u45_23_2 u45_23_3))
private theorem u45_24_0 : Slice9R s45 45 45 24 0 8 := certify9R (by decide +kernel)
private theorem u45_24_1 : Slice9R s45 45 45 24 8 75 := certify9R (by decide +kernel)
private theorem u45_24_2 : Slice9R s45 45 45 24 75 1296 := certify9R (by decide +kernel)
private theorem run45_24 : Slice9R s45 45 45 24 0 1296 := (link9R u45_24_0 (link9R u45_24_1 u45_24_2))
private theorem u45_25_0 : Slice9R s45 45 45 25 0 39 := certify9R (by decide +kernel)
private theorem u45_25_1 : Slice9R s45 45 45 25 39 1296 := certify9R (by decide +kernel)
private theorem run45_25 : Slice9R s45 45 45 25 0 1296 := (link9R u45_25_0 u45_25_1)
private theorem u45_26_0 : Slice9R s45 45 45 26 0 72 := certify9R (by decide +kernel)
private theorem u45_26_1 : Slice9R s45 45 45 26 72 1296 := certify9R (by decide +kernel)
private theorem run45_26 : Slice9R s45 45 45 26 0 1296 := (link9R u45_26_0 u45_26_1)
private theorem u45_27_0 : Slice9R s45 45 45 27 0 1296 := certify9R (by decide +kernel)
private theorem run45_27 : Slice9R s45 45 45 27 0 1296 := u45_27_0
private theorem u45_28_0 : Slice9R s45 45 45 28 0 1296 := certify9R (by decide +kernel)
private theorem run45_28 : Slice9R s45 45 45 28 0 1296 := u45_28_0
private theorem u45_29_0 : Slice9R s45 45 45 29 0 1296 := certify9R (by decide +kernel)
private theorem run45_29 : Slice9R s45 45 45 29 0 1296 := u45_29_0
private theorem u45_30_0 : Slice9R s45 45 45 30 0 1296 := certify9R (by decide +kernel)
private theorem run45_30 : Slice9R s45 45 45 30 0 1296 := u45_30_0
private theorem u45_31_0 : Slice9R s45 45 45 31 0 1296 := certify9R (by decide +kernel)
private theorem run45_31 : Slice9R s45 45 45 31 0 1296 := u45_31_0
private theorem u45_32_0 : Slice9R s45 45 45 32 0 1296 := certify9R (by decide +kernel)
private theorem run45_32 : Slice9R s45 45 45 32 0 1296 := u45_32_0
theorem full45 : Full9R s45 45 45 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run45_7
  by_cases e8 : q = 8
  · subst q; exact run45_8
  by_cases e9 : q = 9
  · subst q; exact run45_9
  by_cases e10 : q = 10
  · subst q; exact run45_10
  by_cases e11 : q = 11
  · subst q; exact run45_11
  by_cases e12 : q = 12
  · subst q; exact run45_12
  by_cases e13 : q = 13
  · subst q; exact run45_13
  by_cases e14 : q = 14
  · subst q; exact run45_14
  by_cases e15 : q = 15
  · subst q; exact run45_15
  by_cases e16 : q = 16
  · subst q; exact run45_16
  by_cases e17 : q = 17
  · subst q; exact run45_17
  by_cases e18 : q = 18
  · subst q; exact run45_18
  by_cases e19 : q = 19
  · subst q; exact run45_19
  by_cases e20 : q = 20
  · subst q; exact run45_20
  by_cases e21 : q = 21
  · subst q; exact run45_21
  by_cases e22 : q = 22
  · subst q; exact run45_22
  by_cases e23 : q = 23
  · subst q; exact run45_23
  by_cases e24 : q = 24
  · subst q; exact run45_24
  by_cases e25 : q = 25
  · subst q; exact run45_25
  by_cases e26 : q = 26
  · subst q; exact run45_26
  by_cases e27 : q = 27
  · subst q; exact run45_27
  by_cases e28 : q = 28
  · subst q; exact run45_28
  by_cases e29 : q = 29
  · subst q; exact run45_29
  by_cases e30 : q = 30
  · subst q; exact run45_30
  by_cases e31 : q = 31
  · subst q; exact run45_31
  by_cases e32 : q = 32
  · subst q; exact run45_32
  omega
end E612.Odd.Keel.Low
