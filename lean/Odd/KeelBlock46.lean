import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s46 : Stream := keelInput% 46 46 ".lake/keel/46-46.bin"
theorem grid46 : grid 46 = true := by decide +kernel
theorem page46 : pages s46 46 46 = true := by decide +kernel
theorem cap46 : SharpR s46 46 46 := by unfold SharpR; decide +kernel
private theorem u46_7_0 : Slice9R s46 46 46 7 0 1296 := certify9R (by decide +kernel)
private theorem run46_7 : Slice9R s46 46 46 7 0 1296 := u46_7_0
private theorem u46_8_0 : Slice9R s46 46 46 8 0 1296 := certify9R (by decide +kernel)
private theorem run46_8 : Slice9R s46 46 46 8 0 1296 := u46_8_0
private theorem u46_9_0 : Slice9R s46 46 46 9 0 96 := certify9R (by decide +kernel)
private theorem u46_9_1 : Slice9R s46 46 46 9 96 1296 := certify9R (by decide +kernel)
private theorem run46_9 : Slice9R s46 46 46 9 0 1296 := (link9R u46_9_0 u46_9_1)
private theorem u46_10_0 : Slice9R s46 46 46 10 0 26 := certify9R (by decide +kernel)
private theorem u46_10_1 : Slice9R s46 46 46 10 26 57 := certify9R (by decide +kernel)
private theorem u46_10_2 : Slice9R s46 46 46 10 57 90 := certify9R (by decide +kernel)
private theorem u46_10_3 : Slice9R s46 46 46 10 90 125 := certify9R (by decide +kernel)
private theorem u46_10_4 : Slice9R s46 46 46 10 125 616 := certify9R (by decide +kernel)
private theorem u46_10_5 : Slice9R s46 46 46 10 616 936 := certify9R (by decide +kernel)
private theorem u46_10_6 : Slice9R s46 46 46 10 936 1296 := certify9R (by decide +kernel)
private theorem run46_10 : Slice9R s46 46 46 10 0 1296 := (link9R (link9R u46_10_0 (link9R u46_10_1 u46_10_2)) (link9R (link9R u46_10_3 u46_10_4) (link9R u46_10_5 u46_10_6)))
private theorem u46_11_0 : Slice9R s46 46 46 11 0 21 := certify9R (by decide +kernel)
private theorem u46_11_1 : Slice9R s46 46 46 11 21 26 := certify9R (by decide +kernel)
private theorem u46_11_2 : Slice9R s46 46 46 11 26 54 := certify9R (by decide +kernel)
private theorem u46_11_3 : Slice9R s46 46 46 11 54 59 := certify9R (by decide +kernel)
private theorem u46_11_4 : Slice9R s46 46 46 11 59 89 := certify9R (by decide +kernel)
private theorem u46_11_5 : Slice9R s46 46 46 11 89 121 := certify9R (by decide +kernel)
private theorem u46_11_6 : Slice9R s46 46 46 11 121 156 := certify9R (by decide +kernel)
private theorem u46_11_7 : Slice9R s46 46 46 11 156 541 := certify9R (by decide +kernel)
private theorem u46_11_8 : Slice9R s46 46 46 11 541 722 := certify9R (by decide +kernel)
private theorem u46_11_9 : Slice9R s46 46 46 11 722 1296 := certify9R (by decide +kernel)
private theorem run46_11 : Slice9R s46 46 46 11 0 1296 := (link9R (link9R (link9R u46_11_0 u46_11_1) (link9R u46_11_2 (link9R u46_11_3 u46_11_4))) (link9R (link9R u46_11_5 u46_11_6) (link9R u46_11_7 (link9R u46_11_8 u46_11_9))))
private theorem u46_12_0 : Slice9R s46 46 46 12 0 18 := certify9R (by decide +kernel)
private theorem u46_12_1 : Slice9R s46 46 46 12 18 22 := certify9R (by decide +kernel)
private theorem u46_12_2 : Slice9R s46 46 46 12 22 50 := certify9R (by decide +kernel)
private theorem u46_12_3 : Slice9R s46 46 46 12 50 54 := certify9R (by decide +kernel)
private theorem u46_12_4 : Slice9R s46 46 46 12 54 84 := certify9R (by decide +kernel)
private theorem u46_12_5 : Slice9R s46 46 46 12 84 88 := certify9R (by decide +kernel)
private theorem u46_12_6 : Slice9R s46 46 46 12 88 119 := certify9R (by decide +kernel)
private theorem u46_12_7 : Slice9R s46 46 46 12 119 124 := certify9R (by decide +kernel)
private theorem u46_12_8 : Slice9R s46 46 46 12 124 189 := certify9R (by decide +kernel)
private theorem u46_12_9 : Slice9R s46 46 46 12 189 506 := certify9R (by decide +kernel)
private theorem u46_12_10 : Slice9R s46 46 46 12 506 686 := certify9R (by decide +kernel)
private theorem u46_12_11 : Slice9R s46 46 46 12 686 1296 := certify9R (by decide +kernel)
private theorem run46_12 : Slice9R s46 46 46 12 0 1296 := (link9R (link9R (link9R u46_12_0 (link9R u46_12_1 u46_12_2)) (link9R u46_12_3 (link9R u46_12_4 u46_12_5))) (link9R (link9R u46_12_6 (link9R u46_12_7 u46_12_8)) (link9R u46_12_9 (link9R u46_12_10 u46_12_11))))
private theorem u46_13_0 : Slice9R s46 46 46 13 0 16 := certify9R (by decide +kernel)
private theorem u46_13_1 : Slice9R s46 46 46 13 16 19 := certify9R (by decide +kernel)
private theorem u46_13_2 : Slice9R s46 46 46 13 19 22 := certify9R (by decide +kernel)
private theorem u46_13_3 : Slice9R s46 46 46 13 22 50 := certify9R (by decide +kernel)
private theorem u46_13_4 : Slice9R s46 46 46 13 50 53 := certify9R (by decide +kernel)
private theorem u46_13_5 : Slice9R s46 46 46 13 53 83 := certify9R (by decide +kernel)
private theorem u46_13_6 : Slice9R s46 46 46 13 83 87 := certify9R (by decide +kernel)
private theorem u46_13_7 : Slice9R s46 46 46 13 87 120 := certify9R (by decide +kernel)
private theorem u46_13_8 : Slice9R s46 46 46 13 120 155 := certify9R (by decide +kernel)
private theorem u46_13_9 : Slice9R s46 46 46 13 155 328 := certify9R (by decide +kernel)
private theorem u46_13_10 : Slice9R s46 46 46 13 328 506 := certify9R (by decide +kernel)
private theorem u46_13_11 : Slice9R s46 46 46 13 506 1296 := certify9R (by decide +kernel)
private theorem run46_13 : Slice9R s46 46 46 13 0 1296 := (link9R (link9R (link9R u46_13_0 (link9R u46_13_1 u46_13_2)) (link9R u46_13_3 (link9R u46_13_4 u46_13_5))) (link9R (link9R u46_13_6 (link9R u46_13_7 u46_13_8)) (link9R u46_13_9 (link9R u46_13_10 u46_13_11))))
private theorem u46_14_0 : Slice9R s46 46 46 14 0 13 := certify9R (by decide +kernel)
private theorem u46_14_1 : Slice9R s46 46 46 14 13 16 := certify9R (by decide +kernel)
private theorem u46_14_2 : Slice9R s46 46 46 14 16 19 := certify9R (by decide +kernel)
private theorem u46_14_3 : Slice9R s46 46 46 14 19 47 := certify9R (by decide +kernel)
private theorem u46_14_4 : Slice9R s46 46 46 14 47 50 := certify9R (by decide +kernel)
private theorem u46_14_5 : Slice9R s46 46 46 14 50 53 := certify9R (by decide +kernel)
private theorem u46_14_6 : Slice9R s46 46 46 14 53 83 := certify9R (by decide +kernel)
private theorem u46_14_7 : Slice9R s46 46 46 14 83 86 := certify9R (by decide +kernel)
private theorem u46_14_8 : Slice9R s46 46 46 14 86 118 := certify9R (by decide +kernel)
private theorem u46_14_9 : Slice9R s46 46 46 14 118 151 := certify9R (by decide +kernel)
private theorem u46_14_10 : Slice9R s46 46 46 14 151 186 := certify9R (by decide +kernel)
private theorem u46_14_11 : Slice9R s46 46 46 14 186 256 := certify9R (by decide +kernel)
private theorem u46_14_12 : Slice9R s46 46 46 14 256 362 := certify9R (by decide +kernel)
private theorem u46_14_13 : Slice9R s46 46 46 14 362 506 := certify9R (by decide +kernel)
private theorem u46_14_14 : Slice9R s46 46 46 14 506 1296 := certify9R (by decide +kernel)
private theorem run46_14 : Slice9R s46 46 46 14 0 1296 := (link9R (link9R (link9R u46_14_0 (link9R u46_14_1 u46_14_2)) (link9R (link9R u46_14_3 u46_14_4) (link9R u46_14_5 u46_14_6))) (link9R (link9R (link9R u46_14_7 u46_14_8) (link9R u46_14_9 u46_14_10)) (link9R (link9R u46_14_11 u46_14_12) (link9R u46_14_13 u46_14_14))))
private theorem u46_15_0 : Slice9R s46 46 46 15 0 12 := certify9R (by decide +kernel)
private theorem u46_15_1 : Slice9R s46 46 46 15 12 15 := certify9R (by decide +kernel)
private theorem u46_15_2 : Slice9R s46 46 46 15 15 18 := certify9R (by decide +kernel)
private theorem u46_15_3 : Slice9R s46 46 46 15 18 46 := certify9R (by decide +kernel)
private theorem u46_15_4 : Slice9R s46 46 46 15 46 49 := certify9R (by decide +kernel)
private theorem u46_15_5 : Slice9R s46 46 46 15 49 78 := certify9R (by decide +kernel)
private theorem u46_15_6 : Slice9R s46 46 46 15 78 83 := certify9R (by decide +kernel)
private theorem u46_15_7 : Slice9R s46 46 46 15 83 113 := certify9R (by decide +kernel)
private theorem u46_15_8 : Slice9R s46 46 46 15 113 118 := certify9R (by decide +kernel)
private theorem u46_15_9 : Slice9R s46 46 46 15 118 151 := certify9R (by decide +kernel)
private theorem u46_15_10 : Slice9R s46 46 46 15 151 186 := certify9R (by decide +kernel)
private theorem u46_15_11 : Slice9R s46 46 46 15 186 257 := certify9R (by decide +kernel)
private theorem u46_15_12 : Slice9R s46 46 46 15 257 363 := certify9R (by decide +kernel)
private theorem u46_15_13 : Slice9R s46 46 46 15 363 1296 := certify9R (by decide +kernel)
private theorem run46_15 : Slice9R s46 46 46 15 0 1296 := (link9R (link9R (link9R u46_15_0 (link9R u46_15_1 u46_15_2)) (link9R (link9R u46_15_3 u46_15_4) (link9R u46_15_5 u46_15_6))) (link9R (link9R u46_15_7 (link9R u46_15_8 u46_15_9)) (link9R (link9R u46_15_10 u46_15_11) (link9R u46_15_12 u46_15_13))))
private theorem u46_16_0 : Slice9R s46 46 46 16 0 11 := certify9R (by decide +kernel)
private theorem u46_16_1 : Slice9R s46 46 46 16 11 14 := certify9R (by decide +kernel)
private theorem u46_16_2 : Slice9R s46 46 46 16 14 41 := certify9R (by decide +kernel)
private theorem u46_16_3 : Slice9R s46 46 46 16 41 47 := certify9R (by decide +kernel)
private theorem u46_16_4 : Slice9R s46 46 46 16 47 77 := certify9R (by decide +kernel)
private theorem u46_16_5 : Slice9R s46 46 46 16 77 82 := certify9R (by decide +kernel)
private theorem u46_16_6 : Slice9R s46 46 46 16 82 113 := certify9R (by decide +kernel)
private theorem u46_16_7 : Slice9R s46 46 46 16 113 118 := certify9R (by decide +kernel)
private theorem u46_16_8 : Slice9R s46 46 46 16 118 152 := certify9R (by decide +kernel)
private theorem u46_16_9 : Slice9R s46 46 46 16 152 220 := certify9R (by decide +kernel)
private theorem u46_16_10 : Slice9R s46 46 46 16 220 325 := certify9R (by decide +kernel)
private theorem u46_16_11 : Slice9R s46 46 46 16 325 1296 := certify9R (by decide +kernel)
private theorem run46_16 : Slice9R s46 46 46 16 0 1296 := (link9R (link9R (link9R u46_16_0 (link9R u46_16_1 u46_16_2)) (link9R u46_16_3 (link9R u46_16_4 u46_16_5))) (link9R (link9R u46_16_6 (link9R u46_16_7 u46_16_8)) (link9R u46_16_9 (link9R u46_16_10 u46_16_11))))
private theorem u46_17_0 : Slice9R s46 46 46 17 0 10 := certify9R (by decide +kernel)
private theorem u46_17_1 : Slice9R s46 46 46 17 10 13 := certify9R (by decide +kernel)
private theorem u46_17_2 : Slice9R s46 46 46 17 13 43 := certify9R (by decide +kernel)
private theorem u46_17_3 : Slice9R s46 46 46 17 43 47 := certify9R (by decide +kernel)
private theorem u46_17_4 : Slice9R s46 46 46 17 47 76 := certify9R (by decide +kernel)
private theorem u46_17_5 : Slice9R s46 46 46 17 76 82 := certify9R (by decide +kernel)
private theorem u46_17_6 : Slice9R s46 46 46 17 82 114 := certify9R (by decide +kernel)
private theorem u46_17_7 : Slice9R s46 46 46 17 114 148 := certify9R (by decide +kernel)
private theorem u46_17_8 : Slice9R s46 46 46 17 148 185 := certify9R (by decide +kernel)
private theorem u46_17_9 : Slice9R s46 46 46 17 185 291 := certify9R (by decide +kernel)
private theorem u46_17_10 : Slice9R s46 46 46 17 291 1296 := certify9R (by decide +kernel)
private theorem run46_17 : Slice9R s46 46 46 17 0 1296 := (link9R (link9R (link9R u46_17_0 u46_17_1) (link9R u46_17_2 (link9R u46_17_3 u46_17_4))) (link9R (link9R u46_17_5 (link9R u46_17_6 u46_17_7)) (link9R u46_17_8 (link9R u46_17_9 u46_17_10))))
private theorem u46_18_0 : Slice9R s46 46 46 18 0 10 := certify9R (by decide +kernel)
private theorem u46_18_1 : Slice9R s46 46 46 18 10 13 := certify9R (by decide +kernel)
private theorem u46_18_2 : Slice9R s46 46 46 18 13 44 := certify9R (by decide +kernel)
private theorem u46_18_3 : Slice9R s46 46 46 18 44 47 := certify9R (by decide +kernel)
private theorem u46_18_4 : Slice9R s46 46 46 18 47 78 := certify9R (by decide +kernel)
private theorem u46_18_5 : Slice9R s46 46 46 18 78 82 := certify9R (by decide +kernel)
private theorem u46_18_6 : Slice9R s46 46 46 18 82 115 := certify9R (by decide +kernel)
private theorem u46_18_7 : Slice9R s46 46 46 18 115 150 := certify9R (by decide +kernel)
private theorem u46_18_8 : Slice9R s46 46 46 18 150 254 := certify9R (by decide +kernel)
private theorem u46_18_9 : Slice9R s46 46 46 18 254 1296 := certify9R (by decide +kernel)
private theorem run46_18 : Slice9R s46 46 46 18 0 1296 := (link9R (link9R (link9R u46_18_0 u46_18_1) (link9R u46_18_2 (link9R u46_18_3 u46_18_4))) (link9R (link9R u46_18_5 u46_18_6) (link9R u46_18_7 (link9R u46_18_8 u46_18_9))))
private theorem u46_19_0 : Slice9R s46 46 46 19 0 9 := certify9R (by decide +kernel)
private theorem u46_19_1 : Slice9R s46 46 46 19 9 12 := certify9R (by decide +kernel)
private theorem u46_19_2 : Slice9R s46 46 46 19 12 44 := certify9R (by decide +kernel)
private theorem u46_19_3 : Slice9R s46 46 46 19 44 47 := certify9R (by decide +kernel)
private theorem u46_19_4 : Slice9R s46 46 46 19 47 79 := certify9R (by decide +kernel)
private theorem u46_19_5 : Slice9R s46 46 46 19 79 113 := certify9R (by decide +kernel)
private theorem u46_19_6 : Slice9R s46 46 46 19 113 180 := certify9R (by decide +kernel)
private theorem u46_19_7 : Slice9R s46 46 46 19 180 324 := certify9R (by decide +kernel)
private theorem u46_19_8 : Slice9R s46 46 46 19 324 1296 := certify9R (by decide +kernel)
private theorem run46_19 : Slice9R s46 46 46 19 0 1296 := (link9R (link9R (link9R u46_19_0 u46_19_1) (link9R u46_19_2 u46_19_3)) (link9R (link9R u46_19_4 u46_19_5) (link9R u46_19_6 (link9R u46_19_7 u46_19_8))))
private theorem u46_20_0 : Slice9R s46 46 46 20 0 9 := certify9R (by decide +kernel)
private theorem u46_20_1 : Slice9R s46 46 46 20 9 12 := certify9R (by decide +kernel)
private theorem u46_20_2 : Slice9R s46 46 46 20 12 43 := certify9R (by decide +kernel)
private theorem u46_20_3 : Slice9R s46 46 46 20 43 46 := certify9R (by decide +kernel)
private theorem u46_20_4 : Slice9R s46 46 46 20 46 79 := certify9R (by decide +kernel)
private theorem u46_20_5 : Slice9R s46 46 46 20 79 114 := certify9R (by decide +kernel)
private theorem u46_20_6 : Slice9R s46 46 46 20 114 252 := certify9R (by decide +kernel)
private theorem u46_20_7 : Slice9R s46 46 46 20 252 1296 := certify9R (by decide +kernel)
private theorem run46_20 : Slice9R s46 46 46 20 0 1296 := (link9R (link9R (link9R u46_20_0 u46_20_1) (link9R u46_20_2 u46_20_3)) (link9R (link9R u46_20_4 u46_20_5) (link9R u46_20_6 u46_20_7)))
private theorem u46_21_0 : Slice9R s46 46 46 21 0 9 := certify9R (by decide +kernel)
private theorem u46_21_1 : Slice9R s46 46 46 21 9 39 := certify9R (by decide +kernel)
private theorem u46_21_2 : Slice9R s46 46 46 21 39 45 := certify9R (by decide +kernel)
private theorem u46_21_3 : Slice9R s46 46 46 21 45 79 := certify9R (by decide +kernel)
private theorem u46_21_4 : Slice9R s46 46 46 21 79 182 := certify9R (by decide +kernel)
private theorem u46_21_5 : Slice9R s46 46 46 21 182 1296 := certify9R (by decide +kernel)
private theorem run46_21 : Slice9R s46 46 46 21 0 1296 := (link9R (link9R u46_21_0 (link9R u46_21_1 u46_21_2)) (link9R u46_21_3 (link9R u46_21_4 u46_21_5)))
private theorem u46_22_0 : Slice9R s46 46 46 22 0 8 := certify9R (by decide +kernel)
private theorem u46_22_1 : Slice9R s46 46 46 22 8 40 := certify9R (by decide +kernel)
private theorem u46_22_2 : Slice9R s46 46 46 22 40 74 := certify9R (by decide +kernel)
private theorem u46_22_3 : Slice9R s46 46 46 22 74 146 := certify9R (by decide +kernel)
private theorem u46_22_4 : Slice9R s46 46 46 22 146 1296 := certify9R (by decide +kernel)
private theorem run46_22 : Slice9R s46 46 46 22 0 1296 := (link9R (link9R u46_22_0 u46_22_1) (link9R u46_22_2 (link9R u46_22_3 u46_22_4)))
private theorem u46_23_0 : Slice9R s46 46 46 23 0 8 := certify9R (by decide +kernel)
private theorem u46_23_1 : Slice9R s46 46 46 23 8 42 := certify9R (by decide +kernel)
private theorem u46_23_2 : Slice9R s46 46 46 23 42 110 := certify9R (by decide +kernel)
private theorem u46_23_3 : Slice9R s46 46 46 23 110 1296 := certify9R (by decide +kernel)
private theorem run46_23 : Slice9R s46 46 46 23 0 1296 := (link9R (link9R u46_23_0 u46_23_1) (link9R u46_23_2 u46_23_3))
private theorem u46_24_0 : Slice9R s46 46 46 24 0 8 := certify9R (by decide +kernel)
private theorem u46_24_1 : Slice9R s46 46 46 24 8 74 := certify9R (by decide +kernel)
private theorem u46_24_2 : Slice9R s46 46 46 24 74 1296 := certify9R (by decide +kernel)
private theorem run46_24 : Slice9R s46 46 46 24 0 1296 := (link9R u46_24_0 (link9R u46_24_1 u46_24_2))
private theorem u46_25_0 : Slice9R s46 46 46 25 0 39 := certify9R (by decide +kernel)
private theorem u46_25_1 : Slice9R s46 46 46 25 39 1296 := certify9R (by decide +kernel)
private theorem run46_25 : Slice9R s46 46 46 25 0 1296 := (link9R u46_25_0 u46_25_1)
private theorem u46_26_0 : Slice9R s46 46 46 26 0 72 := certify9R (by decide +kernel)
private theorem u46_26_1 : Slice9R s46 46 46 26 72 1296 := certify9R (by decide +kernel)
private theorem run46_26 : Slice9R s46 46 46 26 0 1296 := (link9R u46_26_0 u46_26_1)
private theorem u46_27_0 : Slice9R s46 46 46 27 0 1296 := certify9R (by decide +kernel)
private theorem run46_27 : Slice9R s46 46 46 27 0 1296 := u46_27_0
private theorem u46_28_0 : Slice9R s46 46 46 28 0 1296 := certify9R (by decide +kernel)
private theorem run46_28 : Slice9R s46 46 46 28 0 1296 := u46_28_0
private theorem u46_29_0 : Slice9R s46 46 46 29 0 1296 := certify9R (by decide +kernel)
private theorem run46_29 : Slice9R s46 46 46 29 0 1296 := u46_29_0
private theorem u46_30_0 : Slice9R s46 46 46 30 0 1296 := certify9R (by decide +kernel)
private theorem run46_30 : Slice9R s46 46 46 30 0 1296 := u46_30_0
private theorem u46_31_0 : Slice9R s46 46 46 31 0 1296 := certify9R (by decide +kernel)
private theorem run46_31 : Slice9R s46 46 46 31 0 1296 := u46_31_0
private theorem u46_32_0 : Slice9R s46 46 46 32 0 1296 := certify9R (by decide +kernel)
private theorem run46_32 : Slice9R s46 46 46 32 0 1296 := u46_32_0
theorem full46 : Full9R s46 46 46 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run46_7
  by_cases e8 : q = 8
  · subst q; exact run46_8
  by_cases e9 : q = 9
  · subst q; exact run46_9
  by_cases e10 : q = 10
  · subst q; exact run46_10
  by_cases e11 : q = 11
  · subst q; exact run46_11
  by_cases e12 : q = 12
  · subst q; exact run46_12
  by_cases e13 : q = 13
  · subst q; exact run46_13
  by_cases e14 : q = 14
  · subst q; exact run46_14
  by_cases e15 : q = 15
  · subst q; exact run46_15
  by_cases e16 : q = 16
  · subst q; exact run46_16
  by_cases e17 : q = 17
  · subst q; exact run46_17
  by_cases e18 : q = 18
  · subst q; exact run46_18
  by_cases e19 : q = 19
  · subst q; exact run46_19
  by_cases e20 : q = 20
  · subst q; exact run46_20
  by_cases e21 : q = 21
  · subst q; exact run46_21
  by_cases e22 : q = 22
  · subst q; exact run46_22
  by_cases e23 : q = 23
  · subst q; exact run46_23
  by_cases e24 : q = 24
  · subst q; exact run46_24
  by_cases e25 : q = 25
  · subst q; exact run46_25
  by_cases e26 : q = 26
  · subst q; exact run46_26
  by_cases e27 : q = 27
  · subst q; exact run46_27
  by_cases e28 : q = 28
  · subst q; exact run46_28
  by_cases e29 : q = 29
  · subst q; exact run46_29
  by_cases e30 : q = 30
  · subst q; exact run46_30
  by_cases e31 : q = 31
  · subst q; exact run46_31
  by_cases e32 : q = 32
  · subst q; exact run46_32
  omega
end E612.Odd.Keel.Low
