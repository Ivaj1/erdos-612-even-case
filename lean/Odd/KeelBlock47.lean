import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s47 : Stream := keelInput% 47 47 ".lake/keel/47-47.bin"
theorem grid47 : grid 47 = true := by decide +kernel
theorem page47 : pages s47 47 47 = true := by decide +kernel
theorem cap47 : SharpR s47 47 47 := by unfold SharpR; decide +kernel
private theorem u47_7_0 : Slice9R s47 47 47 7 0 1296 := certify9R (by decide +kernel)
private theorem run47_7 : Slice9R s47 47 47 7 0 1296 := u47_7_0
private theorem u47_8_0 : Slice9R s47 47 47 8 0 1296 := certify9R (by decide +kernel)
private theorem run47_8 : Slice9R s47 47 47 8 0 1296 := u47_8_0
private theorem u47_9_0 : Slice9R s47 47 47 9 0 96 := certify9R (by decide +kernel)
private theorem u47_9_1 : Slice9R s47 47 47 9 96 1296 := certify9R (by decide +kernel)
private theorem run47_9 : Slice9R s47 47 47 9 0 1296 := (link9R u47_9_0 u47_9_1)
private theorem u47_10_0 : Slice9R s47 47 47 10 0 25 := certify9R (by decide +kernel)
private theorem u47_10_1 : Slice9R s47 47 47 10 25 56 := certify9R (by decide +kernel)
private theorem u47_10_2 : Slice9R s47 47 47 10 56 62 := certify9R (by decide +kernel)
private theorem u47_10_3 : Slice9R s47 47 47 10 62 95 := certify9R (by decide +kernel)
private theorem u47_10_4 : Slice9R s47 47 47 10 95 161 := certify9R (by decide +kernel)
private theorem u47_10_5 : Slice9R s47 47 47 10 161 758 := certify9R (by decide +kernel)
private theorem u47_10_6 : Slice9R s47 47 47 10 758 1296 := certify9R (by decide +kernel)
private theorem run47_10 : Slice9R s47 47 47 10 0 1296 := (link9R (link9R u47_10_0 (link9R u47_10_1 u47_10_2)) (link9R (link9R u47_10_3 u47_10_4) (link9R u47_10_5 u47_10_6)))
private theorem u47_11_0 : Slice9R s47 47 47 11 0 21 := certify9R (by decide +kernel)
private theorem u47_11_1 : Slice9R s47 47 47 11 21 26 := certify9R (by decide +kernel)
private theorem u47_11_2 : Slice9R s47 47 47 11 26 54 := certify9R (by decide +kernel)
private theorem u47_11_3 : Slice9R s47 47 47 11 54 59 := certify9R (by decide +kernel)
private theorem u47_11_4 : Slice9R s47 47 47 11 59 89 := certify9R (by decide +kernel)
private theorem u47_11_5 : Slice9R s47 47 47 11 89 121 := certify9R (by decide +kernel)
private theorem u47_11_6 : Slice9R s47 47 47 11 121 156 := certify9R (by decide +kernel)
private theorem u47_11_7 : Slice9R s47 47 47 11 156 541 := certify9R (by decide +kernel)
private theorem u47_11_8 : Slice9R s47 47 47 11 541 722 := certify9R (by decide +kernel)
private theorem u47_11_9 : Slice9R s47 47 47 11 722 1296 := certify9R (by decide +kernel)
private theorem run47_11 : Slice9R s47 47 47 11 0 1296 := (link9R (link9R (link9R u47_11_0 u47_11_1) (link9R u47_11_2 (link9R u47_11_3 u47_11_4))) (link9R (link9R u47_11_5 u47_11_6) (link9R u47_11_7 (link9R u47_11_8 u47_11_9))))
private theorem u47_12_0 : Slice9R s47 47 47 12 0 18 := certify9R (by decide +kernel)
private theorem u47_12_1 : Slice9R s47 47 47 12 18 22 := certify9R (by decide +kernel)
private theorem u47_12_2 : Slice9R s47 47 47 12 22 50 := certify9R (by decide +kernel)
private theorem u47_12_3 : Slice9R s47 47 47 12 50 54 := certify9R (by decide +kernel)
private theorem u47_12_4 : Slice9R s47 47 47 12 54 84 := certify9R (by decide +kernel)
private theorem u47_12_5 : Slice9R s47 47 47 12 84 88 := certify9R (by decide +kernel)
private theorem u47_12_6 : Slice9R s47 47 47 12 88 119 := certify9R (by decide +kernel)
private theorem u47_12_7 : Slice9R s47 47 47 12 119 123 := certify9R (by decide +kernel)
private theorem u47_12_8 : Slice9R s47 47 47 12 123 157 := certify9R (by decide +kernel)
private theorem u47_12_9 : Slice9R s47 47 47 12 157 472 := certify9R (by decide +kernel)
private theorem u47_12_10 : Slice9R s47 47 47 12 472 650 := certify9R (by decide +kernel)
private theorem u47_12_11 : Slice9R s47 47 47 12 650 1296 := certify9R (by decide +kernel)
private theorem run47_12 : Slice9R s47 47 47 12 0 1296 := (link9R (link9R (link9R u47_12_0 (link9R u47_12_1 u47_12_2)) (link9R u47_12_3 (link9R u47_12_4 u47_12_5))) (link9R (link9R u47_12_6 (link9R u47_12_7 u47_12_8)) (link9R u47_12_9 (link9R u47_12_10 u47_12_11))))
private theorem u47_13_0 : Slice9R s47 47 47 13 0 16 := certify9R (by decide +kernel)
private theorem u47_13_1 : Slice9R s47 47 47 13 16 19 := certify9R (by decide +kernel)
private theorem u47_13_2 : Slice9R s47 47 47 13 19 22 := certify9R (by decide +kernel)
private theorem u47_13_3 : Slice9R s47 47 47 13 22 50 := certify9R (by decide +kernel)
private theorem u47_13_4 : Slice9R s47 47 47 13 50 53 := certify9R (by decide +kernel)
private theorem u47_13_5 : Slice9R s47 47 47 13 53 83 := certify9R (by decide +kernel)
private theorem u47_13_6 : Slice9R s47 47 47 13 83 86 := certify9R (by decide +kernel)
private theorem u47_13_7 : Slice9R s47 47 47 13 86 118 := certify9R (by decide +kernel)
private theorem u47_13_8 : Slice9R s47 47 47 13 118 153 := certify9R (by decide +kernel)
private theorem u47_13_9 : Slice9R s47 47 47 13 153 223 := certify9R (by decide +kernel)
private theorem u47_13_10 : Slice9R s47 47 47 13 223 435 := certify9R (by decide +kernel)
private theorem u47_13_11 : Slice9R s47 47 47 13 435 685 := certify9R (by decide +kernel)
private theorem u47_13_12 : Slice9R s47 47 47 13 685 1296 := certify9R (by decide +kernel)
private theorem run47_13 : Slice9R s47 47 47 13 0 1296 := (link9R (link9R (link9R u47_13_0 (link9R u47_13_1 u47_13_2)) (link9R u47_13_3 (link9R u47_13_4 u47_13_5))) (link9R (link9R u47_13_6 (link9R u47_13_7 u47_13_8)) (link9R (link9R u47_13_9 u47_13_10) (link9R u47_13_11 u47_13_12))))
private theorem u47_14_0 : Slice9R s47 47 47 14 0 13 := certify9R (by decide +kernel)
private theorem u47_14_1 : Slice9R s47 47 47 14 13 16 := certify9R (by decide +kernel)
private theorem u47_14_2 : Slice9R s47 47 47 14 16 19 := certify9R (by decide +kernel)
private theorem u47_14_3 : Slice9R s47 47 47 14 19 46 := certify9R (by decide +kernel)
private theorem u47_14_4 : Slice9R s47 47 47 14 46 49 := certify9R (by decide +kernel)
private theorem u47_14_5 : Slice9R s47 47 47 14 49 52 := certify9R (by decide +kernel)
private theorem u47_14_6 : Slice9R s47 47 47 14 52 82 := certify9R (by decide +kernel)
private theorem u47_14_7 : Slice9R s47 47 47 14 82 85 := certify9R (by decide +kernel)
private theorem u47_14_8 : Slice9R s47 47 47 14 85 117 := certify9R (by decide +kernel)
private theorem u47_14_9 : Slice9R s47 47 47 14 117 120 := certify9R (by decide +kernel)
private theorem u47_14_10 : Slice9R s47 47 47 14 120 154 := certify9R (by decide +kernel)
private theorem u47_14_11 : Slice9R s47 47 47 14 154 221 := certify9R (by decide +kernel)
private theorem u47_14_12 : Slice9R s47 47 47 14 221 293 := certify9R (by decide +kernel)
private theorem u47_14_13 : Slice9R s47 47 47 14 293 399 := certify9R (by decide +kernel)
private theorem u47_14_14 : Slice9R s47 47 47 14 399 1296 := certify9R (by decide +kernel)
private theorem run47_14 : Slice9R s47 47 47 14 0 1296 := (link9R (link9R (link9R u47_14_0 (link9R u47_14_1 u47_14_2)) (link9R (link9R u47_14_3 u47_14_4) (link9R u47_14_5 u47_14_6))) (link9R (link9R (link9R u47_14_7 u47_14_8) (link9R u47_14_9 u47_14_10)) (link9R (link9R u47_14_11 u47_14_12) (link9R u47_14_13 u47_14_14))))
private theorem u47_15_0 : Slice9R s47 47 47 15 0 12 := certify9R (by decide +kernel)
private theorem u47_15_1 : Slice9R s47 47 47 15 12 15 := certify9R (by decide +kernel)
private theorem u47_15_2 : Slice9R s47 47 47 15 15 18 := certify9R (by decide +kernel)
private theorem u47_15_3 : Slice9R s47 47 47 15 18 46 := certify9R (by decide +kernel)
private theorem u47_15_4 : Slice9R s47 47 47 15 46 49 := certify9R (by decide +kernel)
private theorem u47_15_5 : Slice9R s47 47 47 15 49 77 := certify9R (by decide +kernel)
private theorem u47_15_6 : Slice9R s47 47 47 15 77 83 := certify9R (by decide +kernel)
private theorem u47_15_7 : Slice9R s47 47 47 15 83 113 := certify9R (by decide +kernel)
private theorem u47_15_8 : Slice9R s47 47 47 15 113 118 := certify9R (by decide +kernel)
private theorem u47_15_9 : Slice9R s47 47 47 15 118 151 := certify9R (by decide +kernel)
private theorem u47_15_10 : Slice9R s47 47 47 15 151 186 := certify9R (by decide +kernel)
private theorem u47_15_11 : Slice9R s47 47 47 15 186 257 := certify9R (by decide +kernel)
private theorem u47_15_12 : Slice9R s47 47 47 15 257 363 := certify9R (by decide +kernel)
private theorem u47_15_13 : Slice9R s47 47 47 15 363 1296 := certify9R (by decide +kernel)
private theorem run47_15 : Slice9R s47 47 47 15 0 1296 := (link9R (link9R (link9R u47_15_0 (link9R u47_15_1 u47_15_2)) (link9R (link9R u47_15_3 u47_15_4) (link9R u47_15_5 u47_15_6))) (link9R (link9R u47_15_7 (link9R u47_15_8 u47_15_9)) (link9R (link9R u47_15_10 u47_15_11) (link9R u47_15_12 u47_15_13))))
private theorem u47_16_0 : Slice9R s47 47 47 16 0 11 := certify9R (by decide +kernel)
private theorem u47_16_1 : Slice9R s47 47 47 16 11 14 := certify9R (by decide +kernel)
private theorem u47_16_2 : Slice9R s47 47 47 16 14 41 := certify9R (by decide +kernel)
private theorem u47_16_3 : Slice9R s47 47 47 16 41 47 := certify9R (by decide +kernel)
private theorem u47_16_4 : Slice9R s47 47 47 16 47 76 := certify9R (by decide +kernel)
private theorem u47_16_5 : Slice9R s47 47 47 16 76 82 := certify9R (by decide +kernel)
private theorem u47_16_6 : Slice9R s47 47 47 16 82 112 := certify9R (by decide +kernel)
private theorem u47_16_7 : Slice9R s47 47 47 16 112 118 := certify9R (by decide +kernel)
private theorem u47_16_8 : Slice9R s47 47 47 16 118 152 := certify9R (by decide +kernel)
private theorem u47_16_9 : Slice9R s47 47 47 16 152 220 := certify9R (by decide +kernel)
private theorem u47_16_10 : Slice9R s47 47 47 16 220 325 := certify9R (by decide +kernel)
private theorem u47_16_11 : Slice9R s47 47 47 16 325 1296 := certify9R (by decide +kernel)
private theorem run47_16 : Slice9R s47 47 47 16 0 1296 := (link9R (link9R (link9R u47_16_0 (link9R u47_16_1 u47_16_2)) (link9R u47_16_3 (link9R u47_16_4 u47_16_5))) (link9R (link9R u47_16_6 (link9R u47_16_7 u47_16_8)) (link9R u47_16_9 (link9R u47_16_10 u47_16_11))))
private theorem u47_17_0 : Slice9R s47 47 47 17 0 10 := certify9R (by decide +kernel)
private theorem u47_17_1 : Slice9R s47 47 47 17 10 13 := certify9R (by decide +kernel)
private theorem u47_17_2 : Slice9R s47 47 47 17 13 43 := certify9R (by decide +kernel)
private theorem u47_17_3 : Slice9R s47 47 47 17 43 47 := certify9R (by decide +kernel)
private theorem u47_17_4 : Slice9R s47 47 47 17 47 76 := certify9R (by decide +kernel)
private theorem u47_17_5 : Slice9R s47 47 47 17 76 82 := certify9R (by decide +kernel)
private theorem u47_17_6 : Slice9R s47 47 47 17 82 114 := certify9R (by decide +kernel)
private theorem u47_17_7 : Slice9R s47 47 47 17 114 148 := certify9R (by decide +kernel)
private theorem u47_17_8 : Slice9R s47 47 47 17 148 185 := certify9R (by decide +kernel)
private theorem u47_17_9 : Slice9R s47 47 47 17 185 291 := certify9R (by decide +kernel)
private theorem u47_17_10 : Slice9R s47 47 47 17 291 1296 := certify9R (by decide +kernel)
private theorem run47_17 : Slice9R s47 47 47 17 0 1296 := (link9R (link9R (link9R u47_17_0 u47_17_1) (link9R u47_17_2 (link9R u47_17_3 u47_17_4))) (link9R (link9R u47_17_5 (link9R u47_17_6 u47_17_7)) (link9R u47_17_8 (link9R u47_17_9 u47_17_10))))
private theorem u47_18_0 : Slice9R s47 47 47 18 0 9 := certify9R (by decide +kernel)
private theorem u47_18_1 : Slice9R s47 47 47 18 9 12 := certify9R (by decide +kernel)
private theorem u47_18_2 : Slice9R s47 47 47 18 12 42 := certify9R (by decide +kernel)
private theorem u47_18_3 : Slice9R s47 47 47 18 42 46 := certify9R (by decide +kernel)
private theorem u47_18_4 : Slice9R s47 47 47 18 46 75 := certify9R (by decide +kernel)
private theorem u47_18_5 : Slice9R s47 47 47 18 75 81 := certify9R (by decide +kernel)
private theorem u47_18_6 : Slice9R s47 47 47 18 81 114 := certify9R (by decide +kernel)
private theorem u47_18_7 : Slice9R s47 47 47 18 114 149 := certify9R (by decide +kernel)
private theorem u47_18_8 : Slice9R s47 47 47 18 149 220 := certify9R (by decide +kernel)
private theorem u47_18_9 : Slice9R s47 47 47 18 220 432 := certify9R (by decide +kernel)
private theorem u47_18_10 : Slice9R s47 47 47 18 432 1296 := certify9R (by decide +kernel)
private theorem run47_18 : Slice9R s47 47 47 18 0 1296 := (link9R (link9R (link9R u47_18_0 u47_18_1) (link9R u47_18_2 (link9R u47_18_3 u47_18_4))) (link9R (link9R u47_18_5 (link9R u47_18_6 u47_18_7)) (link9R u47_18_8 (link9R u47_18_9 u47_18_10))))
private theorem u47_19_0 : Slice9R s47 47 47 19 0 9 := certify9R (by decide +kernel)
private theorem u47_19_1 : Slice9R s47 47 47 19 9 12 := certify9R (by decide +kernel)
private theorem u47_19_2 : Slice9R s47 47 47 19 12 44 := certify9R (by decide +kernel)
private theorem u47_19_3 : Slice9R s47 47 47 19 44 47 := certify9R (by decide +kernel)
private theorem u47_19_4 : Slice9R s47 47 47 19 47 79 := certify9R (by decide +kernel)
private theorem u47_19_5 : Slice9R s47 47 47 19 79 112 := certify9R (by decide +kernel)
private theorem u47_19_6 : Slice9R s47 47 47 19 112 149 := certify9R (by decide +kernel)
private theorem u47_19_7 : Slice9R s47 47 47 19 149 288 := certify9R (by decide +kernel)
private theorem u47_19_8 : Slice9R s47 47 47 19 288 1296 := certify9R (by decide +kernel)
private theorem run47_19 : Slice9R s47 47 47 19 0 1296 := (link9R (link9R (link9R u47_19_0 u47_19_1) (link9R u47_19_2 u47_19_3)) (link9R (link9R u47_19_4 u47_19_5) (link9R u47_19_6 (link9R u47_19_7 u47_19_8))))
private theorem u47_20_0 : Slice9R s47 47 47 20 0 9 := certify9R (by decide +kernel)
private theorem u47_20_1 : Slice9R s47 47 47 20 9 12 := certify9R (by decide +kernel)
private theorem u47_20_2 : Slice9R s47 47 47 20 12 43 := certify9R (by decide +kernel)
private theorem u47_20_3 : Slice9R s47 47 47 20 43 46 := certify9R (by decide +kernel)
private theorem u47_20_4 : Slice9R s47 47 47 20 46 79 := certify9R (by decide +kernel)
private theorem u47_20_5 : Slice9R s47 47 47 20 79 114 := certify9R (by decide +kernel)
private theorem u47_20_6 : Slice9R s47 47 47 20 114 252 := certify9R (by decide +kernel)
private theorem u47_20_7 : Slice9R s47 47 47 20 252 1296 := certify9R (by decide +kernel)
private theorem run47_20 : Slice9R s47 47 47 20 0 1296 := (link9R (link9R (link9R u47_20_0 u47_20_1) (link9R u47_20_2 u47_20_3)) (link9R (link9R u47_20_4 u47_20_5) (link9R u47_20_6 u47_20_7)))
private theorem u47_21_0 : Slice9R s47 47 47 21 0 9 := certify9R (by decide +kernel)
private theorem u47_21_1 : Slice9R s47 47 47 21 9 39 := certify9R (by decide +kernel)
private theorem u47_21_2 : Slice9R s47 47 47 21 39 45 := certify9R (by decide +kernel)
private theorem u47_21_3 : Slice9R s47 47 47 21 45 79 := certify9R (by decide +kernel)
private theorem u47_21_4 : Slice9R s47 47 47 21 79 181 := certify9R (by decide +kernel)
private theorem u47_21_5 : Slice9R s47 47 47 21 181 1296 := certify9R (by decide +kernel)
private theorem run47_21 : Slice9R s47 47 47 21 0 1296 := (link9R (link9R u47_21_0 (link9R u47_21_1 u47_21_2)) (link9R u47_21_3 (link9R u47_21_4 u47_21_5)))
private theorem u47_22_0 : Slice9R s47 47 47 22 0 8 := certify9R (by decide +kernel)
private theorem u47_22_1 : Slice9R s47 47 47 22 8 39 := certify9R (by decide +kernel)
private theorem u47_22_2 : Slice9R s47 47 47 22 39 44 := certify9R (by decide +kernel)
private theorem u47_22_3 : Slice9R s47 47 47 22 44 110 := certify9R (by decide +kernel)
private theorem u47_22_4 : Slice9R s47 47 47 22 110 324 := certify9R (by decide +kernel)
private theorem u47_22_5 : Slice9R s47 47 47 22 324 1296 := certify9R (by decide +kernel)
private theorem run47_22 : Slice9R s47 47 47 22 0 1296 := (link9R (link9R u47_22_0 (link9R u47_22_1 u47_22_2)) (link9R u47_22_3 (link9R u47_22_4 u47_22_5)))
private theorem u47_23_0 : Slice9R s47 47 47 23 0 8 := certify9R (by decide +kernel)
private theorem u47_23_1 : Slice9R s47 47 47 23 8 41 := certify9R (by decide +kernel)
private theorem u47_23_2 : Slice9R s47 47 47 23 41 77 := certify9R (by decide +kernel)
private theorem u47_23_3 : Slice9R s47 47 47 23 77 1296 := certify9R (by decide +kernel)
private theorem run47_23 : Slice9R s47 47 47 23 0 1296 := (link9R (link9R u47_23_0 u47_23_1) (link9R u47_23_2 u47_23_3))
private theorem u47_24_0 : Slice9R s47 47 47 24 0 8 := certify9R (by decide +kernel)
private theorem u47_24_1 : Slice9R s47 47 47 24 8 74 := certify9R (by decide +kernel)
private theorem u47_24_2 : Slice9R s47 47 47 24 74 1296 := certify9R (by decide +kernel)
private theorem run47_24 : Slice9R s47 47 47 24 0 1296 := (link9R u47_24_0 (link9R u47_24_1 u47_24_2))
private theorem u47_25_0 : Slice9R s47 47 47 25 0 39 := certify9R (by decide +kernel)
private theorem u47_25_1 : Slice9R s47 47 47 25 39 1296 := certify9R (by decide +kernel)
private theorem run47_25 : Slice9R s47 47 47 25 0 1296 := (link9R u47_25_0 u47_25_1)
private theorem u47_26_0 : Slice9R s47 47 47 26 0 72 := certify9R (by decide +kernel)
private theorem u47_26_1 : Slice9R s47 47 47 26 72 1296 := certify9R (by decide +kernel)
private theorem run47_26 : Slice9R s47 47 47 26 0 1296 := (link9R u47_26_0 u47_26_1)
private theorem u47_27_0 : Slice9R s47 47 47 27 0 1296 := certify9R (by decide +kernel)
private theorem run47_27 : Slice9R s47 47 47 27 0 1296 := u47_27_0
private theorem u47_28_0 : Slice9R s47 47 47 28 0 1296 := certify9R (by decide +kernel)
private theorem run47_28 : Slice9R s47 47 47 28 0 1296 := u47_28_0
private theorem u47_29_0 : Slice9R s47 47 47 29 0 1296 := certify9R (by decide +kernel)
private theorem run47_29 : Slice9R s47 47 47 29 0 1296 := u47_29_0
private theorem u47_30_0 : Slice9R s47 47 47 30 0 1296 := certify9R (by decide +kernel)
private theorem run47_30 : Slice9R s47 47 47 30 0 1296 := u47_30_0
private theorem u47_31_0 : Slice9R s47 47 47 31 0 1296 := certify9R (by decide +kernel)
private theorem run47_31 : Slice9R s47 47 47 31 0 1296 := u47_31_0
private theorem u47_32_0 : Slice9R s47 47 47 32 0 1296 := certify9R (by decide +kernel)
private theorem run47_32 : Slice9R s47 47 47 32 0 1296 := u47_32_0
theorem full47 : Full9R s47 47 47 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run47_7
  by_cases e8 : q = 8
  · subst q; exact run47_8
  by_cases e9 : q = 9
  · subst q; exact run47_9
  by_cases e10 : q = 10
  · subst q; exact run47_10
  by_cases e11 : q = 11
  · subst q; exact run47_11
  by_cases e12 : q = 12
  · subst q; exact run47_12
  by_cases e13 : q = 13
  · subst q; exact run47_13
  by_cases e14 : q = 14
  · subst q; exact run47_14
  by_cases e15 : q = 15
  · subst q; exact run47_15
  by_cases e16 : q = 16
  · subst q; exact run47_16
  by_cases e17 : q = 17
  · subst q; exact run47_17
  by_cases e18 : q = 18
  · subst q; exact run47_18
  by_cases e19 : q = 19
  · subst q; exact run47_19
  by_cases e20 : q = 20
  · subst q; exact run47_20
  by_cases e21 : q = 21
  · subst q; exact run47_21
  by_cases e22 : q = 22
  · subst q; exact run47_22
  by_cases e23 : q = 23
  · subst q; exact run47_23
  by_cases e24 : q = 24
  · subst q; exact run47_24
  by_cases e25 : q = 25
  · subst q; exact run47_25
  by_cases e26 : q = 26
  · subst q; exact run47_26
  by_cases e27 : q = 27
  · subst q; exact run47_27
  by_cases e28 : q = 28
  · subst q; exact run47_28
  by_cases e29 : q = 29
  · subst q; exact run47_29
  by_cases e30 : q = 30
  · subst q; exact run47_30
  by_cases e31 : q = 31
  · subst q; exact run47_31
  by_cases e32 : q = 32
  · subst q; exact run47_32
  omega
end E612.Odd.Keel.Low
