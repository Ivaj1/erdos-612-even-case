import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s48 : Stream := keelInput% 48 48 ".lake/keel/48-48.bin"
theorem grid48 : grid 48 = true := by decide +kernel
theorem page48 : pages s48 48 48 = true := by decide +kernel
theorem cap48 : SharpR s48 48 48 := by unfold SharpR; decide +kernel
private theorem u48_7_0 : Slice9R s48 48 48 7 0 1296 := certify9R (by decide +kernel)
private theorem run48_7 : Slice9R s48 48 48 7 0 1296 := u48_7_0
private theorem u48_8_0 : Slice9R s48 48 48 8 0 1296 := certify9R (by decide +kernel)
private theorem run48_8 : Slice9R s48 48 48 8 0 1296 := u48_8_0
private theorem u48_9_0 : Slice9R s48 48 48 9 0 64 := certify9R (by decide +kernel)
private theorem u48_9_1 : Slice9R s48 48 48 9 64 1296 := certify9R (by decide +kernel)
private theorem run48_9 : Slice9R s48 48 48 9 0 1296 := (link9R u48_9_0 u48_9_1)
private theorem u48_10_0 : Slice9R s48 48 48 10 0 25 := certify9R (by decide +kernel)
private theorem u48_10_1 : Slice9R s48 48 48 10 25 55 := certify9R (by decide +kernel)
private theorem u48_10_2 : Slice9R s48 48 48 10 55 61 := certify9R (by decide +kernel)
private theorem u48_10_3 : Slice9R s48 48 48 10 61 94 := certify9R (by decide +kernel)
private theorem u48_10_4 : Slice9R s48 48 48 10 94 160 := certify9R (by decide +kernel)
private theorem u48_10_5 : Slice9R s48 48 48 10 160 756 := certify9R (by decide +kernel)
private theorem u48_10_6 : Slice9R s48 48 48 10 756 1296 := certify9R (by decide +kernel)
private theorem run48_10 : Slice9R s48 48 48 10 0 1296 := (link9R (link9R u48_10_0 (link9R u48_10_1 u48_10_2)) (link9R (link9R u48_10_3 u48_10_4) (link9R u48_10_5 u48_10_6)))
private theorem u48_11_0 : Slice9R s48 48 48 11 0 21 := certify9R (by decide +kernel)
private theorem u48_11_1 : Slice9R s48 48 48 11 21 26 := certify9R (by decide +kernel)
private theorem u48_11_2 : Slice9R s48 48 48 11 26 54 := certify9R (by decide +kernel)
private theorem u48_11_3 : Slice9R s48 48 48 11 54 59 := certify9R (by decide +kernel)
private theorem u48_11_4 : Slice9R s48 48 48 11 59 89 := certify9R (by decide +kernel)
private theorem u48_11_5 : Slice9R s48 48 48 11 89 121 := certify9R (by decide +kernel)
private theorem u48_11_6 : Slice9R s48 48 48 11 121 126 := certify9R (by decide +kernel)
private theorem u48_11_7 : Slice9R s48 48 48 11 126 437 := certify9R (by decide +kernel)
private theorem u48_11_8 : Slice9R s48 48 48 11 437 651 := certify9R (by decide +kernel)
private theorem u48_11_9 : Slice9R s48 48 48 11 651 1296 := certify9R (by decide +kernel)
private theorem run48_11 : Slice9R s48 48 48 11 0 1296 := (link9R (link9R (link9R u48_11_0 u48_11_1) (link9R u48_11_2 (link9R u48_11_3 u48_11_4))) (link9R (link9R u48_11_5 u48_11_6) (link9R u48_11_7 (link9R u48_11_8 u48_11_9))))
private theorem u48_12_0 : Slice9R s48 48 48 12 0 18 := certify9R (by decide +kernel)
private theorem u48_12_1 : Slice9R s48 48 48 12 18 22 := certify9R (by decide +kernel)
private theorem u48_12_2 : Slice9R s48 48 48 12 22 50 := certify9R (by decide +kernel)
private theorem u48_12_3 : Slice9R s48 48 48 12 50 54 := certify9R (by decide +kernel)
private theorem u48_12_4 : Slice9R s48 48 48 12 54 84 := certify9R (by decide +kernel)
private theorem u48_12_5 : Slice9R s48 48 48 12 84 88 := certify9R (by decide +kernel)
private theorem u48_12_6 : Slice9R s48 48 48 12 88 119 := certify9R (by decide +kernel)
private theorem u48_12_7 : Slice9R s48 48 48 12 119 123 := certify9R (by decide +kernel)
private theorem u48_12_8 : Slice9R s48 48 48 12 123 157 := certify9R (by decide +kernel)
private theorem u48_12_9 : Slice9R s48 48 48 12 157 471 := certify9R (by decide +kernel)
private theorem u48_12_10 : Slice9R s48 48 48 12 471 649 := certify9R (by decide +kernel)
private theorem u48_12_11 : Slice9R s48 48 48 12 649 1296 := certify9R (by decide +kernel)
private theorem run48_12 : Slice9R s48 48 48 12 0 1296 := (link9R (link9R (link9R u48_12_0 (link9R u48_12_1 u48_12_2)) (link9R u48_12_3 (link9R u48_12_4 u48_12_5))) (link9R (link9R u48_12_6 (link9R u48_12_7 u48_12_8)) (link9R u48_12_9 (link9R u48_12_10 u48_12_11))))
private theorem u48_13_0 : Slice9R s48 48 48 13 0 16 := certify9R (by decide +kernel)
private theorem u48_13_1 : Slice9R s48 48 48 13 16 19 := certify9R (by decide +kernel)
private theorem u48_13_2 : Slice9R s48 48 48 13 19 22 := certify9R (by decide +kernel)
private theorem u48_13_3 : Slice9R s48 48 48 13 22 50 := certify9R (by decide +kernel)
private theorem u48_13_4 : Slice9R s48 48 48 13 50 53 := certify9R (by decide +kernel)
private theorem u48_13_5 : Slice9R s48 48 48 13 53 83 := certify9R (by decide +kernel)
private theorem u48_13_6 : Slice9R s48 48 48 13 83 86 := certify9R (by decide +kernel)
private theorem u48_13_7 : Slice9R s48 48 48 13 86 118 := certify9R (by decide +kernel)
private theorem u48_13_8 : Slice9R s48 48 48 13 118 153 := certify9R (by decide +kernel)
private theorem u48_13_9 : Slice9R s48 48 48 13 153 223 := certify9R (by decide +kernel)
private theorem u48_13_10 : Slice9R s48 48 48 13 223 435 := certify9R (by decide +kernel)
private theorem u48_13_11 : Slice9R s48 48 48 13 435 685 := certify9R (by decide +kernel)
private theorem u48_13_12 : Slice9R s48 48 48 13 685 1296 := certify9R (by decide +kernel)
private theorem run48_13 : Slice9R s48 48 48 13 0 1296 := (link9R (link9R (link9R u48_13_0 (link9R u48_13_1 u48_13_2)) (link9R u48_13_3 (link9R u48_13_4 u48_13_5))) (link9R (link9R u48_13_6 (link9R u48_13_7 u48_13_8)) (link9R (link9R u48_13_9 u48_13_10) (link9R u48_13_11 u48_13_12))))
private theorem u48_14_0 : Slice9R s48 48 48 14 0 13 := certify9R (by decide +kernel)
private theorem u48_14_1 : Slice9R s48 48 48 14 13 16 := certify9R (by decide +kernel)
private theorem u48_14_2 : Slice9R s48 48 48 14 16 19 := certify9R (by decide +kernel)
private theorem u48_14_3 : Slice9R s48 48 48 14 19 46 := certify9R (by decide +kernel)
private theorem u48_14_4 : Slice9R s48 48 48 14 46 49 := certify9R (by decide +kernel)
private theorem u48_14_5 : Slice9R s48 48 48 14 49 52 := certify9R (by decide +kernel)
private theorem u48_14_6 : Slice9R s48 48 48 14 52 82 := certify9R (by decide +kernel)
private theorem u48_14_7 : Slice9R s48 48 48 14 82 85 := certify9R (by decide +kernel)
private theorem u48_14_8 : Slice9R s48 48 48 14 85 117 := certify9R (by decide +kernel)
private theorem u48_14_9 : Slice9R s48 48 48 14 117 120 := certify9R (by decide +kernel)
private theorem u48_14_10 : Slice9R s48 48 48 14 120 153 := certify9R (by decide +kernel)
private theorem u48_14_11 : Slice9R s48 48 48 14 153 188 := certify9R (by decide +kernel)
private theorem u48_14_12 : Slice9R s48 48 48 14 188 290 := certify9R (by decide +kernel)
private theorem u48_14_13 : Slice9R s48 48 48 14 290 364 := certify9R (by decide +kernel)
private theorem u48_14_14 : Slice9R s48 48 48 14 364 576 := certify9R (by decide +kernel)
private theorem u48_14_15 : Slice9R s48 48 48 14 576 1296 := certify9R (by decide +kernel)
private theorem run48_14 : Slice9R s48 48 48 14 0 1296 := (link9R (link9R (link9R (link9R u48_14_0 u48_14_1) (link9R u48_14_2 u48_14_3)) (link9R (link9R u48_14_4 u48_14_5) (link9R u48_14_6 u48_14_7))) (link9R (link9R (link9R u48_14_8 u48_14_9) (link9R u48_14_10 u48_14_11)) (link9R (link9R u48_14_12 u48_14_13) (link9R u48_14_14 u48_14_15))))
private theorem u48_15_0 : Slice9R s48 48 48 15 0 12 := certify9R (by decide +kernel)
private theorem u48_15_1 : Slice9R s48 48 48 15 12 15 := certify9R (by decide +kernel)
private theorem u48_15_2 : Slice9R s48 48 48 15 15 18 := certify9R (by decide +kernel)
private theorem u48_15_3 : Slice9R s48 48 48 15 18 46 := certify9R (by decide +kernel)
private theorem u48_15_4 : Slice9R s48 48 48 15 46 49 := certify9R (by decide +kernel)
private theorem u48_15_5 : Slice9R s48 48 48 15 49 77 := certify9R (by decide +kernel)
private theorem u48_15_6 : Slice9R s48 48 48 15 77 83 := certify9R (by decide +kernel)
private theorem u48_15_7 : Slice9R s48 48 48 15 83 113 := certify9R (by decide +kernel)
private theorem u48_15_8 : Slice9R s48 48 48 15 113 118 := certify9R (by decide +kernel)
private theorem u48_15_9 : Slice9R s48 48 48 15 118 151 := certify9R (by decide +kernel)
private theorem u48_15_10 : Slice9R s48 48 48 15 151 186 := certify9R (by decide +kernel)
private theorem u48_15_11 : Slice9R s48 48 48 15 186 256 := certify9R (by decide +kernel)
private theorem u48_15_12 : Slice9R s48 48 48 15 256 361 := certify9R (by decide +kernel)
private theorem u48_15_13 : Slice9R s48 48 48 15 361 648 := certify9R (by decide +kernel)
private theorem u48_15_14 : Slice9R s48 48 48 15 648 1296 := certify9R (by decide +kernel)
private theorem run48_15 : Slice9R s48 48 48 15 0 1296 := (link9R (link9R (link9R u48_15_0 (link9R u48_15_1 u48_15_2)) (link9R (link9R u48_15_3 u48_15_4) (link9R u48_15_5 u48_15_6))) (link9R (link9R (link9R u48_15_7 u48_15_8) (link9R u48_15_9 u48_15_10)) (link9R (link9R u48_15_11 u48_15_12) (link9R u48_15_13 u48_15_14))))
private theorem u48_16_0 : Slice9R s48 48 48 16 0 11 := certify9R (by decide +kernel)
private theorem u48_16_1 : Slice9R s48 48 48 16 11 14 := certify9R (by decide +kernel)
private theorem u48_16_2 : Slice9R s48 48 48 16 14 40 := certify9R (by decide +kernel)
private theorem u48_16_3 : Slice9R s48 48 48 16 40 46 := certify9R (by decide +kernel)
private theorem u48_16_4 : Slice9R s48 48 48 16 46 49 := certify9R (by decide +kernel)
private theorem u48_16_5 : Slice9R s48 48 48 16 49 80 := certify9R (by decide +kernel)
private theorem u48_16_6 : Slice9R s48 48 48 16 80 83 := certify9R (by decide +kernel)
private theorem u48_16_7 : Slice9R s48 48 48 16 83 114 := certify9R (by decide +kernel)
private theorem u48_16_8 : Slice9R s48 48 48 16 114 118 := certify9R (by decide +kernel)
private theorem u48_16_9 : Slice9R s48 48 48 16 118 152 := certify9R (by decide +kernel)
private theorem u48_16_10 : Slice9R s48 48 48 16 152 220 := certify9R (by decide +kernel)
private theorem u48_16_11 : Slice9R s48 48 48 16 220 325 := certify9R (by decide +kernel)
private theorem u48_16_12 : Slice9R s48 48 48 16 325 1296 := certify9R (by decide +kernel)
private theorem run48_16 : Slice9R s48 48 48 16 0 1296 := (link9R (link9R (link9R u48_16_0 (link9R u48_16_1 u48_16_2)) (link9R u48_16_3 (link9R u48_16_4 u48_16_5))) (link9R (link9R u48_16_6 (link9R u48_16_7 u48_16_8)) (link9R (link9R u48_16_9 u48_16_10) (link9R u48_16_11 u48_16_12))))
private theorem u48_17_0 : Slice9R s48 48 48 17 0 10 := certify9R (by decide +kernel)
private theorem u48_17_1 : Slice9R s48 48 48 17 10 13 := certify9R (by decide +kernel)
private theorem u48_17_2 : Slice9R s48 48 48 17 13 43 := certify9R (by decide +kernel)
private theorem u48_17_3 : Slice9R s48 48 48 17 43 47 := certify9R (by decide +kernel)
private theorem u48_17_4 : Slice9R s48 48 48 17 47 75 := certify9R (by decide +kernel)
private theorem u48_17_5 : Slice9R s48 48 48 17 75 81 := certify9R (by decide +kernel)
private theorem u48_17_6 : Slice9R s48 48 48 17 81 112 := certify9R (by decide +kernel)
private theorem u48_17_7 : Slice9R s48 48 48 17 112 117 := certify9R (by decide +kernel)
private theorem u48_17_8 : Slice9R s48 48 48 17 117 151 := certify9R (by decide +kernel)
private theorem u48_17_9 : Slice9R s48 48 48 17 151 253 := certify9R (by decide +kernel)
private theorem u48_17_10 : Slice9R s48 48 48 17 253 396 := certify9R (by decide +kernel)
private theorem u48_17_11 : Slice9R s48 48 48 17 396 1296 := certify9R (by decide +kernel)
private theorem run48_17 : Slice9R s48 48 48 17 0 1296 := (link9R (link9R (link9R u48_17_0 (link9R u48_17_1 u48_17_2)) (link9R u48_17_3 (link9R u48_17_4 u48_17_5))) (link9R (link9R u48_17_6 (link9R u48_17_7 u48_17_8)) (link9R u48_17_9 (link9R u48_17_10 u48_17_11))))
private theorem u48_18_0 : Slice9R s48 48 48 18 0 9 := certify9R (by decide +kernel)
private theorem u48_18_1 : Slice9R s48 48 48 18 9 12 := certify9R (by decide +kernel)
private theorem u48_18_2 : Slice9R s48 48 48 18 12 42 := certify9R (by decide +kernel)
private theorem u48_18_3 : Slice9R s48 48 48 18 42 46 := certify9R (by decide +kernel)
private theorem u48_18_4 : Slice9R s48 48 48 18 46 75 := certify9R (by decide +kernel)
private theorem u48_18_5 : Slice9R s48 48 48 18 75 81 := certify9R (by decide +kernel)
private theorem u48_18_6 : Slice9R s48 48 48 18 81 114 := certify9R (by decide +kernel)
private theorem u48_18_7 : Slice9R s48 48 48 18 114 149 := certify9R (by decide +kernel)
private theorem u48_18_8 : Slice9R s48 48 48 18 149 220 := certify9R (by decide +kernel)
private theorem u48_18_9 : Slice9R s48 48 48 18 220 397 := certify9R (by decide +kernel)
private theorem u48_18_10 : Slice9R s48 48 48 18 397 1296 := certify9R (by decide +kernel)
private theorem run48_18 : Slice9R s48 48 48 18 0 1296 := (link9R (link9R (link9R u48_18_0 u48_18_1) (link9R u48_18_2 (link9R u48_18_3 u48_18_4))) (link9R (link9R u48_18_5 (link9R u48_18_6 u48_18_7)) (link9R u48_18_8 (link9R u48_18_9 u48_18_10))))
private theorem u48_19_0 : Slice9R s48 48 48 19 0 9 := certify9R (by decide +kernel)
private theorem u48_19_1 : Slice9R s48 48 48 19 9 12 := certify9R (by decide +kernel)
private theorem u48_19_2 : Slice9R s48 48 48 19 12 43 := certify9R (by decide +kernel)
private theorem u48_19_3 : Slice9R s48 48 48 19 43 46 := certify9R (by decide +kernel)
private theorem u48_19_4 : Slice9R s48 48 48 19 46 78 := certify9R (by decide +kernel)
private theorem u48_19_5 : Slice9R s48 48 48 19 78 110 := certify9R (by decide +kernel)
private theorem u48_19_6 : Slice9R s48 48 48 19 110 148 := certify9R (by decide +kernel)
private theorem u48_19_7 : Slice9R s48 48 48 19 148 254 := certify9R (by decide +kernel)
private theorem u48_19_8 : Slice9R s48 48 48 19 254 1296 := certify9R (by decide +kernel)
private theorem run48_19 : Slice9R s48 48 48 19 0 1296 := (link9R (link9R (link9R u48_19_0 u48_19_1) (link9R u48_19_2 u48_19_3)) (link9R (link9R u48_19_4 u48_19_5) (link9R u48_19_6 (link9R u48_19_7 u48_19_8))))
private theorem u48_20_0 : Slice9R s48 48 48 20 0 9 := certify9R (by decide +kernel)
private theorem u48_20_1 : Slice9R s48 48 48 20 9 39 := certify9R (by decide +kernel)
private theorem u48_20_2 : Slice9R s48 48 48 20 39 45 := certify9R (by decide +kernel)
private theorem u48_20_3 : Slice9R s48 48 48 20 45 77 := certify9R (by decide +kernel)
private theorem u48_20_4 : Slice9R s48 48 48 20 77 112 := certify9R (by decide +kernel)
private theorem u48_20_5 : Slice9R s48 48 48 20 112 183 := certify9R (by decide +kernel)
private theorem u48_20_6 : Slice9R s48 48 48 20 183 1296 := certify9R (by decide +kernel)
private theorem run48_20 : Slice9R s48 48 48 20 0 1296 := (link9R (link9R u48_20_0 (link9R u48_20_1 u48_20_2)) (link9R (link9R u48_20_3 u48_20_4) (link9R u48_20_5 u48_20_6)))
private theorem u48_21_0 : Slice9R s48 48 48 21 0 8 := certify9R (by decide +kernel)
private theorem u48_21_1 : Slice9R s48 48 48 21 8 11 := certify9R (by decide +kernel)
private theorem u48_21_2 : Slice9R s48 48 48 21 11 43 := certify9R (by decide +kernel)
private theorem u48_21_3 : Slice9R s48 48 48 21 43 76 := certify9R (by decide +kernel)
private theorem u48_21_4 : Slice9R s48 48 48 21 76 112 := certify9R (by decide +kernel)
private theorem u48_21_5 : Slice9R s48 48 48 21 112 253 := certify9R (by decide +kernel)
private theorem u48_21_6 : Slice9R s48 48 48 21 253 1296 := certify9R (by decide +kernel)
private theorem run48_21 : Slice9R s48 48 48 21 0 1296 := (link9R (link9R u48_21_0 (link9R u48_21_1 u48_21_2)) (link9R (link9R u48_21_3 u48_21_4) (link9R u48_21_5 u48_21_6)))
private theorem u48_22_0 : Slice9R s48 48 48 22 0 8 := certify9R (by decide +kernel)
private theorem u48_22_1 : Slice9R s48 48 48 22 8 39 := certify9R (by decide +kernel)
private theorem u48_22_2 : Slice9R s48 48 48 22 39 44 := certify9R (by decide +kernel)
private theorem u48_22_3 : Slice9R s48 48 48 22 44 110 := certify9R (by decide +kernel)
private theorem u48_22_4 : Slice9R s48 48 48 22 110 289 := certify9R (by decide +kernel)
private theorem u48_22_5 : Slice9R s48 48 48 22 289 1296 := certify9R (by decide +kernel)
private theorem run48_22 : Slice9R s48 48 48 22 0 1296 := (link9R (link9R u48_22_0 (link9R u48_22_1 u48_22_2)) (link9R u48_22_3 (link9R u48_22_4 u48_22_5)))
private theorem u48_23_0 : Slice9R s48 48 48 23 0 8 := certify9R (by decide +kernel)
private theorem u48_23_1 : Slice9R s48 48 48 23 8 41 := certify9R (by decide +kernel)
private theorem u48_23_2 : Slice9R s48 48 48 23 41 77 := certify9R (by decide +kernel)
private theorem u48_23_3 : Slice9R s48 48 48 23 77 1296 := certify9R (by decide +kernel)
private theorem run48_23 : Slice9R s48 48 48 23 0 1296 := (link9R (link9R u48_23_0 u48_23_1) (link9R u48_23_2 u48_23_3))
private theorem u48_24_0 : Slice9R s48 48 48 24 0 8 := certify9R (by decide +kernel)
private theorem u48_24_1 : Slice9R s48 48 48 24 8 73 := certify9R (by decide +kernel)
private theorem u48_24_2 : Slice9R s48 48 48 24 73 1296 := certify9R (by decide +kernel)
private theorem run48_24 : Slice9R s48 48 48 24 0 1296 := (link9R u48_24_0 (link9R u48_24_1 u48_24_2))
private theorem u48_25_0 : Slice9R s48 48 48 25 0 38 := certify9R (by decide +kernel)
private theorem u48_25_1 : Slice9R s48 48 48 25 38 216 := certify9R (by decide +kernel)
private theorem u48_25_2 : Slice9R s48 48 48 25 216 1296 := certify9R (by decide +kernel)
private theorem run48_25 : Slice9R s48 48 48 25 0 1296 := (link9R u48_25_0 (link9R u48_25_1 u48_25_2))
private theorem u48_26_0 : Slice9R s48 48 48 26 0 40 := certify9R (by decide +kernel)
private theorem u48_26_1 : Slice9R s48 48 48 26 40 1296 := certify9R (by decide +kernel)
private theorem run48_26 : Slice9R s48 48 48 26 0 1296 := (link9R u48_26_0 u48_26_1)
private theorem u48_27_0 : Slice9R s48 48 48 27 0 1296 := certify9R (by decide +kernel)
private theorem run48_27 : Slice9R s48 48 48 27 0 1296 := u48_27_0
private theorem u48_28_0 : Slice9R s48 48 48 28 0 1296 := certify9R (by decide +kernel)
private theorem run48_28 : Slice9R s48 48 48 28 0 1296 := u48_28_0
private theorem u48_29_0 : Slice9R s48 48 48 29 0 1296 := certify9R (by decide +kernel)
private theorem run48_29 : Slice9R s48 48 48 29 0 1296 := u48_29_0
private theorem u48_30_0 : Slice9R s48 48 48 30 0 1296 := certify9R (by decide +kernel)
private theorem run48_30 : Slice9R s48 48 48 30 0 1296 := u48_30_0
private theorem u48_31_0 : Slice9R s48 48 48 31 0 1296 := certify9R (by decide +kernel)
private theorem run48_31 : Slice9R s48 48 48 31 0 1296 := u48_31_0
private theorem u48_32_0 : Slice9R s48 48 48 32 0 1296 := certify9R (by decide +kernel)
private theorem run48_32 : Slice9R s48 48 48 32 0 1296 := u48_32_0
theorem full48 : Full9R s48 48 48 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run48_7
  by_cases e8 : q = 8
  · subst q; exact run48_8
  by_cases e9 : q = 9
  · subst q; exact run48_9
  by_cases e10 : q = 10
  · subst q; exact run48_10
  by_cases e11 : q = 11
  · subst q; exact run48_11
  by_cases e12 : q = 12
  · subst q; exact run48_12
  by_cases e13 : q = 13
  · subst q; exact run48_13
  by_cases e14 : q = 14
  · subst q; exact run48_14
  by_cases e15 : q = 15
  · subst q; exact run48_15
  by_cases e16 : q = 16
  · subst q; exact run48_16
  by_cases e17 : q = 17
  · subst q; exact run48_17
  by_cases e18 : q = 18
  · subst q; exact run48_18
  by_cases e19 : q = 19
  · subst q; exact run48_19
  by_cases e20 : q = 20
  · subst q; exact run48_20
  by_cases e21 : q = 21
  · subst q; exact run48_21
  by_cases e22 : q = 22
  · subst q; exact run48_22
  by_cases e23 : q = 23
  · subst q; exact run48_23
  by_cases e24 : q = 24
  · subst q; exact run48_24
  by_cases e25 : q = 25
  · subst q; exact run48_25
  by_cases e26 : q = 26
  · subst q; exact run48_26
  by_cases e27 : q = 27
  · subst q; exact run48_27
  by_cases e28 : q = 28
  · subst q; exact run48_28
  by_cases e29 : q = 29
  · subst q; exact run48_29
  by_cases e30 : q = 30
  · subst q; exact run48_30
  by_cases e31 : q = 31
  · subst q; exact run48_31
  by_cases e32 : q = 32
  · subst q; exact run48_32
  omega
end E612.Odd.Keel.Low
