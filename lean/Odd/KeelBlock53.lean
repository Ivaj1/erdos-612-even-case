import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s53 : Stream := keelInput% 53 53 ".lake/keel/53-53.bin"
theorem grid53 : grid 53 = true := by decide +kernel
theorem page53 : pages s53 53 53 = true := by decide +kernel
theorem cap53 : SharpR s53 53 53 := by unfold SharpR; decide +kernel
private theorem u53_7_0 : Slice9R s53 53 53 7 0 1296 := certify9R (by decide +kernel)
private theorem run53_7 : Slice9R s53 53 53 7 0 1296 := u53_7_0
private theorem u53_8_0 : Slice9R s53 53 53 8 0 1296 := certify9R (by decide +kernel)
private theorem run53_8 : Slice9R s53 53 53 8 0 1296 := u53_8_0
private theorem u53_9_0 : Slice9R s53 53 53 9 0 63 := certify9R (by decide +kernel)
private theorem u53_9_1 : Slice9R s53 53 53 9 63 1009 := certify9R (by decide +kernel)
private theorem u53_9_2 : Slice9R s53 53 53 9 1009 1296 := certify9R (by decide +kernel)
private theorem run53_9 : Slice9R s53 53 53 9 0 1296 := (link9R u53_9_0 (link9R u53_9_1 u53_9_2))
private theorem u53_10_0 : Slice9R s53 53 53 10 0 25 := certify9R (by decide +kernel)
private theorem u53_10_1 : Slice9R s53 53 53 10 25 55 := certify9R (by decide +kernel)
private theorem u53_10_2 : Slice9R s53 53 53 10 55 61 := certify9R (by decide +kernel)
private theorem u53_10_3 : Slice9R s53 53 53 10 61 93 := certify9R (by decide +kernel)
private theorem u53_10_4 : Slice9R s53 53 53 10 93 127 := certify9R (by decide +kernel)
private theorem u53_10_5 : Slice9R s53 53 53 10 127 651 := certify9R (by decide +kernel)
private theorem u53_10_6 : Slice9R s53 53 53 10 651 972 := certify9R (by decide +kernel)
private theorem u53_10_7 : Slice9R s53 53 53 10 972 1296 := certify9R (by decide +kernel)
private theorem run53_10 : Slice9R s53 53 53 10 0 1296 := (link9R (link9R (link9R u53_10_0 u53_10_1) (link9R u53_10_2 u53_10_3)) (link9R (link9R u53_10_4 u53_10_5) (link9R u53_10_6 u53_10_7)))
private theorem u53_11_0 : Slice9R s53 53 53 11 0 20 := certify9R (by decide +kernel)
private theorem u53_11_1 : Slice9R s53 53 53 11 20 24 := certify9R (by decide +kernel)
private theorem u53_11_2 : Slice9R s53 53 53 11 24 51 := certify9R (by decide +kernel)
private theorem u53_11_3 : Slice9R s53 53 53 11 51 55 := certify9R (by decide +kernel)
private theorem u53_11_4 : Slice9R s53 53 53 11 55 59 := certify9R (by decide +kernel)
private theorem u53_11_5 : Slice9R s53 53 53 11 59 89 := certify9R (by decide +kernel)
private theorem u53_11_6 : Slice9R s53 53 53 11 89 93 := certify9R (by decide +kernel)
private theorem u53_11_7 : Slice9R s53 53 53 11 93 125 := certify9R (by decide +kernel)
private theorem u53_11_8 : Slice9R s53 53 53 11 125 159 := certify9R (by decide +kernel)
private theorem u53_11_9 : Slice9R s53 53 53 11 159 579 := certify9R (by decide +kernel)
private theorem u53_11_10 : Slice9R s53 53 53 11 579 758 := certify9R (by decide +kernel)
private theorem u53_11_11 : Slice9R s53 53 53 11 758 1296 := certify9R (by decide +kernel)
private theorem run53_11 : Slice9R s53 53 53 11 0 1296 := (link9R (link9R (link9R u53_11_0 (link9R u53_11_1 u53_11_2)) (link9R u53_11_3 (link9R u53_11_4 u53_11_5))) (link9R (link9R u53_11_6 (link9R u53_11_7 u53_11_8)) (link9R u53_11_9 (link9R u53_11_10 u53_11_11))))
private theorem u53_12_0 : Slice9R s53 53 53 12 0 17 := certify9R (by decide +kernel)
private theorem u53_12_1 : Slice9R s53 53 53 12 17 20 := certify9R (by decide +kernel)
private theorem u53_12_2 : Slice9R s53 53 53 12 20 23 := certify9R (by decide +kernel)
private theorem u53_12_3 : Slice9R s53 53 53 12 23 50 := certify9R (by decide +kernel)
private theorem u53_12_4 : Slice9R s53 53 53 12 50 53 := certify9R (by decide +kernel)
private theorem u53_12_5 : Slice9R s53 53 53 12 53 56 := certify9R (by decide +kernel)
private theorem u53_12_6 : Slice9R s53 53 53 12 56 86 := certify9R (by decide +kernel)
private theorem u53_12_7 : Slice9R s53 53 53 12 86 89 := certify9R (by decide +kernel)
private theorem u53_12_8 : Slice9R s53 53 53 12 89 120 := certify9R (by decide +kernel)
private theorem u53_12_9 : Slice9R s53 53 53 12 120 124 := certify9R (by decide +kernel)
private theorem u53_12_10 : Slice9R s53 53 53 12 124 157 := certify9R (by decide +kernel)
private theorem u53_12_11 : Slice9R s53 53 53 12 157 435 := certify9R (by decide +kernel)
private theorem u53_12_12 : Slice9R s53 53 53 12 435 579 := certify9R (by decide +kernel)
private theorem u53_12_13 : Slice9R s53 53 53 12 579 1296 := certify9R (by decide +kernel)
private theorem run53_12 : Slice9R s53 53 53 12 0 1296 := (link9R (link9R (link9R u53_12_0 (link9R u53_12_1 u53_12_2)) (link9R (link9R u53_12_3 u53_12_4) (link9R u53_12_5 u53_12_6))) (link9R (link9R u53_12_7 (link9R u53_12_8 u53_12_9)) (link9R (link9R u53_12_10 u53_12_11) (link9R u53_12_12 u53_12_13))))
private theorem u53_13_0 : Slice9R s53 53 53 13 0 16 := certify9R (by decide +kernel)
private theorem u53_13_1 : Slice9R s53 53 53 13 16 19 := certify9R (by decide +kernel)
private theorem u53_13_2 : Slice9R s53 53 53 13 19 22 := certify9R (by decide +kernel)
private theorem u53_13_3 : Slice9R s53 53 53 13 22 50 := certify9R (by decide +kernel)
private theorem u53_13_4 : Slice9R s53 53 53 13 50 53 := certify9R (by decide +kernel)
private theorem u53_13_5 : Slice9R s53 53 53 13 53 83 := certify9R (by decide +kernel)
private theorem u53_13_6 : Slice9R s53 53 53 13 83 86 := certify9R (by decide +kernel)
private theorem u53_13_7 : Slice9R s53 53 53 13 86 118 := certify9R (by decide +kernel)
private theorem u53_13_8 : Slice9R s53 53 53 13 118 121 := certify9R (by decide +kernel)
private theorem u53_13_9 : Slice9R s53 53 53 13 121 155 := certify9R (by decide +kernel)
private theorem u53_13_10 : Slice9R s53 53 53 13 155 293 := certify9R (by decide +kernel)
private theorem u53_13_11 : Slice9R s53 53 53 13 293 471 := certify9R (by decide +kernel)
private theorem u53_13_12 : Slice9R s53 53 53 13 471 1296 := certify9R (by decide +kernel)
private theorem run53_13 : Slice9R s53 53 53 13 0 1296 := (link9R (link9R (link9R u53_13_0 (link9R u53_13_1 u53_13_2)) (link9R u53_13_3 (link9R u53_13_4 u53_13_5))) (link9R (link9R u53_13_6 (link9R u53_13_7 u53_13_8)) (link9R (link9R u53_13_9 u53_13_10) (link9R u53_13_11 u53_13_12))))
private theorem u53_14_0 : Slice9R s53 53 53 14 0 13 := certify9R (by decide +kernel)
private theorem u53_14_1 : Slice9R s53 53 53 14 13 16 := certify9R (by decide +kernel)
private theorem u53_14_2 : Slice9R s53 53 53 14 16 19 := certify9R (by decide +kernel)
private theorem u53_14_3 : Slice9R s53 53 53 14 19 46 := certify9R (by decide +kernel)
private theorem u53_14_4 : Slice9R s53 53 53 14 46 49 := certify9R (by decide +kernel)
private theorem u53_14_5 : Slice9R s53 53 53 14 49 52 := certify9R (by decide +kernel)
private theorem u53_14_6 : Slice9R s53 53 53 14 52 81 := certify9R (by decide +kernel)
private theorem u53_14_7 : Slice9R s53 53 53 14 81 84 := certify9R (by decide +kernel)
private theorem u53_14_8 : Slice9R s53 53 53 14 84 111 := certify9R (by decide +kernel)
private theorem u53_14_9 : Slice9R s53 53 53 14 111 119 := certify9R (by decide +kernel)
private theorem u53_14_10 : Slice9R s53 53 53 14 119 152 := certify9R (by decide +kernel)
private theorem u53_14_11 : Slice9R s53 53 53 14 152 186 := certify9R (by decide +kernel)
private theorem u53_14_12 : Slice9R s53 53 53 14 186 253 := certify9R (by decide +kernel)
private theorem u53_14_13 : Slice9R s53 53 53 14 253 328 := certify9R (by decide +kernel)
private theorem u53_14_14 : Slice9R s53 53 53 14 328 469 := certify9R (by decide +kernel)
private theorem u53_14_15 : Slice9R s53 53 53 14 469 1296 := certify9R (by decide +kernel)
private theorem run53_14 : Slice9R s53 53 53 14 0 1296 := (link9R (link9R (link9R (link9R u53_14_0 u53_14_1) (link9R u53_14_2 u53_14_3)) (link9R (link9R u53_14_4 u53_14_5) (link9R u53_14_6 u53_14_7))) (link9R (link9R (link9R u53_14_8 u53_14_9) (link9R u53_14_10 u53_14_11)) (link9R (link9R u53_14_12 u53_14_13) (link9R u53_14_14 u53_14_15))))
private theorem u53_15_0 : Slice9R s53 53 53 15 0 11 := certify9R (by decide +kernel)
private theorem u53_15_1 : Slice9R s53 53 53 15 11 14 := certify9R (by decide +kernel)
private theorem u53_15_2 : Slice9R s53 53 53 15 14 17 := certify9R (by decide +kernel)
private theorem u53_15_3 : Slice9R s53 53 53 15 17 44 := certify9R (by decide +kernel)
private theorem u53_15_4 : Slice9R s53 53 53 15 44 48 := certify9R (by decide +kernel)
private theorem u53_15_5 : Slice9R s53 53 53 15 48 51 := certify9R (by decide +kernel)
private theorem u53_15_6 : Slice9R s53 53 53 15 51 81 := certify9R (by decide +kernel)
private theorem u53_15_7 : Slice9R s53 53 53 15 81 84 := certify9R (by decide +kernel)
private theorem u53_15_8 : Slice9R s53 53 53 15 84 115 := certify9R (by decide +kernel)
private theorem u53_15_9 : Slice9R s53 53 53 15 115 119 := certify9R (by decide +kernel)
private theorem u53_15_10 : Slice9R s53 53 53 15 119 152 := certify9R (by decide +kernel)
private theorem u53_15_11 : Slice9R s53 53 53 15 152 186 := certify9R (by decide +kernel)
private theorem u53_15_12 : Slice9R s53 53 53 15 186 256 := certify9R (by decide +kernel)
private theorem u53_15_13 : Slice9R s53 53 53 15 256 328 := certify9R (by decide +kernel)
private theorem u53_15_14 : Slice9R s53 53 53 15 328 505 := certify9R (by decide +kernel)
private theorem u53_15_15 : Slice9R s53 53 53 15 505 1296 := certify9R (by decide +kernel)
private theorem run53_15 : Slice9R s53 53 53 15 0 1296 := (link9R (link9R (link9R (link9R u53_15_0 u53_15_1) (link9R u53_15_2 u53_15_3)) (link9R (link9R u53_15_4 u53_15_5) (link9R u53_15_6 u53_15_7))) (link9R (link9R (link9R u53_15_8 u53_15_9) (link9R u53_15_10 u53_15_11)) (link9R (link9R u53_15_12 u53_15_13) (link9R u53_15_14 u53_15_15))))
private theorem u53_16_0 : Slice9R s53 53 53 16 0 10 := certify9R (by decide +kernel)
private theorem u53_16_1 : Slice9R s53 53 53 16 10 13 := certify9R (by decide +kernel)
private theorem u53_16_2 : Slice9R s53 53 53 16 13 16 := certify9R (by decide +kernel)
private theorem u53_16_3 : Slice9R s53 53 53 16 16 44 := certify9R (by decide +kernel)
private theorem u53_16_4 : Slice9R s53 53 53 16 44 47 := certify9R (by decide +kernel)
private theorem u53_16_5 : Slice9R s53 53 53 16 47 73 := certify9R (by decide +kernel)
private theorem u53_16_6 : Slice9R s53 53 53 16 73 81 := certify9R (by decide +kernel)
private theorem u53_16_7 : Slice9R s53 53 53 16 81 84 := certify9R (by decide +kernel)
private theorem u53_16_8 : Slice9R s53 53 53 16 84 115 := certify9R (by decide +kernel)
private theorem u53_16_9 : Slice9R s53 53 53 16 115 118 := certify9R (by decide +kernel)
private theorem u53_16_10 : Slice9R s53 53 53 16 118 151 := certify9R (by decide +kernel)
private theorem u53_16_11 : Slice9R s53 53 53 16 151 186 := certify9R (by decide +kernel)
private theorem u53_16_12 : Slice9R s53 53 53 16 186 256 := certify9R (by decide +kernel)
private theorem u53_16_13 : Slice9R s53 53 53 16 256 363 := certify9R (by decide +kernel)
private theorem u53_16_14 : Slice9R s53 53 53 16 363 1296 := certify9R (by decide +kernel)
private theorem run53_16 : Slice9R s53 53 53 16 0 1296 := (link9R (link9R (link9R u53_16_0 (link9R u53_16_1 u53_16_2)) (link9R (link9R u53_16_3 u53_16_4) (link9R u53_16_5 u53_16_6))) (link9R (link9R (link9R u53_16_7 u53_16_8) (link9R u53_16_9 u53_16_10)) (link9R (link9R u53_16_11 u53_16_12) (link9R u53_16_13 u53_16_14))))
private theorem u53_17_0 : Slice9R s53 53 53 17 0 9 := certify9R (by decide +kernel)
private theorem u53_17_1 : Slice9R s53 53 53 17 9 12 := certify9R (by decide +kernel)
private theorem u53_17_2 : Slice9R s53 53 53 17 12 37 := certify9R (by decide +kernel)
private theorem u53_17_3 : Slice9R s53 53 53 17 37 45 := certify9R (by decide +kernel)
private theorem u53_17_4 : Slice9R s53 53 53 17 45 48 := certify9R (by decide +kernel)
private theorem u53_17_5 : Slice9R s53 53 53 17 48 78 := certify9R (by decide +kernel)
private theorem u53_17_6 : Slice9R s53 53 53 17 78 82 := certify9R (by decide +kernel)
private theorem u53_17_7 : Slice9R s53 53 53 17 82 113 := certify9R (by decide +kernel)
private theorem u53_17_8 : Slice9R s53 53 53 17 113 117 := certify9R (by decide +kernel)
private theorem u53_17_9 : Slice9R s53 53 53 17 117 151 := certify9R (by decide +kernel)
private theorem u53_17_10 : Slice9R s53 53 53 17 151 220 := certify9R (by decide +kernel)
private theorem u53_17_11 : Slice9R s53 53 53 17 220 327 := certify9R (by decide +kernel)
private theorem u53_17_12 : Slice9R s53 53 53 17 327 1296 := certify9R (by decide +kernel)
private theorem run53_17 : Slice9R s53 53 53 17 0 1296 := (link9R (link9R (link9R u53_17_0 (link9R u53_17_1 u53_17_2)) (link9R u53_17_3 (link9R u53_17_4 u53_17_5))) (link9R (link9R u53_17_6 (link9R u53_17_7 u53_17_8)) (link9R (link9R u53_17_9 u53_17_10) (link9R u53_17_11 u53_17_12))))
private theorem u53_18_0 : Slice9R s53 53 53 18 0 9 := certify9R (by decide +kernel)
private theorem u53_18_1 : Slice9R s53 53 53 18 9 12 := certify9R (by decide +kernel)
private theorem u53_18_2 : Slice9R s53 53 53 18 12 41 := certify9R (by decide +kernel)
private theorem u53_18_3 : Slice9R s53 53 53 18 41 45 := certify9R (by decide +kernel)
private theorem u53_18_4 : Slice9R s53 53 53 18 45 48 := certify9R (by decide +kernel)
private theorem u53_18_5 : Slice9R s53 53 53 18 48 79 := certify9R (by decide +kernel)
private theorem u53_18_6 : Slice9R s53 53 53 18 79 82 := certify9R (by decide +kernel)
private theorem u53_18_7 : Slice9R s53 53 53 18 82 115 := certify9R (by decide +kernel)
private theorem u53_18_8 : Slice9R s53 53 53 18 115 150 := certify9R (by decide +kernel)
private theorem u53_18_9 : Slice9R s53 53 53 18 150 253 := certify9R (by decide +kernel)
private theorem u53_18_10 : Slice9R s53 53 53 18 253 397 := certify9R (by decide +kernel)
private theorem u53_18_11 : Slice9R s53 53 53 18 397 1296 := certify9R (by decide +kernel)
private theorem run53_18 : Slice9R s53 53 53 18 0 1296 := (link9R (link9R (link9R u53_18_0 (link9R u53_18_1 u53_18_2)) (link9R u53_18_3 (link9R u53_18_4 u53_18_5))) (link9R (link9R u53_18_6 (link9R u53_18_7 u53_18_8)) (link9R u53_18_9 (link9R u53_18_10 u53_18_11))))
private theorem u53_19_0 : Slice9R s53 53 53 19 0 9 := certify9R (by decide +kernel)
private theorem u53_19_1 : Slice9R s53 53 53 19 9 12 := certify9R (by decide +kernel)
private theorem u53_19_2 : Slice9R s53 53 53 19 12 43 := certify9R (by decide +kernel)
private theorem u53_19_3 : Slice9R s53 53 53 19 43 46 := certify9R (by decide +kernel)
private theorem u53_19_4 : Slice9R s53 53 53 19 46 77 := certify9R (by decide +kernel)
private theorem u53_19_5 : Slice9R s53 53 53 19 77 81 := certify9R (by decide +kernel)
private theorem u53_19_6 : Slice9R s53 53 53 19 81 114 := certify9R (by decide +kernel)
private theorem u53_19_7 : Slice9R s53 53 53 19 114 180 := certify9R (by decide +kernel)
private theorem u53_19_8 : Slice9R s53 53 53 19 180 289 := certify9R (by decide +kernel)
private theorem u53_19_9 : Slice9R s53 53 53 19 289 1296 := certify9R (by decide +kernel)
private theorem run53_19 : Slice9R s53 53 53 19 0 1296 := (link9R (link9R (link9R u53_19_0 u53_19_1) (link9R u53_19_2 (link9R u53_19_3 u53_19_4))) (link9R (link9R u53_19_5 u53_19_6) (link9R u53_19_7 (link9R u53_19_8 u53_19_9))))
private theorem u53_20_0 : Slice9R s53 53 53 20 0 8 := certify9R (by decide +kernel)
private theorem u53_20_1 : Slice9R s53 53 53 20 8 11 := certify9R (by decide +kernel)
private theorem u53_20_2 : Slice9R s53 53 53 20 11 43 := certify9R (by decide +kernel)
private theorem u53_20_3 : Slice9R s53 53 53 20 43 46 := certify9R (by decide +kernel)
private theorem u53_20_4 : Slice9R s53 53 53 20 46 78 := certify9R (by decide +kernel)
private theorem u53_20_5 : Slice9R s53 53 53 20 78 112 := certify9R (by decide +kernel)
private theorem u53_20_6 : Slice9R s53 53 53 20 112 182 := certify9R (by decide +kernel)
private theorem u53_20_7 : Slice9R s53 53 53 20 182 360 := certify9R (by decide +kernel)
private theorem u53_20_8 : Slice9R s53 53 53 20 360 1296 := certify9R (by decide +kernel)
private theorem run53_20 : Slice9R s53 53 53 20 0 1296 := (link9R (link9R (link9R u53_20_0 u53_20_1) (link9R u53_20_2 u53_20_3)) (link9R (link9R u53_20_4 u53_20_5) (link9R u53_20_6 (link9R u53_20_7 u53_20_8))))
private theorem u53_21_0 : Slice9R s53 53 53 21 0 8 := certify9R (by decide +kernel)
private theorem u53_21_1 : Slice9R s53 53 53 21 8 11 := certify9R (by decide +kernel)
private theorem u53_21_2 : Slice9R s53 53 53 21 11 43 := certify9R (by decide +kernel)
private theorem u53_21_3 : Slice9R s53 53 53 21 43 75 := certify9R (by decide +kernel)
private theorem u53_21_4 : Slice9R s53 53 53 21 75 111 := certify9R (by decide +kernel)
private theorem u53_21_5 : Slice9R s53 53 53 21 111 217 := certify9R (by decide +kernel)
private theorem u53_21_6 : Slice9R s53 53 53 21 217 1296 := certify9R (by decide +kernel)
private theorem run53_21 : Slice9R s53 53 53 21 0 1296 := (link9R (link9R u53_21_0 (link9R u53_21_1 u53_21_2)) (link9R (link9R u53_21_3 u53_21_4) (link9R u53_21_5 u53_21_6)))
private theorem u53_22_0 : Slice9R s53 53 53 22 0 8 := certify9R (by decide +kernel)
private theorem u53_22_1 : Slice9R s53 53 53 22 8 38 := certify9R (by decide +kernel)
private theorem u53_22_2 : Slice9R s53 53 53 22 38 44 := certify9R (by decide +kernel)
private theorem u53_22_3 : Slice9R s53 53 53 22 44 78 := certify9R (by decide +kernel)
private theorem u53_22_4 : Slice9R s53 53 53 22 78 182 := certify9R (by decide +kernel)
private theorem u53_22_5 : Slice9R s53 53 53 22 182 1296 := certify9R (by decide +kernel)
private theorem run53_22 : Slice9R s53 53 53 22 0 1296 := (link9R (link9R u53_22_0 (link9R u53_22_1 u53_22_2)) (link9R u53_22_3 (link9R u53_22_4 u53_22_5)))
private theorem u53_23_0 : Slice9R s53 53 53 23 0 8 := certify9R (by decide +kernel)
private theorem u53_23_1 : Slice9R s53 53 53 23 8 41 := certify9R (by decide +kernel)
private theorem u53_23_2 : Slice9R s53 53 53 23 41 76 := certify9R (by decide +kernel)
private theorem u53_23_3 : Slice9R s53 53 53 23 76 252 := certify9R (by decide +kernel)
private theorem u53_23_4 : Slice9R s53 53 53 23 252 1296 := certify9R (by decide +kernel)
private theorem run53_23 : Slice9R s53 53 53 23 0 1296 := (link9R (link9R u53_23_0 u53_23_1) (link9R u53_23_2 (link9R u53_23_3 u53_23_4)))
private theorem u53_24_0 : Slice9R s53 53 53 24 0 8 := certify9R (by decide +kernel)
private theorem u53_24_1 : Slice9R s53 53 53 24 8 42 := certify9R (by decide +kernel)
private theorem u53_24_2 : Slice9R s53 53 53 24 42 216 := certify9R (by decide +kernel)
private theorem u53_24_3 : Slice9R s53 53 53 24 216 1296 := certify9R (by decide +kernel)
private theorem run53_24 : Slice9R s53 53 53 24 0 1296 := (link9R (link9R u53_24_0 u53_24_1) (link9R u53_24_2 u53_24_3))
private theorem u53_25_0 : Slice9R s53 53 53 25 0 36 := certify9R (by decide +kernel)
private theorem u53_25_1 : Slice9R s53 53 53 25 36 145 := certify9R (by decide +kernel)
private theorem u53_25_2 : Slice9R s53 53 53 25 145 1296 := certify9R (by decide +kernel)
private theorem run53_25 : Slice9R s53 53 53 25 0 1296 := (link9R u53_25_0 (link9R u53_25_1 u53_25_2))
private theorem u53_26_0 : Slice9R s53 53 53 26 0 40 := certify9R (by decide +kernel)
private theorem u53_26_1 : Slice9R s53 53 53 26 40 1296 := certify9R (by decide +kernel)
private theorem run53_26 : Slice9R s53 53 53 26 0 1296 := (link9R u53_26_0 u53_26_1)
private theorem u53_27_0 : Slice9R s53 53 53 27 0 180 := certify9R (by decide +kernel)
private theorem u53_27_1 : Slice9R s53 53 53 27 180 1296 := certify9R (by decide +kernel)
private theorem run53_27 : Slice9R s53 53 53 27 0 1296 := (link9R u53_27_0 u53_27_1)
private theorem u53_28_0 : Slice9R s53 53 53 28 0 1296 := certify9R (by decide +kernel)
private theorem run53_28 : Slice9R s53 53 53 28 0 1296 := u53_28_0
private theorem u53_29_0 : Slice9R s53 53 53 29 0 1296 := certify9R (by decide +kernel)
private theorem run53_29 : Slice9R s53 53 53 29 0 1296 := u53_29_0
private theorem u53_30_0 : Slice9R s53 53 53 30 0 1296 := certify9R (by decide +kernel)
private theorem run53_30 : Slice9R s53 53 53 30 0 1296 := u53_30_0
private theorem u53_31_0 : Slice9R s53 53 53 31 0 1296 := certify9R (by decide +kernel)
private theorem run53_31 : Slice9R s53 53 53 31 0 1296 := u53_31_0
private theorem u53_32_0 : Slice9R s53 53 53 32 0 1296 := certify9R (by decide +kernel)
private theorem run53_32 : Slice9R s53 53 53 32 0 1296 := u53_32_0
theorem full53 : Full9R s53 53 53 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run53_7
  by_cases e8 : q = 8
  · subst q; exact run53_8
  by_cases e9 : q = 9
  · subst q; exact run53_9
  by_cases e10 : q = 10
  · subst q; exact run53_10
  by_cases e11 : q = 11
  · subst q; exact run53_11
  by_cases e12 : q = 12
  · subst q; exact run53_12
  by_cases e13 : q = 13
  · subst q; exact run53_13
  by_cases e14 : q = 14
  · subst q; exact run53_14
  by_cases e15 : q = 15
  · subst q; exact run53_15
  by_cases e16 : q = 16
  · subst q; exact run53_16
  by_cases e17 : q = 17
  · subst q; exact run53_17
  by_cases e18 : q = 18
  · subst q; exact run53_18
  by_cases e19 : q = 19
  · subst q; exact run53_19
  by_cases e20 : q = 20
  · subst q; exact run53_20
  by_cases e21 : q = 21
  · subst q; exact run53_21
  by_cases e22 : q = 22
  · subst q; exact run53_22
  by_cases e23 : q = 23
  · subst q; exact run53_23
  by_cases e24 : q = 24
  · subst q; exact run53_24
  by_cases e25 : q = 25
  · subst q; exact run53_25
  by_cases e26 : q = 26
  · subst q; exact run53_26
  by_cases e27 : q = 27
  · subst q; exact run53_27
  by_cases e28 : q = 28
  · subst q; exact run53_28
  by_cases e29 : q = 29
  · subst q; exact run53_29
  by_cases e30 : q = 30
  · subst q; exact run53_30
  by_cases e31 : q = 31
  · subst q; exact run53_31
  by_cases e32 : q = 32
  · subst q; exact run53_32
  omega
end E612.Odd.Keel.Low
