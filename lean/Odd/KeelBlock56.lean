import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s56 : Stream := keelInput% 56 56 ".lake/keel/56-56.bin"
theorem grid56 : grid 56 = true := by decide +kernel
theorem page56 : pages s56 56 56 = true := by decide +kernel
theorem cap56 : SharpR s56 56 56 := by unfold SharpR; decide +kernel
private theorem u56_7_0 : Slice9R s56 56 56 7 0 1296 := certify9R (by decide +kernel)
private theorem run56_7 : Slice9R s56 56 56 7 0 1296 := u56_7_0
private theorem u56_8_0 : Slice9R s56 56 56 8 0 1296 := certify9R (by decide +kernel)
private theorem run56_8 : Slice9R s56 56 56 8 0 1296 := u56_8_0
private theorem u56_9_0 : Slice9R s56 56 56 9 0 61 := certify9R (by decide +kernel)
private theorem u56_9_1 : Slice9R s56 56 56 9 61 902 := certify9R (by decide +kernel)
private theorem u56_9_2 : Slice9R s56 56 56 9 902 1296 := certify9R (by decide +kernel)
private theorem run56_9 : Slice9R s56 56 56 9 0 1296 := (link9R u56_9_0 (link9R u56_9_1 u56_9_2))
private theorem u56_10_0 : Slice9R s56 56 56 10 0 24 := certify9R (by decide +kernel)
private theorem u56_10_1 : Slice9R s56 56 56 10 24 29 := certify9R (by decide +kernel)
private theorem u56_10_2 : Slice9R s56 56 56 10 29 58 := certify9R (by decide +kernel)
private theorem u56_10_3 : Slice9R s56 56 56 10 58 89 := certify9R (by decide +kernel)
private theorem u56_10_4 : Slice9R s56 56 56 10 89 95 := certify9R (by decide +kernel)
private theorem u56_10_5 : Slice9R s56 56 56 10 95 160 := certify9R (by decide +kernel)
private theorem u56_10_6 : Slice9R s56 56 56 10 160 722 := certify9R (by decide +kernel)
private theorem u56_10_7 : Slice9R s56 56 56 10 722 1296 := certify9R (by decide +kernel)
private theorem run56_10 : Slice9R s56 56 56 10 0 1296 := (link9R (link9R (link9R u56_10_0 u56_10_1) (link9R u56_10_2 u56_10_3)) (link9R (link9R u56_10_4 u56_10_5) (link9R u56_10_6 u56_10_7)))
private theorem u56_11_0 : Slice9R s56 56 56 11 0 20 := certify9R (by decide +kernel)
private theorem u56_11_1 : Slice9R s56 56 56 11 20 24 := certify9R (by decide +kernel)
private theorem u56_11_2 : Slice9R s56 56 56 11 24 51 := certify9R (by decide +kernel)
private theorem u56_11_3 : Slice9R s56 56 56 11 51 55 := certify9R (by decide +kernel)
private theorem u56_11_4 : Slice9R s56 56 56 11 55 59 := certify9R (by decide +kernel)
private theorem u56_11_5 : Slice9R s56 56 56 11 59 88 := certify9R (by decide +kernel)
private theorem u56_11_6 : Slice9R s56 56 56 11 88 92 := certify9R (by decide +kernel)
private theorem u56_11_7 : Slice9R s56 56 56 11 92 124 := certify9R (by decide +kernel)
private theorem u56_11_8 : Slice9R s56 56 56 11 124 158 := certify9R (by decide +kernel)
private theorem u56_11_9 : Slice9R s56 56 56 11 158 544 := certify9R (by decide +kernel)
private theorem u56_11_10 : Slice9R s56 56 56 11 544 722 := certify9R (by decide +kernel)
private theorem u56_11_11 : Slice9R s56 56 56 11 722 1296 := certify9R (by decide +kernel)
private theorem run56_11 : Slice9R s56 56 56 11 0 1296 := (link9R (link9R (link9R u56_11_0 (link9R u56_11_1 u56_11_2)) (link9R u56_11_3 (link9R u56_11_4 u56_11_5))) (link9R (link9R u56_11_6 (link9R u56_11_7 u56_11_8)) (link9R u56_11_9 (link9R u56_11_10 u56_11_11))))
private theorem u56_12_0 : Slice9R s56 56 56 12 0 17 := certify9R (by decide +kernel)
private theorem u56_12_1 : Slice9R s56 56 56 12 17 20 := certify9R (by decide +kernel)
private theorem u56_12_2 : Slice9R s56 56 56 12 20 23 := certify9R (by decide +kernel)
private theorem u56_12_3 : Slice9R s56 56 56 12 23 50 := certify9R (by decide +kernel)
private theorem u56_12_4 : Slice9R s56 56 56 12 50 53 := certify9R (by decide +kernel)
private theorem u56_12_5 : Slice9R s56 56 56 12 53 56 := certify9R (by decide +kernel)
private theorem u56_12_6 : Slice9R s56 56 56 12 56 85 := certify9R (by decide +kernel)
private theorem u56_12_7 : Slice9R s56 56 56 12 85 88 := certify9R (by decide +kernel)
private theorem u56_12_8 : Slice9R s56 56 56 12 88 91 := certify9R (by decide +kernel)
private theorem u56_12_9 : Slice9R s56 56 56 12 91 122 := certify9R (by decide +kernel)
private theorem u56_12_10 : Slice9R s56 56 56 12 122 155 := certify9R (by decide +kernel)
private theorem u56_12_11 : Slice9R s56 56 56 12 155 224 := certify9R (by decide +kernel)
private theorem u56_12_12 : Slice9R s56 56 56 12 224 506 := certify9R (by decide +kernel)
private theorem u56_12_13 : Slice9R s56 56 56 12 506 685 := certify9R (by decide +kernel)
private theorem u56_12_14 : Slice9R s56 56 56 12 685 1296 := certify9R (by decide +kernel)
private theorem run56_12 : Slice9R s56 56 56 12 0 1296 := (link9R (link9R (link9R u56_12_0 (link9R u56_12_1 u56_12_2)) (link9R (link9R u56_12_3 u56_12_4) (link9R u56_12_5 u56_12_6))) (link9R (link9R (link9R u56_12_7 u56_12_8) (link9R u56_12_9 u56_12_10)) (link9R (link9R u56_12_11 u56_12_12) (link9R u56_12_13 u56_12_14))))
private theorem u56_13_0 : Slice9R s56 56 56 13 0 16 := certify9R (by decide +kernel)
private theorem u56_13_1 : Slice9R s56 56 56 13 16 19 := certify9R (by decide +kernel)
private theorem u56_13_2 : Slice9R s56 56 56 13 19 22 := certify9R (by decide +kernel)
private theorem u56_13_3 : Slice9R s56 56 56 13 22 50 := certify9R (by decide +kernel)
private theorem u56_13_4 : Slice9R s56 56 56 13 50 53 := certify9R (by decide +kernel)
private theorem u56_13_5 : Slice9R s56 56 56 13 53 83 := certify9R (by decide +kernel)
private theorem u56_13_6 : Slice9R s56 56 56 13 83 86 := certify9R (by decide +kernel)
private theorem u56_13_7 : Slice9R s56 56 56 13 86 118 := certify9R (by decide +kernel)
private theorem u56_13_8 : Slice9R s56 56 56 13 118 121 := certify9R (by decide +kernel)
private theorem u56_13_9 : Slice9R s56 56 56 13 121 155 := certify9R (by decide +kernel)
private theorem u56_13_10 : Slice9R s56 56 56 13 155 258 := certify9R (by decide +kernel)
private theorem u56_13_11 : Slice9R s56 56 56 13 258 435 := certify9R (by decide +kernel)
private theorem u56_13_12 : Slice9R s56 56 56 13 435 685 := certify9R (by decide +kernel)
private theorem u56_13_13 : Slice9R s56 56 56 13 685 1296 := certify9R (by decide +kernel)
private theorem run56_13 : Slice9R s56 56 56 13 0 1296 := (link9R (link9R (link9R u56_13_0 (link9R u56_13_1 u56_13_2)) (link9R (link9R u56_13_3 u56_13_4) (link9R u56_13_5 u56_13_6))) (link9R (link9R u56_13_7 (link9R u56_13_8 u56_13_9)) (link9R (link9R u56_13_10 u56_13_11) (link9R u56_13_12 u56_13_13))))
private theorem u56_14_0 : Slice9R s56 56 56 14 0 13 := certify9R (by decide +kernel)
private theorem u56_14_1 : Slice9R s56 56 56 14 13 15 := certify9R (by decide +kernel)
private theorem u56_14_2 : Slice9R s56 56 56 14 15 17 := certify9R (by decide +kernel)
private theorem u56_14_3 : Slice9R s56 56 56 14 17 19 := certify9R (by decide +kernel)
private theorem u56_14_4 : Slice9R s56 56 56 14 19 46 := certify9R (by decide +kernel)
private theorem u56_14_5 : Slice9R s56 56 56 14 46 49 := certify9R (by decide +kernel)
private theorem u56_14_6 : Slice9R s56 56 56 14 49 51 := certify9R (by decide +kernel)
private theorem u56_14_7 : Slice9R s56 56 56 14 51 53 := certify9R (by decide +kernel)
private theorem u56_14_8 : Slice9R s56 56 56 14 53 82 := certify9R (by decide +kernel)
private theorem u56_14_9 : Slice9R s56 56 56 14 82 85 := certify9R (by decide +kernel)
private theorem u56_14_10 : Slice9R s56 56 56 14 85 116 := certify9R (by decide +kernel)
private theorem u56_14_11 : Slice9R s56 56 56 14 116 119 := certify9R (by decide +kernel)
private theorem u56_14_12 : Slice9R s56 56 56 14 119 151 := certify9R (by decide +kernel)
private theorem u56_14_13 : Slice9R s56 56 56 14 151 183 := certify9R (by decide +kernel)
private theorem u56_14_14 : Slice9R s56 56 56 14 183 222 := certify9R (by decide +kernel)
private theorem u56_14_15 : Slice9R s56 56 56 14 222 324 := certify9R (by decide +kernel)
private theorem u56_14_16 : Slice9R s56 56 56 14 324 433 := certify9R (by decide +kernel)
private theorem u56_14_17 : Slice9R s56 56 56 14 433 1296 := certify9R (by decide +kernel)
private theorem run56_14 : Slice9R s56 56 56 14 0 1296 := (link9R (link9R (link9R (link9R u56_14_0 u56_14_1) (link9R u56_14_2 u56_14_3)) (link9R (link9R u56_14_4 u56_14_5) (link9R u56_14_6 (link9R u56_14_7 u56_14_8)))) (link9R (link9R (link9R u56_14_9 u56_14_10) (link9R u56_14_11 u56_14_12)) (link9R (link9R u56_14_13 u56_14_14) (link9R u56_14_15 (link9R u56_14_16 u56_14_17)))))
private theorem u56_15_0 : Slice9R s56 56 56 15 0 11 := certify9R (by decide +kernel)
private theorem u56_15_1 : Slice9R s56 56 56 15 11 13 := certify9R (by decide +kernel)
private theorem u56_15_2 : Slice9R s56 56 56 15 13 15 := certify9R (by decide +kernel)
private theorem u56_15_3 : Slice9R s56 56 56 15 15 17 := certify9R (by decide +kernel)
private theorem u56_15_4 : Slice9R s56 56 56 15 17 43 := certify9R (by decide +kernel)
private theorem u56_15_5 : Slice9R s56 56 56 15 43 47 := certify9R (by decide +kernel)
private theorem u56_15_6 : Slice9R s56 56 56 15 47 49 := certify9R (by decide +kernel)
private theorem u56_15_7 : Slice9R s56 56 56 15 49 51 := certify9R (by decide +kernel)
private theorem u56_15_8 : Slice9R s56 56 56 15 51 81 := certify9R (by decide +kernel)
private theorem u56_15_9 : Slice9R s56 56 56 15 81 84 := certify9R (by decide +kernel)
private theorem u56_15_10 : Slice9R s56 56 56 15 84 114 := certify9R (by decide +kernel)
private theorem u56_15_11 : Slice9R s56 56 56 15 114 118 := certify9R (by decide +kernel)
private theorem u56_15_12 : Slice9R s56 56 56 15 118 150 := certify9R (by decide +kernel)
private theorem u56_15_13 : Slice9R s56 56 56 15 150 183 := certify9R (by decide +kernel)
private theorem u56_15_14 : Slice9R s56 56 56 15 183 221 := certify9R (by decide +kernel)
private theorem u56_15_15 : Slice9R s56 56 56 15 221 292 := certify9R (by decide +kernel)
private theorem u56_15_16 : Slice9R s56 56 56 15 292 398 := certify9R (by decide +kernel)
private theorem u56_15_17 : Slice9R s56 56 56 15 398 1296 := certify9R (by decide +kernel)
private theorem run56_15 : Slice9R s56 56 56 15 0 1296 := (link9R (link9R (link9R (link9R u56_15_0 u56_15_1) (link9R u56_15_2 u56_15_3)) (link9R (link9R u56_15_4 u56_15_5) (link9R u56_15_6 (link9R u56_15_7 u56_15_8)))) (link9R (link9R (link9R u56_15_9 u56_15_10) (link9R u56_15_11 u56_15_12)) (link9R (link9R u56_15_13 u56_15_14) (link9R u56_15_15 (link9R u56_15_16 u56_15_17)))))
private theorem u56_16_0 : Slice9R s56 56 56 16 0 10 := certify9R (by decide +kernel)
private theorem u56_16_1 : Slice9R s56 56 56 16 10 12 := certify9R (by decide +kernel)
private theorem u56_16_2 : Slice9R s56 56 56 16 12 14 := certify9R (by decide +kernel)
private theorem u56_16_3 : Slice9R s56 56 56 16 14 16 := certify9R (by decide +kernel)
private theorem u56_16_4 : Slice9R s56 56 56 16 16 44 := certify9R (by decide +kernel)
private theorem u56_16_5 : Slice9R s56 56 56 16 44 47 := certify9R (by decide +kernel)
private theorem u56_16_6 : Slice9R s56 56 56 16 47 49 := certify9R (by decide +kernel)
private theorem u56_16_7 : Slice9R s56 56 56 16 49 80 := certify9R (by decide +kernel)
private theorem u56_16_8 : Slice9R s56 56 56 16 80 83 := certify9R (by decide +kernel)
private theorem u56_16_9 : Slice9R s56 56 56 16 83 113 := certify9R (by decide +kernel)
private theorem u56_16_10 : Slice9R s56 56 56 16 113 117 := certify9R (by decide +kernel)
private theorem u56_16_11 : Slice9R s56 56 56 16 117 150 := certify9R (by decide +kernel)
private theorem u56_16_12 : Slice9R s56 56 56 16 150 185 := certify9R (by decide +kernel)
private theorem u56_16_13 : Slice9R s56 56 56 16 185 254 := certify9R (by decide +kernel)
private theorem u56_16_14 : Slice9R s56 56 56 16 254 327 := certify9R (by decide +kernel)
private theorem u56_16_15 : Slice9R s56 56 56 16 327 540 := certify9R (by decide +kernel)
private theorem u56_16_16 : Slice9R s56 56 56 16 540 1296 := certify9R (by decide +kernel)
private theorem run56_16 : Slice9R s56 56 56 16 0 1296 := (link9R (link9R (link9R (link9R u56_16_0 u56_16_1) (link9R u56_16_2 u56_16_3)) (link9R (link9R u56_16_4 u56_16_5) (link9R u56_16_6 u56_16_7))) (link9R (link9R (link9R u56_16_8 u56_16_9) (link9R u56_16_10 u56_16_11)) (link9R (link9R u56_16_12 u56_16_13) (link9R u56_16_14 (link9R u56_16_15 u56_16_16)))))
private theorem u56_17_0 : Slice9R s56 56 56 17 0 9 := certify9R (by decide +kernel)
private theorem u56_17_1 : Slice9R s56 56 56 17 9 12 := certify9R (by decide +kernel)
private theorem u56_17_2 : Slice9R s56 56 56 17 12 14 := certify9R (by decide +kernel)
private theorem u56_17_3 : Slice9R s56 56 56 17 14 44 := certify9R (by decide +kernel)
private theorem u56_17_4 : Slice9R s56 56 56 17 44 47 := certify9R (by decide +kernel)
private theorem u56_17_5 : Slice9R s56 56 56 17 47 77 := certify9R (by decide +kernel)
private theorem u56_17_6 : Slice9R s56 56 56 17 77 81 := certify9R (by decide +kernel)
private theorem u56_17_7 : Slice9R s56 56 56 17 81 109 := certify9R (by decide +kernel)
private theorem u56_17_8 : Slice9R s56 56 56 17 109 116 := certify9R (by decide +kernel)
private theorem u56_17_9 : Slice9R s56 56 56 17 116 149 := certify9R (by decide +kernel)
private theorem u56_17_10 : Slice9R s56 56 56 17 149 185 := certify9R (by decide +kernel)
private theorem u56_17_11 : Slice9R s56 56 56 17 185 288 := certify9R (by decide +kernel)
private theorem u56_17_12 : Slice9R s56 56 56 17 288 432 := certify9R (by decide +kernel)
private theorem u56_17_13 : Slice9R s56 56 56 17 432 1296 := certify9R (by decide +kernel)
private theorem run56_17 : Slice9R s56 56 56 17 0 1296 := (link9R (link9R (link9R u56_17_0 (link9R u56_17_1 u56_17_2)) (link9R (link9R u56_17_3 u56_17_4) (link9R u56_17_5 u56_17_6))) (link9R (link9R u56_17_7 (link9R u56_17_8 u56_17_9)) (link9R (link9R u56_17_10 u56_17_11) (link9R u56_17_12 u56_17_13))))
private theorem u56_18_0 : Slice9R s56 56 56 18 0 9 := certify9R (by decide +kernel)
private theorem u56_18_1 : Slice9R s56 56 56 18 9 11 := certify9R (by decide +kernel)
private theorem u56_18_2 : Slice9R s56 56 56 18 11 13 := certify9R (by decide +kernel)
private theorem u56_18_3 : Slice9R s56 56 56 18 13 43 := certify9R (by decide +kernel)
private theorem u56_18_4 : Slice9R s56 56 56 18 43 46 := certify9R (by decide +kernel)
private theorem u56_18_5 : Slice9R s56 56 56 18 46 48 := certify9R (by decide +kernel)
private theorem u56_18_6 : Slice9R s56 56 56 18 48 79 := certify9R (by decide +kernel)
private theorem u56_18_7 : Slice9R s56 56 56 18 79 82 := certify9R (by decide +kernel)
private theorem u56_18_8 : Slice9R s56 56 56 18 82 114 := certify9R (by decide +kernel)
private theorem u56_18_9 : Slice9R s56 56 56 18 114 148 := certify9R (by decide +kernel)
private theorem u56_18_10 : Slice9R s56 56 56 18 148 218 := certify9R (by decide +kernel)
private theorem u56_18_11 : Slice9R s56 56 56 18 218 325 := certify9R (by decide +kernel)
private theorem u56_18_12 : Slice9R s56 56 56 18 325 1296 := certify9R (by decide +kernel)
private theorem run56_18 : Slice9R s56 56 56 18 0 1296 := (link9R (link9R (link9R u56_18_0 (link9R u56_18_1 u56_18_2)) (link9R u56_18_3 (link9R u56_18_4 u56_18_5))) (link9R (link9R u56_18_6 (link9R u56_18_7 u56_18_8)) (link9R (link9R u56_18_9 u56_18_10) (link9R u56_18_11 u56_18_12))))
private theorem u56_19_0 : Slice9R s56 56 56 19 0 8 := certify9R (by decide +kernel)
private theorem u56_19_1 : Slice9R s56 56 56 19 8 11 := certify9R (by decide +kernel)
private theorem u56_19_2 : Slice9R s56 56 56 19 11 41 := certify9R (by decide +kernel)
private theorem u56_19_3 : Slice9R s56 56 56 19 41 45 := certify9R (by decide +kernel)
private theorem u56_19_4 : Slice9R s56 56 56 19 45 47 := certify9R (by decide +kernel)
private theorem u56_19_5 : Slice9R s56 56 56 19 47 78 := certify9R (by decide +kernel)
private theorem u56_19_6 : Slice9R s56 56 56 19 78 81 := certify9R (by decide +kernel)
private theorem u56_19_7 : Slice9R s56 56 56 19 81 114 := certify9R (by decide +kernel)
private theorem u56_19_8 : Slice9R s56 56 56 19 114 149 := certify9R (by decide +kernel)
private theorem u56_19_9 : Slice9R s56 56 56 19 149 254 := certify9R (by decide +kernel)
private theorem u56_19_10 : Slice9R s56 56 56 19 254 1296 := certify9R (by decide +kernel)
private theorem run56_19 : Slice9R s56 56 56 19 0 1296 := (link9R (link9R (link9R u56_19_0 u56_19_1) (link9R u56_19_2 (link9R u56_19_3 u56_19_4))) (link9R (link9R u56_19_5 (link9R u56_19_6 u56_19_7)) (link9R u56_19_8 (link9R u56_19_9 u56_19_10))))
private theorem u56_20_0 : Slice9R s56 56 56 20 0 8 := certify9R (by decide +kernel)
private theorem u56_20_1 : Slice9R s56 56 56 20 8 11 := certify9R (by decide +kernel)
private theorem u56_20_2 : Slice9R s56 56 56 20 11 42 := certify9R (by decide +kernel)
private theorem u56_20_3 : Slice9R s56 56 56 20 42 45 := certify9R (by decide +kernel)
private theorem u56_20_4 : Slice9R s56 56 56 20 45 76 := certify9R (by decide +kernel)
private theorem u56_20_5 : Slice9R s56 56 56 20 76 80 := certify9R (by decide +kernel)
private theorem u56_20_6 : Slice9R s56 56 56 20 80 114 := certify9R (by decide +kernel)
private theorem u56_20_7 : Slice9R s56 56 56 20 114 218 := certify9R (by decide +kernel)
private theorem u56_20_8 : Slice9R s56 56 56 20 218 1296 := certify9R (by decide +kernel)
private theorem run56_20 : Slice9R s56 56 56 20 0 1296 := (link9R (link9R (link9R u56_20_0 u56_20_1) (link9R u56_20_2 u56_20_3)) (link9R (link9R u56_20_4 u56_20_5) (link9R u56_20_6 (link9R u56_20_7 u56_20_8))))
private theorem u56_21_0 : Slice9R s56 56 56 21 0 8 := certify9R (by decide +kernel)
private theorem u56_21_1 : Slice9R s56 56 56 21 8 11 := certify9R (by decide +kernel)
private theorem u56_21_2 : Slice9R s56 56 56 21 11 42 := certify9R (by decide +kernel)
private theorem u56_21_3 : Slice9R s56 56 56 21 42 45 := certify9R (by decide +kernel)
private theorem u56_21_4 : Slice9R s56 56 56 21 45 78 := certify9R (by decide +kernel)
private theorem u56_21_5 : Slice9R s56 56 56 21 78 113 := certify9R (by decide +kernel)
private theorem u56_21_6 : Slice9R s56 56 56 21 113 253 := certify9R (by decide +kernel)
private theorem u56_21_7 : Slice9R s56 56 56 21 253 1296 := certify9R (by decide +kernel)
private theorem run56_21 : Slice9R s56 56 56 21 0 1296 := (link9R (link9R (link9R u56_21_0 u56_21_1) (link9R u56_21_2 u56_21_3)) (link9R (link9R u56_21_4 u56_21_5) (link9R u56_21_6 u56_21_7)))
private theorem u56_22_0 : Slice9R s56 56 56 22 0 8 := certify9R (by decide +kernel)
private theorem u56_22_1 : Slice9R s56 56 56 22 8 10 := certify9R (by decide +kernel)
private theorem u56_22_2 : Slice9R s56 56 56 22 10 42 := certify9R (by decide +kernel)
private theorem u56_22_3 : Slice9R s56 56 56 22 42 75 := certify9R (by decide +kernel)
private theorem u56_22_4 : Slice9R s56 56 56 22 75 112 := certify9R (by decide +kernel)
private theorem u56_22_5 : Slice9R s56 56 56 22 112 324 := certify9R (by decide +kernel)
private theorem u56_22_6 : Slice9R s56 56 56 22 324 1296 := certify9R (by decide +kernel)
private theorem run56_22 : Slice9R s56 56 56 22 0 1296 := (link9R (link9R u56_22_0 (link9R u56_22_1 u56_22_2)) (link9R (link9R u56_22_3 u56_22_4) (link9R u56_22_5 u56_22_6)))
private theorem u56_23_0 : Slice9R s56 56 56 23 0 8 := certify9R (by decide +kernel)
private theorem u56_23_1 : Slice9R s56 56 56 23 8 40 := certify9R (by decide +kernel)
private theorem u56_23_2 : Slice9R s56 56 56 23 40 75 := certify9R (by decide +kernel)
private theorem u56_23_3 : Slice9R s56 56 56 23 75 182 := certify9R (by decide +kernel)
private theorem u56_23_4 : Slice9R s56 56 56 23 182 1296 := certify9R (by decide +kernel)
private theorem run56_23 : Slice9R s56 56 56 23 0 1296 := (link9R (link9R u56_23_0 u56_23_1) (link9R u56_23_2 (link9R u56_23_3 u56_23_4)))
private theorem u56_24_0 : Slice9R s56 56 56 24 0 7 := certify9R (by decide +kernel)
private theorem u56_24_1 : Slice9R s56 56 56 24 7 41 := certify9R (by decide +kernel)
private theorem u56_24_2 : Slice9R s56 56 56 24 41 144 := certify9R (by decide +kernel)
private theorem u56_24_3 : Slice9R s56 56 56 24 144 1296 := certify9R (by decide +kernel)
private theorem run56_24 : Slice9R s56 56 56 24 0 1296 := (link9R (link9R u56_24_0 u56_24_1) (link9R u56_24_2 u56_24_3))
private theorem u56_25_0 : Slice9R s56 56 56 25 0 7 := certify9R (by decide +kernel)
private theorem u56_25_1 : Slice9R s56 56 56 25 7 74 := certify9R (by decide +kernel)
private theorem u56_25_2 : Slice9R s56 56 56 25 74 1296 := certify9R (by decide +kernel)
private theorem run56_25 : Slice9R s56 56 56 25 0 1296 := (link9R u56_25_0 (link9R u56_25_1 u56_25_2))
private theorem u56_26_0 : Slice9R s56 56 56 26 0 39 := certify9R (by decide +kernel)
private theorem u56_26_1 : Slice9R s56 56 56 26 39 1296 := certify9R (by decide +kernel)
private theorem run56_26 : Slice9R s56 56 56 26 0 1296 := (link9R u56_26_0 u56_26_1)
private theorem u56_27_0 : Slice9R s56 56 56 27 0 144 := certify9R (by decide +kernel)
private theorem u56_27_1 : Slice9R s56 56 56 27 144 1296 := certify9R (by decide +kernel)
private theorem run56_27 : Slice9R s56 56 56 27 0 1296 := (link9R u56_27_0 u56_27_1)
private theorem u56_28_0 : Slice9R s56 56 56 28 0 1296 := certify9R (by decide +kernel)
private theorem run56_28 : Slice9R s56 56 56 28 0 1296 := u56_28_0
private theorem u56_29_0 : Slice9R s56 56 56 29 0 1296 := certify9R (by decide +kernel)
private theorem run56_29 : Slice9R s56 56 56 29 0 1296 := u56_29_0
private theorem u56_30_0 : Slice9R s56 56 56 30 0 1296 := certify9R (by decide +kernel)
private theorem run56_30 : Slice9R s56 56 56 30 0 1296 := u56_30_0
private theorem u56_31_0 : Slice9R s56 56 56 31 0 1296 := certify9R (by decide +kernel)
private theorem run56_31 : Slice9R s56 56 56 31 0 1296 := u56_31_0
private theorem u56_32_0 : Slice9R s56 56 56 32 0 1296 := certify9R (by decide +kernel)
private theorem run56_32 : Slice9R s56 56 56 32 0 1296 := u56_32_0
theorem full56 : Full9R s56 56 56 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run56_7
  by_cases e8 : q = 8
  · subst q; exact run56_8
  by_cases e9 : q = 9
  · subst q; exact run56_9
  by_cases e10 : q = 10
  · subst q; exact run56_10
  by_cases e11 : q = 11
  · subst q; exact run56_11
  by_cases e12 : q = 12
  · subst q; exact run56_12
  by_cases e13 : q = 13
  · subst q; exact run56_13
  by_cases e14 : q = 14
  · subst q; exact run56_14
  by_cases e15 : q = 15
  · subst q; exact run56_15
  by_cases e16 : q = 16
  · subst q; exact run56_16
  by_cases e17 : q = 17
  · subst q; exact run56_17
  by_cases e18 : q = 18
  · subst q; exact run56_18
  by_cases e19 : q = 19
  · subst q; exact run56_19
  by_cases e20 : q = 20
  · subst q; exact run56_20
  by_cases e21 : q = 21
  · subst q; exact run56_21
  by_cases e22 : q = 22
  · subst q; exact run56_22
  by_cases e23 : q = 23
  · subst q; exact run56_23
  by_cases e24 : q = 24
  · subst q; exact run56_24
  by_cases e25 : q = 25
  · subst q; exact run56_25
  by_cases e26 : q = 26
  · subst q; exact run56_26
  by_cases e27 : q = 27
  · subst q; exact run56_27
  by_cases e28 : q = 28
  · subst q; exact run56_28
  by_cases e29 : q = 29
  · subst q; exact run56_29
  by_cases e30 : q = 30
  · subst q; exact run56_30
  by_cases e31 : q = 31
  · subst q; exact run56_31
  by_cases e32 : q = 32
  · subst q; exact run56_32
  omega
end E612.Odd.Keel.Low
