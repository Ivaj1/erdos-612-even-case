import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s57 : Stream := keelInput% 57 57 ".lake/keel/57-57.bin"
theorem grid57 : grid 57 = true := by decide +kernel
theorem page57 : pages s57 57 57 = true := by decide +kernel
theorem cap57 : SharpR s57 57 57 := by unfold SharpR; decide +kernel
private theorem u57_7_0 : Slice9R s57 57 57 7 0 1296 := certify9R (by decide +kernel)
private theorem run57_7 : Slice9R s57 57 57 7 0 1296 := u57_7_0
private theorem u57_8_0 : Slice9R s57 57 57 8 0 1296 := certify9R (by decide +kernel)
private theorem run57_8 : Slice9R s57 57 57 8 0 1296 := u57_8_0
private theorem u57_9_0 : Slice9R s57 57 57 9 0 61 := certify9R (by decide +kernel)
private theorem u57_9_1 : Slice9R s57 57 57 9 61 902 := certify9R (by decide +kernel)
private theorem u57_9_2 : Slice9R s57 57 57 9 902 1296 := certify9R (by decide +kernel)
private theorem run57_9 : Slice9R s57 57 57 9 0 1296 := (link9R u57_9_0 (link9R u57_9_1 u57_9_2))
private theorem u57_10_0 : Slice9R s57 57 57 10 0 24 := certify9R (by decide +kernel)
private theorem u57_10_1 : Slice9R s57 57 57 10 24 29 := certify9R (by decide +kernel)
private theorem u57_10_2 : Slice9R s57 57 57 10 29 58 := certify9R (by decide +kernel)
private theorem u57_10_3 : Slice9R s57 57 57 10 58 89 := certify9R (by decide +kernel)
private theorem u57_10_4 : Slice9R s57 57 57 10 89 95 := certify9R (by decide +kernel)
private theorem u57_10_5 : Slice9R s57 57 57 10 95 159 := certify9R (by decide +kernel)
private theorem u57_10_6 : Slice9R s57 57 57 10 159 720 := certify9R (by decide +kernel)
private theorem u57_10_7 : Slice9R s57 57 57 10 720 1296 := certify9R (by decide +kernel)
private theorem run57_10 : Slice9R s57 57 57 10 0 1296 := (link9R (link9R (link9R u57_10_0 u57_10_1) (link9R u57_10_2 u57_10_3)) (link9R (link9R u57_10_4 u57_10_5) (link9R u57_10_6 u57_10_7)))
private theorem u57_11_0 : Slice9R s57 57 57 11 0 20 := certify9R (by decide +kernel)
private theorem u57_11_1 : Slice9R s57 57 57 11 20 24 := certify9R (by decide +kernel)
private theorem u57_11_2 : Slice9R s57 57 57 11 24 51 := certify9R (by decide +kernel)
private theorem u57_11_3 : Slice9R s57 57 57 11 51 55 := certify9R (by decide +kernel)
private theorem u57_11_4 : Slice9R s57 57 57 11 55 59 := certify9R (by decide +kernel)
private theorem u57_11_5 : Slice9R s57 57 57 11 59 88 := certify9R (by decide +kernel)
private theorem u57_11_6 : Slice9R s57 57 57 11 88 92 := certify9R (by decide +kernel)
private theorem u57_11_7 : Slice9R s57 57 57 11 92 124 := certify9R (by decide +kernel)
private theorem u57_11_8 : Slice9R s57 57 57 11 124 158 := certify9R (by decide +kernel)
private theorem u57_11_9 : Slice9R s57 57 57 11 158 544 := certify9R (by decide +kernel)
private theorem u57_11_10 : Slice9R s57 57 57 11 544 722 := certify9R (by decide +kernel)
private theorem u57_11_11 : Slice9R s57 57 57 11 722 1296 := certify9R (by decide +kernel)
private theorem run57_11 : Slice9R s57 57 57 11 0 1296 := (link9R (link9R (link9R u57_11_0 (link9R u57_11_1 u57_11_2)) (link9R u57_11_3 (link9R u57_11_4 u57_11_5))) (link9R (link9R u57_11_6 (link9R u57_11_7 u57_11_8)) (link9R u57_11_9 (link9R u57_11_10 u57_11_11))))
private theorem u57_12_0 : Slice9R s57 57 57 12 0 17 := certify9R (by decide +kernel)
private theorem u57_12_1 : Slice9R s57 57 57 12 17 20 := certify9R (by decide +kernel)
private theorem u57_12_2 : Slice9R s57 57 57 12 20 23 := certify9R (by decide +kernel)
private theorem u57_12_3 : Slice9R s57 57 57 12 23 50 := certify9R (by decide +kernel)
private theorem u57_12_4 : Slice9R s57 57 57 12 50 53 := certify9R (by decide +kernel)
private theorem u57_12_5 : Slice9R s57 57 57 12 53 56 := certify9R (by decide +kernel)
private theorem u57_12_6 : Slice9R s57 57 57 12 56 85 := certify9R (by decide +kernel)
private theorem u57_12_7 : Slice9R s57 57 57 12 85 88 := certify9R (by decide +kernel)
private theorem u57_12_8 : Slice9R s57 57 57 12 88 91 := certify9R (by decide +kernel)
private theorem u57_12_9 : Slice9R s57 57 57 12 91 122 := certify9R (by decide +kernel)
private theorem u57_12_10 : Slice9R s57 57 57 12 122 154 := certify9R (by decide +kernel)
private theorem u57_12_11 : Slice9R s57 57 57 12 154 189 := certify9R (by decide +kernel)
private theorem u57_12_12 : Slice9R s57 57 57 12 189 471 := certify9R (by decide +kernel)
private theorem u57_12_13 : Slice9R s57 57 57 12 471 614 := certify9R (by decide +kernel)
private theorem u57_12_14 : Slice9R s57 57 57 12 614 1296 := certify9R (by decide +kernel)
private theorem run57_12 : Slice9R s57 57 57 12 0 1296 := (link9R (link9R (link9R u57_12_0 (link9R u57_12_1 u57_12_2)) (link9R (link9R u57_12_3 u57_12_4) (link9R u57_12_5 u57_12_6))) (link9R (link9R (link9R u57_12_7 u57_12_8) (link9R u57_12_9 u57_12_10)) (link9R (link9R u57_12_11 u57_12_12) (link9R u57_12_13 u57_12_14))))
private theorem u57_13_0 : Slice9R s57 57 57 13 0 16 := certify9R (by decide +kernel)
private theorem u57_13_1 : Slice9R s57 57 57 13 16 18 := certify9R (by decide +kernel)
private theorem u57_13_2 : Slice9R s57 57 57 13 18 20 := certify9R (by decide +kernel)
private theorem u57_13_3 : Slice9R s57 57 57 13 20 22 := certify9R (by decide +kernel)
private theorem u57_13_4 : Slice9R s57 57 57 13 22 50 := certify9R (by decide +kernel)
private theorem u57_13_5 : Slice9R s57 57 57 13 50 52 := certify9R (by decide +kernel)
private theorem u57_13_6 : Slice9R s57 57 57 13 52 54 := certify9R (by decide +kernel)
private theorem u57_13_7 : Slice9R s57 57 57 13 54 84 := certify9R (by decide +kernel)
private theorem u57_13_8 : Slice9R s57 57 57 13 84 87 := certify9R (by decide +kernel)
private theorem u57_13_9 : Slice9R s57 57 57 13 87 119 := certify9R (by decide +kernel)
private theorem u57_13_10 : Slice9R s57 57 57 13 119 153 := certify9R (by decide +kernel)
private theorem u57_13_11 : Slice9R s57 57 57 13 153 189 := certify9R (by decide +kernel)
private theorem u57_13_12 : Slice9R s57 57 57 13 189 364 := certify9R (by decide +kernel)
private theorem u57_13_13 : Slice9R s57 57 57 13 364 542 := certify9R (by decide +kernel)
private theorem u57_13_14 : Slice9R s57 57 57 13 542 1296 := certify9R (by decide +kernel)
private theorem run57_13 : Slice9R s57 57 57 13 0 1296 := (link9R (link9R (link9R u57_13_0 (link9R u57_13_1 u57_13_2)) (link9R (link9R u57_13_3 u57_13_4) (link9R u57_13_5 u57_13_6))) (link9R (link9R (link9R u57_13_7 u57_13_8) (link9R u57_13_9 u57_13_10)) (link9R (link9R u57_13_11 u57_13_12) (link9R u57_13_13 u57_13_14))))
private theorem u57_14_0 : Slice9R s57 57 57 14 0 13 := certify9R (by decide +kernel)
private theorem u57_14_1 : Slice9R s57 57 57 14 13 15 := certify9R (by decide +kernel)
private theorem u57_14_2 : Slice9R s57 57 57 14 15 17 := certify9R (by decide +kernel)
private theorem u57_14_3 : Slice9R s57 57 57 14 17 19 := certify9R (by decide +kernel)
private theorem u57_14_4 : Slice9R s57 57 57 14 19 46 := certify9R (by decide +kernel)
private theorem u57_14_5 : Slice9R s57 57 57 14 46 49 := certify9R (by decide +kernel)
private theorem u57_14_6 : Slice9R s57 57 57 14 49 51 := certify9R (by decide +kernel)
private theorem u57_14_7 : Slice9R s57 57 57 14 51 53 := certify9R (by decide +kernel)
private theorem u57_14_8 : Slice9R s57 57 57 14 53 82 := certify9R (by decide +kernel)
private theorem u57_14_9 : Slice9R s57 57 57 14 82 85 := certify9R (by decide +kernel)
private theorem u57_14_10 : Slice9R s57 57 57 14 85 116 := certify9R (by decide +kernel)
private theorem u57_14_11 : Slice9R s57 57 57 14 116 119 := certify9R (by decide +kernel)
private theorem u57_14_12 : Slice9R s57 57 57 14 119 151 := certify9R (by decide +kernel)
private theorem u57_14_13 : Slice9R s57 57 57 14 151 182 := certify9R (by decide +kernel)
private theorem u57_14_14 : Slice9R s57 57 57 14 182 221 := certify9R (by decide +kernel)
private theorem u57_14_15 : Slice9R s57 57 57 14 221 293 := certify9R (by decide +kernel)
private theorem u57_14_16 : Slice9R s57 57 57 14 293 398 := certify9R (by decide +kernel)
private theorem u57_14_17 : Slice9R s57 57 57 14 398 613 := certify9R (by decide +kernel)
private theorem u57_14_18 : Slice9R s57 57 57 14 613 1296 := certify9R (by decide +kernel)
private theorem run57_14 : Slice9R s57 57 57 14 0 1296 := (link9R (link9R (link9R (link9R u57_14_0 u57_14_1) (link9R u57_14_2 u57_14_3)) (link9R (link9R u57_14_4 u57_14_5) (link9R u57_14_6 (link9R u57_14_7 u57_14_8)))) (link9R (link9R (link9R u57_14_9 u57_14_10) (link9R u57_14_11 (link9R u57_14_12 u57_14_13))) (link9R (link9R u57_14_14 u57_14_15) (link9R u57_14_16 (link9R u57_14_17 u57_14_18)))))
private theorem u57_15_0 : Slice9R s57 57 57 15 0 11 := certify9R (by decide +kernel)
private theorem u57_15_1 : Slice9R s57 57 57 15 11 13 := certify9R (by decide +kernel)
private theorem u57_15_2 : Slice9R s57 57 57 15 13 15 := certify9R (by decide +kernel)
private theorem u57_15_3 : Slice9R s57 57 57 15 15 17 := certify9R (by decide +kernel)
private theorem u57_15_4 : Slice9R s57 57 57 15 17 43 := certify9R (by decide +kernel)
private theorem u57_15_5 : Slice9R s57 57 57 15 43 47 := certify9R (by decide +kernel)
private theorem u57_15_6 : Slice9R s57 57 57 15 47 49 := certify9R (by decide +kernel)
private theorem u57_15_7 : Slice9R s57 57 57 15 49 51 := certify9R (by decide +kernel)
private theorem u57_15_8 : Slice9R s57 57 57 15 51 81 := certify9R (by decide +kernel)
private theorem u57_15_9 : Slice9R s57 57 57 15 81 84 := certify9R (by decide +kernel)
private theorem u57_15_10 : Slice9R s57 57 57 15 84 114 := certify9R (by decide +kernel)
private theorem u57_15_11 : Slice9R s57 57 57 15 114 118 := certify9R (by decide +kernel)
private theorem u57_15_12 : Slice9R s57 57 57 15 118 150 := certify9R (by decide +kernel)
private theorem u57_15_13 : Slice9R s57 57 57 15 150 183 := certify9R (by decide +kernel)
private theorem u57_15_14 : Slice9R s57 57 57 15 183 221 := certify9R (by decide +kernel)
private theorem u57_15_15 : Slice9R s57 57 57 15 221 292 := certify9R (by decide +kernel)
private theorem u57_15_16 : Slice9R s57 57 57 15 292 398 := certify9R (by decide +kernel)
private theorem u57_15_17 : Slice9R s57 57 57 15 398 1296 := certify9R (by decide +kernel)
private theorem run57_15 : Slice9R s57 57 57 15 0 1296 := (link9R (link9R (link9R (link9R u57_15_0 u57_15_1) (link9R u57_15_2 u57_15_3)) (link9R (link9R u57_15_4 u57_15_5) (link9R u57_15_6 (link9R u57_15_7 u57_15_8)))) (link9R (link9R (link9R u57_15_9 u57_15_10) (link9R u57_15_11 u57_15_12)) (link9R (link9R u57_15_13 u57_15_14) (link9R u57_15_15 (link9R u57_15_16 u57_15_17)))))
private theorem u57_16_0 : Slice9R s57 57 57 16 0 10 := certify9R (by decide +kernel)
private theorem u57_16_1 : Slice9R s57 57 57 16 10 12 := certify9R (by decide +kernel)
private theorem u57_16_2 : Slice9R s57 57 57 16 12 14 := certify9R (by decide +kernel)
private theorem u57_16_3 : Slice9R s57 57 57 16 14 16 := certify9R (by decide +kernel)
private theorem u57_16_4 : Slice9R s57 57 57 16 16 44 := certify9R (by decide +kernel)
private theorem u57_16_5 : Slice9R s57 57 57 16 44 47 := certify9R (by decide +kernel)
private theorem u57_16_6 : Slice9R s57 57 57 16 47 49 := certify9R (by decide +kernel)
private theorem u57_16_7 : Slice9R s57 57 57 16 49 80 := certify9R (by decide +kernel)
private theorem u57_16_8 : Slice9R s57 57 57 16 80 83 := certify9R (by decide +kernel)
private theorem u57_16_9 : Slice9R s57 57 57 16 83 113 := certify9R (by decide +kernel)
private theorem u57_16_10 : Slice9R s57 57 57 16 113 117 := certify9R (by decide +kernel)
private theorem u57_16_11 : Slice9R s57 57 57 16 117 149 := certify9R (by decide +kernel)
private theorem u57_16_12 : Slice9R s57 57 57 16 149 183 := certify9R (by decide +kernel)
private theorem u57_16_13 : Slice9R s57 57 57 16 183 221 := certify9R (by decide +kernel)
private theorem u57_16_14 : Slice9R s57 57 57 16 221 324 := certify9R (by decide +kernel)
private theorem u57_16_15 : Slice9R s57 57 57 16 324 434 := certify9R (by decide +kernel)
private theorem u57_16_16 : Slice9R s57 57 57 16 434 1296 := certify9R (by decide +kernel)
private theorem run57_16 : Slice9R s57 57 57 16 0 1296 := (link9R (link9R (link9R (link9R u57_16_0 u57_16_1) (link9R u57_16_2 u57_16_3)) (link9R (link9R u57_16_4 u57_16_5) (link9R u57_16_6 u57_16_7))) (link9R (link9R (link9R u57_16_8 u57_16_9) (link9R u57_16_10 u57_16_11)) (link9R (link9R u57_16_12 u57_16_13) (link9R u57_16_14 (link9R u57_16_15 u57_16_16)))))
private theorem u57_17_0 : Slice9R s57 57 57 17 0 9 := certify9R (by decide +kernel)
private theorem u57_17_1 : Slice9R s57 57 57 17 9 12 := certify9R (by decide +kernel)
private theorem u57_17_2 : Slice9R s57 57 57 17 12 14 := certify9R (by decide +kernel)
private theorem u57_17_3 : Slice9R s57 57 57 17 14 43 := certify9R (by decide +kernel)
private theorem u57_17_4 : Slice9R s57 57 57 17 43 46 := certify9R (by decide +kernel)
private theorem u57_17_5 : Slice9R s57 57 57 17 46 48 := certify9R (by decide +kernel)
private theorem u57_17_6 : Slice9R s57 57 57 17 48 79 := certify9R (by decide +kernel)
private theorem u57_17_7 : Slice9R s57 57 57 17 79 82 := certify9R (by decide +kernel)
private theorem u57_17_8 : Slice9R s57 57 57 17 82 113 := certify9R (by decide +kernel)
private theorem u57_17_9 : Slice9R s57 57 57 17 113 117 := certify9R (by decide +kernel)
private theorem u57_17_10 : Slice9R s57 57 57 17 117 151 := certify9R (by decide +kernel)
private theorem u57_17_11 : Slice9R s57 57 57 17 151 219 := certify9R (by decide +kernel)
private theorem u57_17_12 : Slice9R s57 57 57 17 219 324 := certify9R (by decide +kernel)
private theorem u57_17_13 : Slice9R s57 57 57 17 324 1296 := certify9R (by decide +kernel)
private theorem run57_17 : Slice9R s57 57 57 17 0 1296 := (link9R (link9R (link9R u57_17_0 (link9R u57_17_1 u57_17_2)) (link9R (link9R u57_17_3 u57_17_4) (link9R u57_17_5 u57_17_6))) (link9R (link9R u57_17_7 (link9R u57_17_8 u57_17_9)) (link9R (link9R u57_17_10 u57_17_11) (link9R u57_17_12 u57_17_13))))
private theorem u57_18_0 : Slice9R s57 57 57 18 0 9 := certify9R (by decide +kernel)
private theorem u57_18_1 : Slice9R s57 57 57 18 9 11 := certify9R (by decide +kernel)
private theorem u57_18_2 : Slice9R s57 57 57 18 11 13 := certify9R (by decide +kernel)
private theorem u57_18_3 : Slice9R s57 57 57 18 13 43 := certify9R (by decide +kernel)
private theorem u57_18_4 : Slice9R s57 57 57 18 43 46 := certify9R (by decide +kernel)
private theorem u57_18_5 : Slice9R s57 57 57 18 46 48 := certify9R (by decide +kernel)
private theorem u57_18_6 : Slice9R s57 57 57 18 48 79 := certify9R (by decide +kernel)
private theorem u57_18_7 : Slice9R s57 57 57 18 79 82 := certify9R (by decide +kernel)
private theorem u57_18_8 : Slice9R s57 57 57 18 82 114 := certify9R (by decide +kernel)
private theorem u57_18_9 : Slice9R s57 57 57 18 114 148 := certify9R (by decide +kernel)
private theorem u57_18_10 : Slice9R s57 57 57 18 148 217 := certify9R (by decide +kernel)
private theorem u57_18_11 : Slice9R s57 57 57 18 217 291 := certify9R (by decide +kernel)
private theorem u57_18_12 : Slice9R s57 57 57 18 291 1296 := certify9R (by decide +kernel)
private theorem run57_18 : Slice9R s57 57 57 18 0 1296 := (link9R (link9R (link9R u57_18_0 (link9R u57_18_1 u57_18_2)) (link9R u57_18_3 (link9R u57_18_4 u57_18_5))) (link9R (link9R u57_18_6 (link9R u57_18_7 u57_18_8)) (link9R (link9R u57_18_9 u57_18_10) (link9R u57_18_11 u57_18_12))))
private theorem u57_19_0 : Slice9R s57 57 57 19 0 8 := certify9R (by decide +kernel)
private theorem u57_19_1 : Slice9R s57 57 57 19 8 11 := certify9R (by decide +kernel)
private theorem u57_19_2 : Slice9R s57 57 57 19 11 41 := certify9R (by decide +kernel)
private theorem u57_19_3 : Slice9R s57 57 57 19 41 45 := certify9R (by decide +kernel)
private theorem u57_19_4 : Slice9R s57 57 57 19 45 47 := certify9R (by decide +kernel)
private theorem u57_19_5 : Slice9R s57 57 57 19 47 78 := certify9R (by decide +kernel)
private theorem u57_19_6 : Slice9R s57 57 57 19 78 81 := certify9R (by decide +kernel)
private theorem u57_19_7 : Slice9R s57 57 57 19 81 114 := certify9R (by decide +kernel)
private theorem u57_19_8 : Slice9R s57 57 57 19 114 149 := certify9R (by decide +kernel)
private theorem u57_19_9 : Slice9R s57 57 57 19 149 254 := certify9R (by decide +kernel)
private theorem u57_19_10 : Slice9R s57 57 57 19 254 1296 := certify9R (by decide +kernel)
private theorem run57_19 : Slice9R s57 57 57 19 0 1296 := (link9R (link9R (link9R u57_19_0 u57_19_1) (link9R u57_19_2 (link9R u57_19_3 u57_19_4))) (link9R (link9R u57_19_5 (link9R u57_19_6 u57_19_7)) (link9R u57_19_8 (link9R u57_19_9 u57_19_10))))
private theorem u57_20_0 : Slice9R s57 57 57 20 0 8 := certify9R (by decide +kernel)
private theorem u57_20_1 : Slice9R s57 57 57 20 8 11 := certify9R (by decide +kernel)
private theorem u57_20_2 : Slice9R s57 57 57 20 11 42 := certify9R (by decide +kernel)
private theorem u57_20_3 : Slice9R s57 57 57 20 42 45 := certify9R (by decide +kernel)
private theorem u57_20_4 : Slice9R s57 57 57 20 45 76 := certify9R (by decide +kernel)
private theorem u57_20_5 : Slice9R s57 57 57 20 76 80 := certify9R (by decide +kernel)
private theorem u57_20_6 : Slice9R s57 57 57 20 80 114 := certify9R (by decide +kernel)
private theorem u57_20_7 : Slice9R s57 57 57 20 114 218 := certify9R (by decide +kernel)
private theorem u57_20_8 : Slice9R s57 57 57 20 218 1296 := certify9R (by decide +kernel)
private theorem run57_20 : Slice9R s57 57 57 20 0 1296 := (link9R (link9R (link9R u57_20_0 u57_20_1) (link9R u57_20_2 u57_20_3)) (link9R (link9R u57_20_4 u57_20_5) (link9R u57_20_6 (link9R u57_20_7 u57_20_8))))
private theorem u57_21_0 : Slice9R s57 57 57 21 0 8 := certify9R (by decide +kernel)
private theorem u57_21_1 : Slice9R s57 57 57 21 8 10 := certify9R (by decide +kernel)
private theorem u57_21_2 : Slice9R s57 57 57 21 10 40 := certify9R (by decide +kernel)
private theorem u57_21_3 : Slice9R s57 57 57 21 40 44 := certify9R (by decide +kernel)
private theorem u57_21_4 : Slice9R s57 57 57 21 44 76 := certify9R (by decide +kernel)
private theorem u57_21_5 : Slice9R s57 57 57 21 76 111 := certify9R (by decide +kernel)
private theorem u57_21_6 : Slice9R s57 57 57 21 111 183 := certify9R (by decide +kernel)
private theorem u57_21_7 : Slice9R s57 57 57 21 183 1296 := certify9R (by decide +kernel)
private theorem run57_21 : Slice9R s57 57 57 21 0 1296 := (link9R (link9R (link9R u57_21_0 u57_21_1) (link9R u57_21_2 u57_21_3)) (link9R (link9R u57_21_4 u57_21_5) (link9R u57_21_6 u57_21_7)))
private theorem u57_22_0 : Slice9R s57 57 57 22 0 8 := certify9R (by decide +kernel)
private theorem u57_22_1 : Slice9R s57 57 57 22 8 10 := certify9R (by decide +kernel)
private theorem u57_22_2 : Slice9R s57 57 57 22 10 42 := certify9R (by decide +kernel)
private theorem u57_22_3 : Slice9R s57 57 57 22 42 75 := certify9R (by decide +kernel)
private theorem u57_22_4 : Slice9R s57 57 57 22 75 112 := certify9R (by decide +kernel)
private theorem u57_22_5 : Slice9R s57 57 57 22 112 324 := certify9R (by decide +kernel)
private theorem u57_22_6 : Slice9R s57 57 57 22 324 1296 := certify9R (by decide +kernel)
private theorem run57_22 : Slice9R s57 57 57 22 0 1296 := (link9R (link9R u57_22_0 (link9R u57_22_1 u57_22_2)) (link9R (link9R u57_22_3 u57_22_4) (link9R u57_22_5 u57_22_6)))
private theorem u57_23_0 : Slice9R s57 57 57 23 0 7 := certify9R (by decide +kernel)
private theorem u57_23_1 : Slice9R s57 57 57 23 7 38 := certify9R (by decide +kernel)
private theorem u57_23_2 : Slice9R s57 57 57 23 38 43 := certify9R (by decide +kernel)
private theorem u57_23_3 : Slice9R s57 57 57 23 43 110 := certify9R (by decide +kernel)
private theorem u57_23_4 : Slice9R s57 57 57 23 110 1296 := certify9R (by decide +kernel)
private theorem run57_23 : Slice9R s57 57 57 23 0 1296 := (link9R (link9R u57_23_0 u57_23_1) (link9R u57_23_2 (link9R u57_23_3 u57_23_4)))
private theorem u57_24_0 : Slice9R s57 57 57 24 0 7 := certify9R (by decide +kernel)
private theorem u57_24_1 : Slice9R s57 57 57 24 7 41 := certify9R (by decide +kernel)
private theorem u57_24_2 : Slice9R s57 57 57 24 41 110 := certify9R (by decide +kernel)
private theorem u57_24_3 : Slice9R s57 57 57 24 110 1296 := certify9R (by decide +kernel)
private theorem run57_24 : Slice9R s57 57 57 24 0 1296 := (link9R (link9R u57_24_0 u57_24_1) (link9R u57_24_2 u57_24_3))
private theorem u57_25_0 : Slice9R s57 57 57 25 0 7 := certify9R (by decide +kernel)
private theorem u57_25_1 : Slice9R s57 57 57 25 7 74 := certify9R (by decide +kernel)
private theorem u57_25_2 : Slice9R s57 57 57 25 74 1296 := certify9R (by decide +kernel)
private theorem run57_25 : Slice9R s57 57 57 25 0 1296 := (link9R u57_25_0 (link9R u57_25_1 u57_25_2))
private theorem u57_26_0 : Slice9R s57 57 57 26 0 39 := certify9R (by decide +kernel)
private theorem u57_26_1 : Slice9R s57 57 57 26 39 1296 := certify9R (by decide +kernel)
private theorem run57_26 : Slice9R s57 57 57 26 0 1296 := (link9R u57_26_0 u57_26_1)
private theorem u57_27_0 : Slice9R s57 57 57 27 0 109 := certify9R (by decide +kernel)
private theorem u57_27_1 : Slice9R s57 57 57 27 109 1296 := certify9R (by decide +kernel)
private theorem run57_27 : Slice9R s57 57 57 27 0 1296 := (link9R u57_27_0 u57_27_1)
private theorem u57_28_0 : Slice9R s57 57 57 28 0 1296 := certify9R (by decide +kernel)
private theorem run57_28 : Slice9R s57 57 57 28 0 1296 := u57_28_0
private theorem u57_29_0 : Slice9R s57 57 57 29 0 1296 := certify9R (by decide +kernel)
private theorem run57_29 : Slice9R s57 57 57 29 0 1296 := u57_29_0
private theorem u57_30_0 : Slice9R s57 57 57 30 0 1296 := certify9R (by decide +kernel)
private theorem run57_30 : Slice9R s57 57 57 30 0 1296 := u57_30_0
private theorem u57_31_0 : Slice9R s57 57 57 31 0 1296 := certify9R (by decide +kernel)
private theorem run57_31 : Slice9R s57 57 57 31 0 1296 := u57_31_0
private theorem u57_32_0 : Slice9R s57 57 57 32 0 1296 := certify9R (by decide +kernel)
private theorem run57_32 : Slice9R s57 57 57 32 0 1296 := u57_32_0
theorem full57 : Full9R s57 57 57 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run57_7
  by_cases e8 : q = 8
  · subst q; exact run57_8
  by_cases e9 : q = 9
  · subst q; exact run57_9
  by_cases e10 : q = 10
  · subst q; exact run57_10
  by_cases e11 : q = 11
  · subst q; exact run57_11
  by_cases e12 : q = 12
  · subst q; exact run57_12
  by_cases e13 : q = 13
  · subst q; exact run57_13
  by_cases e14 : q = 14
  · subst q; exact run57_14
  by_cases e15 : q = 15
  · subst q; exact run57_15
  by_cases e16 : q = 16
  · subst q; exact run57_16
  by_cases e17 : q = 17
  · subst q; exact run57_17
  by_cases e18 : q = 18
  · subst q; exact run57_18
  by_cases e19 : q = 19
  · subst q; exact run57_19
  by_cases e20 : q = 20
  · subst q; exact run57_20
  by_cases e21 : q = 21
  · subst q; exact run57_21
  by_cases e22 : q = 22
  · subst q; exact run57_22
  by_cases e23 : q = 23
  · subst q; exact run57_23
  by_cases e24 : q = 24
  · subst q; exact run57_24
  by_cases e25 : q = 25
  · subst q; exact run57_25
  by_cases e26 : q = 26
  · subst q; exact run57_26
  by_cases e27 : q = 27
  · subst q; exact run57_27
  by_cases e28 : q = 28
  · subst q; exact run57_28
  by_cases e29 : q = 29
  · subst q; exact run57_29
  by_cases e30 : q = 30
  · subst q; exact run57_30
  by_cases e31 : q = 31
  · subst q; exact run57_31
  by_cases e32 : q = 32
  · subst q; exact run57_32
  omega
end E612.Odd.Keel.Low
