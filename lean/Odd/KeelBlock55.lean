import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s55 : Stream := keelInput% 55 55 ".lake/keel/55-55.bin"
theorem grid55 : grid 55 = true := by decide +kernel
theorem page55 : pages s55 55 55 = true := by decide +kernel
theorem cap55 : SharpR s55 55 55 := by unfold SharpR; decide +kernel
private theorem u55_7_0 : Slice9R s55 55 55 7 0 1296 := certify9R (by decide +kernel)
private theorem run55_7 : Slice9R s55 55 55 7 0 1296 := u55_7_0
private theorem u55_8_0 : Slice9R s55 55 55 8 0 1296 := certify9R (by decide +kernel)
private theorem run55_8 : Slice9R s55 55 55 8 0 1296 := u55_8_0
private theorem u55_9_0 : Slice9R s55 55 55 9 0 61 := certify9R (by decide +kernel)
private theorem u55_9_1 : Slice9R s55 55 55 9 61 902 := certify9R (by decide +kernel)
private theorem u55_9_2 : Slice9R s55 55 55 9 902 1296 := certify9R (by decide +kernel)
private theorem run55_9 : Slice9R s55 55 55 9 0 1296 := (link9R u55_9_0 (link9R u55_9_1 u55_9_2))
private theorem u55_10_0 : Slice9R s55 55 55 10 0 24 := certify9R (by decide +kernel)
private theorem u55_10_1 : Slice9R s55 55 55 10 24 29 := certify9R (by decide +kernel)
private theorem u55_10_2 : Slice9R s55 55 55 10 29 59 := certify9R (by decide +kernel)
private theorem u55_10_3 : Slice9R s55 55 55 10 59 91 := certify9R (by decide +kernel)
private theorem u55_10_4 : Slice9R s55 55 55 10 91 125 := certify9R (by decide +kernel)
private theorem u55_10_5 : Slice9R s55 55 55 10 125 509 := certify9R (by decide +kernel)
private theorem u55_10_6 : Slice9R s55 55 55 10 509 794 := certify9R (by decide +kernel)
private theorem u55_10_7 : Slice9R s55 55 55 10 794 1296 := certify9R (by decide +kernel)
private theorem run55_10 : Slice9R s55 55 55 10 0 1296 := (link9R (link9R (link9R u55_10_0 u55_10_1) (link9R u55_10_2 u55_10_3)) (link9R (link9R u55_10_4 u55_10_5) (link9R u55_10_6 u55_10_7)))
private theorem u55_11_0 : Slice9R s55 55 55 11 0 20 := certify9R (by decide +kernel)
private theorem u55_11_1 : Slice9R s55 55 55 11 20 24 := certify9R (by decide +kernel)
private theorem u55_11_2 : Slice9R s55 55 55 11 24 51 := certify9R (by decide +kernel)
private theorem u55_11_3 : Slice9R s55 55 55 11 51 55 := certify9R (by decide +kernel)
private theorem u55_11_4 : Slice9R s55 55 55 11 55 59 := certify9R (by decide +kernel)
private theorem u55_11_5 : Slice9R s55 55 55 11 59 88 := certify9R (by decide +kernel)
private theorem u55_11_6 : Slice9R s55 55 55 11 88 92 := certify9R (by decide +kernel)
private theorem u55_11_7 : Slice9R s55 55 55 11 92 124 := certify9R (by decide +kernel)
private theorem u55_11_8 : Slice9R s55 55 55 11 124 158 := certify9R (by decide +kernel)
private theorem u55_11_9 : Slice9R s55 55 55 11 158 544 := certify9R (by decide +kernel)
private theorem u55_11_10 : Slice9R s55 55 55 11 544 722 := certify9R (by decide +kernel)
private theorem u55_11_11 : Slice9R s55 55 55 11 722 1296 := certify9R (by decide +kernel)
private theorem run55_11 : Slice9R s55 55 55 11 0 1296 := (link9R (link9R (link9R u55_11_0 (link9R u55_11_1 u55_11_2)) (link9R u55_11_3 (link9R u55_11_4 u55_11_5))) (link9R (link9R u55_11_6 (link9R u55_11_7 u55_11_8)) (link9R u55_11_9 (link9R u55_11_10 u55_11_11))))
private theorem u55_12_0 : Slice9R s55 55 55 12 0 17 := certify9R (by decide +kernel)
private theorem u55_12_1 : Slice9R s55 55 55 12 17 20 := certify9R (by decide +kernel)
private theorem u55_12_2 : Slice9R s55 55 55 12 20 23 := certify9R (by decide +kernel)
private theorem u55_12_3 : Slice9R s55 55 55 12 23 50 := certify9R (by decide +kernel)
private theorem u55_12_4 : Slice9R s55 55 55 12 50 53 := certify9R (by decide +kernel)
private theorem u55_12_5 : Slice9R s55 55 55 12 53 56 := certify9R (by decide +kernel)
private theorem u55_12_6 : Slice9R s55 55 55 12 56 86 := certify9R (by decide +kernel)
private theorem u55_12_7 : Slice9R s55 55 55 12 86 89 := certify9R (by decide +kernel)
private theorem u55_12_8 : Slice9R s55 55 55 12 89 119 := certify9R (by decide +kernel)
private theorem u55_12_9 : Slice9R s55 55 55 12 119 123 := certify9R (by decide +kernel)
private theorem u55_12_10 : Slice9R s55 55 55 12 123 156 := certify9R (by decide +kernel)
private theorem u55_12_11 : Slice9R s55 55 55 12 156 329 := certify9R (by decide +kernel)
private theorem u55_12_12 : Slice9R s55 55 55 12 329 542 := certify9R (by decide +kernel)
private theorem u55_12_13 : Slice9R s55 55 55 12 542 757 := certify9R (by decide +kernel)
private theorem u55_12_14 : Slice9R s55 55 55 12 757 1296 := certify9R (by decide +kernel)
private theorem run55_12 : Slice9R s55 55 55 12 0 1296 := (link9R (link9R (link9R u55_12_0 (link9R u55_12_1 u55_12_2)) (link9R (link9R u55_12_3 u55_12_4) (link9R u55_12_5 u55_12_6))) (link9R (link9R (link9R u55_12_7 u55_12_8) (link9R u55_12_9 u55_12_10)) (link9R (link9R u55_12_11 u55_12_12) (link9R u55_12_13 u55_12_14))))
private theorem u55_13_0 : Slice9R s55 55 55 13 0 16 := certify9R (by decide +kernel)
private theorem u55_13_1 : Slice9R s55 55 55 13 16 19 := certify9R (by decide +kernel)
private theorem u55_13_2 : Slice9R s55 55 55 13 19 22 := certify9R (by decide +kernel)
private theorem u55_13_3 : Slice9R s55 55 55 13 22 50 := certify9R (by decide +kernel)
private theorem u55_13_4 : Slice9R s55 55 55 13 50 53 := certify9R (by decide +kernel)
private theorem u55_13_5 : Slice9R s55 55 55 13 53 83 := certify9R (by decide +kernel)
private theorem u55_13_6 : Slice9R s55 55 55 13 83 86 := certify9R (by decide +kernel)
private theorem u55_13_7 : Slice9R s55 55 55 13 86 118 := certify9R (by decide +kernel)
private theorem u55_13_8 : Slice9R s55 55 55 13 118 121 := certify9R (by decide +kernel)
private theorem u55_13_9 : Slice9R s55 55 55 13 121 155 := certify9R (by decide +kernel)
private theorem u55_13_10 : Slice9R s55 55 55 13 155 258 := certify9R (by decide +kernel)
private theorem u55_13_11 : Slice9R s55 55 55 13 258 435 := certify9R (by decide +kernel)
private theorem u55_13_12 : Slice9R s55 55 55 13 435 685 := certify9R (by decide +kernel)
private theorem u55_13_13 : Slice9R s55 55 55 13 685 1296 := certify9R (by decide +kernel)
private theorem run55_13 : Slice9R s55 55 55 13 0 1296 := (link9R (link9R (link9R u55_13_0 (link9R u55_13_1 u55_13_2)) (link9R (link9R u55_13_3 u55_13_4) (link9R u55_13_5 u55_13_6))) (link9R (link9R u55_13_7 (link9R u55_13_8 u55_13_9)) (link9R (link9R u55_13_10 u55_13_11) (link9R u55_13_12 u55_13_13))))
private theorem u55_14_0 : Slice9R s55 55 55 14 0 13 := certify9R (by decide +kernel)
private theorem u55_14_1 : Slice9R s55 55 55 14 13 15 := certify9R (by decide +kernel)
private theorem u55_14_2 : Slice9R s55 55 55 14 15 17 := certify9R (by decide +kernel)
private theorem u55_14_3 : Slice9R s55 55 55 14 17 19 := certify9R (by decide +kernel)
private theorem u55_14_4 : Slice9R s55 55 55 14 19 46 := certify9R (by decide +kernel)
private theorem u55_14_5 : Slice9R s55 55 55 14 46 49 := certify9R (by decide +kernel)
private theorem u55_14_6 : Slice9R s55 55 55 14 49 51 := certify9R (by decide +kernel)
private theorem u55_14_7 : Slice9R s55 55 55 14 51 53 := certify9R (by decide +kernel)
private theorem u55_14_8 : Slice9R s55 55 55 14 53 82 := certify9R (by decide +kernel)
private theorem u55_14_9 : Slice9R s55 55 55 14 82 85 := certify9R (by decide +kernel)
private theorem u55_14_10 : Slice9R s55 55 55 14 85 116 := certify9R (by decide +kernel)
private theorem u55_14_11 : Slice9R s55 55 55 14 116 119 := certify9R (by decide +kernel)
private theorem u55_14_12 : Slice9R s55 55 55 14 119 152 := certify9R (by decide +kernel)
private theorem u55_14_13 : Slice9R s55 55 55 14 152 186 := certify9R (by decide +kernel)
private theorem u55_14_14 : Slice9R s55 55 55 14 186 222 := certify9R (by decide +kernel)
private theorem u55_14_15 : Slice9R s55 55 55 14 222 324 := certify9R (by decide +kernel)
private theorem u55_14_16 : Slice9R s55 55 55 14 324 433 := certify9R (by decide +kernel)
private theorem u55_14_17 : Slice9R s55 55 55 14 433 1296 := certify9R (by decide +kernel)
private theorem run55_14 : Slice9R s55 55 55 14 0 1296 := (link9R (link9R (link9R (link9R u55_14_0 u55_14_1) (link9R u55_14_2 u55_14_3)) (link9R (link9R u55_14_4 u55_14_5) (link9R u55_14_6 (link9R u55_14_7 u55_14_8)))) (link9R (link9R (link9R u55_14_9 u55_14_10) (link9R u55_14_11 u55_14_12)) (link9R (link9R u55_14_13 u55_14_14) (link9R u55_14_15 (link9R u55_14_16 u55_14_17)))))
private theorem u55_15_0 : Slice9R s55 55 55 15 0 11 := certify9R (by decide +kernel)
private theorem u55_15_1 : Slice9R s55 55 55 15 11 13 := certify9R (by decide +kernel)
private theorem u55_15_2 : Slice9R s55 55 55 15 13 15 := certify9R (by decide +kernel)
private theorem u55_15_3 : Slice9R s55 55 55 15 15 17 := certify9R (by decide +kernel)
private theorem u55_15_4 : Slice9R s55 55 55 15 17 43 := certify9R (by decide +kernel)
private theorem u55_15_5 : Slice9R s55 55 55 15 43 47 := certify9R (by decide +kernel)
private theorem u55_15_6 : Slice9R s55 55 55 15 47 49 := certify9R (by decide +kernel)
private theorem u55_15_7 : Slice9R s55 55 55 15 49 51 := certify9R (by decide +kernel)
private theorem u55_15_8 : Slice9R s55 55 55 15 51 81 := certify9R (by decide +kernel)
private theorem u55_15_9 : Slice9R s55 55 55 15 81 84 := certify9R (by decide +kernel)
private theorem u55_15_10 : Slice9R s55 55 55 15 84 114 := certify9R (by decide +kernel)
private theorem u55_15_11 : Slice9R s55 55 55 15 114 118 := certify9R (by decide +kernel)
private theorem u55_15_12 : Slice9R s55 55 55 15 118 150 := certify9R (by decide +kernel)
private theorem u55_15_13 : Slice9R s55 55 55 15 150 183 := certify9R (by decide +kernel)
private theorem u55_15_14 : Slice9R s55 55 55 15 183 221 := certify9R (by decide +kernel)
private theorem u55_15_15 : Slice9R s55 55 55 15 221 292 := certify9R (by decide +kernel)
private theorem u55_15_16 : Slice9R s55 55 55 15 292 399 := certify9R (by decide +kernel)
private theorem u55_15_17 : Slice9R s55 55 55 15 399 1296 := certify9R (by decide +kernel)
private theorem run55_15 : Slice9R s55 55 55 15 0 1296 := (link9R (link9R (link9R (link9R u55_15_0 u55_15_1) (link9R u55_15_2 u55_15_3)) (link9R (link9R u55_15_4 u55_15_5) (link9R u55_15_6 (link9R u55_15_7 u55_15_8)))) (link9R (link9R (link9R u55_15_9 u55_15_10) (link9R u55_15_11 u55_15_12)) (link9R (link9R u55_15_13 u55_15_14) (link9R u55_15_15 (link9R u55_15_16 u55_15_17)))))
private theorem u55_16_0 : Slice9R s55 55 55 16 0 10 := certify9R (by decide +kernel)
private theorem u55_16_1 : Slice9R s55 55 55 16 10 12 := certify9R (by decide +kernel)
private theorem u55_16_2 : Slice9R s55 55 55 16 12 14 := certify9R (by decide +kernel)
private theorem u55_16_3 : Slice9R s55 55 55 16 14 16 := certify9R (by decide +kernel)
private theorem u55_16_4 : Slice9R s55 55 55 16 16 44 := certify9R (by decide +kernel)
private theorem u55_16_5 : Slice9R s55 55 55 16 44 47 := certify9R (by decide +kernel)
private theorem u55_16_6 : Slice9R s55 55 55 16 47 49 := certify9R (by decide +kernel)
private theorem u55_16_7 : Slice9R s55 55 55 16 49 80 := certify9R (by decide +kernel)
private theorem u55_16_8 : Slice9R s55 55 55 16 80 83 := certify9R (by decide +kernel)
private theorem u55_16_9 : Slice9R s55 55 55 16 83 114 := certify9R (by decide +kernel)
private theorem u55_16_10 : Slice9R s55 55 55 16 114 118 := certify9R (by decide +kernel)
private theorem u55_16_11 : Slice9R s55 55 55 16 118 151 := certify9R (by decide +kernel)
private theorem u55_16_12 : Slice9R s55 55 55 16 151 186 := certify9R (by decide +kernel)
private theorem u55_16_13 : Slice9R s55 55 55 16 186 256 := certify9R (by decide +kernel)
private theorem u55_16_14 : Slice9R s55 55 55 16 256 362 := certify9R (by decide +kernel)
private theorem u55_16_15 : Slice9R s55 55 55 16 362 1296 := certify9R (by decide +kernel)
private theorem run55_16 : Slice9R s55 55 55 16 0 1296 := (link9R (link9R (link9R (link9R u55_16_0 u55_16_1) (link9R u55_16_2 u55_16_3)) (link9R (link9R u55_16_4 u55_16_5) (link9R u55_16_6 u55_16_7))) (link9R (link9R (link9R u55_16_8 u55_16_9) (link9R u55_16_10 u55_16_11)) (link9R (link9R u55_16_12 u55_16_13) (link9R u55_16_14 u55_16_15))))
private theorem u55_17_0 : Slice9R s55 55 55 17 0 9 := certify9R (by decide +kernel)
private theorem u55_17_1 : Slice9R s55 55 55 17 9 12 := certify9R (by decide +kernel)
private theorem u55_17_2 : Slice9R s55 55 55 17 12 14 := certify9R (by decide +kernel)
private theorem u55_17_3 : Slice9R s55 55 55 17 14 44 := certify9R (by decide +kernel)
private theorem u55_17_4 : Slice9R s55 55 55 17 44 47 := certify9R (by decide +kernel)
private theorem u55_17_5 : Slice9R s55 55 55 17 47 77 := certify9R (by decide +kernel)
private theorem u55_17_6 : Slice9R s55 55 55 17 77 81 := certify9R (by decide +kernel)
private theorem u55_17_7 : Slice9R s55 55 55 17 81 109 := certify9R (by decide +kernel)
private theorem u55_17_8 : Slice9R s55 55 55 17 109 116 := certify9R (by decide +kernel)
private theorem u55_17_9 : Slice9R s55 55 55 17 116 149 := certify9R (by decide +kernel)
private theorem u55_17_10 : Slice9R s55 55 55 17 149 185 := certify9R (by decide +kernel)
private theorem u55_17_11 : Slice9R s55 55 55 17 185 289 := certify9R (by decide +kernel)
private theorem u55_17_12 : Slice9R s55 55 55 17 289 433 := certify9R (by decide +kernel)
private theorem u55_17_13 : Slice9R s55 55 55 17 433 1296 := certify9R (by decide +kernel)
private theorem run55_17 : Slice9R s55 55 55 17 0 1296 := (link9R (link9R (link9R u55_17_0 (link9R u55_17_1 u55_17_2)) (link9R (link9R u55_17_3 u55_17_4) (link9R u55_17_5 u55_17_6))) (link9R (link9R u55_17_7 (link9R u55_17_8 u55_17_9)) (link9R (link9R u55_17_10 u55_17_11) (link9R u55_17_12 u55_17_13))))
private theorem u55_18_0 : Slice9R s55 55 55 18 0 9 := certify9R (by decide +kernel)
private theorem u55_18_1 : Slice9R s55 55 55 18 9 12 := certify9R (by decide +kernel)
private theorem u55_18_2 : Slice9R s55 55 55 18 12 41 := certify9R (by decide +kernel)
private theorem u55_18_3 : Slice9R s55 55 55 18 41 45 := certify9R (by decide +kernel)
private theorem u55_18_4 : Slice9R s55 55 55 18 45 48 := certify9R (by decide +kernel)
private theorem u55_18_5 : Slice9R s55 55 55 18 48 79 := certify9R (by decide +kernel)
private theorem u55_18_6 : Slice9R s55 55 55 18 79 82 := certify9R (by decide +kernel)
private theorem u55_18_7 : Slice9R s55 55 55 18 82 114 := certify9R (by decide +kernel)
private theorem u55_18_8 : Slice9R s55 55 55 18 114 148 := certify9R (by decide +kernel)
private theorem u55_18_9 : Slice9R s55 55 55 18 148 218 := certify9R (by decide +kernel)
private theorem u55_18_10 : Slice9R s55 55 55 18 218 325 := certify9R (by decide +kernel)
private theorem u55_18_11 : Slice9R s55 55 55 18 325 1296 := certify9R (by decide +kernel)
private theorem run55_18 : Slice9R s55 55 55 18 0 1296 := (link9R (link9R (link9R u55_18_0 (link9R u55_18_1 u55_18_2)) (link9R u55_18_3 (link9R u55_18_4 u55_18_5))) (link9R (link9R u55_18_6 (link9R u55_18_7 u55_18_8)) (link9R u55_18_9 (link9R u55_18_10 u55_18_11))))
private theorem u55_19_0 : Slice9R s55 55 55 19 0 8 := certify9R (by decide +kernel)
private theorem u55_19_1 : Slice9R s55 55 55 19 8 11 := certify9R (by decide +kernel)
private theorem u55_19_2 : Slice9R s55 55 55 19 11 41 := certify9R (by decide +kernel)
private theorem u55_19_3 : Slice9R s55 55 55 19 41 45 := certify9R (by decide +kernel)
private theorem u55_19_4 : Slice9R s55 55 55 19 45 47 := certify9R (by decide +kernel)
private theorem u55_19_5 : Slice9R s55 55 55 19 47 79 := certify9R (by decide +kernel)
private theorem u55_19_6 : Slice9R s55 55 55 19 79 111 := certify9R (by decide +kernel)
private theorem u55_19_7 : Slice9R s55 55 55 19 111 147 := certify9R (by decide +kernel)
private theorem u55_19_8 : Slice9R s55 55 55 19 147 219 := certify9R (by decide +kernel)
private theorem u55_19_9 : Slice9R s55 55 55 19 219 397 := certify9R (by decide +kernel)
private theorem u55_19_10 : Slice9R s55 55 55 19 397 1296 := certify9R (by decide +kernel)
private theorem run55_19 : Slice9R s55 55 55 19 0 1296 := (link9R (link9R (link9R u55_19_0 u55_19_1) (link9R u55_19_2 (link9R u55_19_3 u55_19_4))) (link9R (link9R u55_19_5 (link9R u55_19_6 u55_19_7)) (link9R u55_19_8 (link9R u55_19_9 u55_19_10))))
private theorem u55_20_0 : Slice9R s55 55 55 20 0 8 := certify9R (by decide +kernel)
private theorem u55_20_1 : Slice9R s55 55 55 20 8 11 := certify9R (by decide +kernel)
private theorem u55_20_2 : Slice9R s55 55 55 20 11 43 := certify9R (by decide +kernel)
private theorem u55_20_3 : Slice9R s55 55 55 20 43 46 := certify9R (by decide +kernel)
private theorem u55_20_4 : Slice9R s55 55 55 20 46 78 := certify9R (by decide +kernel)
private theorem u55_20_5 : Slice9R s55 55 55 20 78 112 := certify9R (by decide +kernel)
private theorem u55_20_6 : Slice9R s55 55 55 20 112 181 := certify9R (by decide +kernel)
private theorem u55_20_7 : Slice9R s55 55 55 20 181 325 := certify9R (by decide +kernel)
private theorem u55_20_8 : Slice9R s55 55 55 20 325 1296 := certify9R (by decide +kernel)
private theorem run55_20 : Slice9R s55 55 55 20 0 1296 := (link9R (link9R (link9R u55_20_0 u55_20_1) (link9R u55_20_2 u55_20_3)) (link9R (link9R u55_20_4 u55_20_5) (link9R u55_20_6 (link9R u55_20_7 u55_20_8))))
private theorem u55_21_0 : Slice9R s55 55 55 21 0 8 := certify9R (by decide +kernel)
private theorem u55_21_1 : Slice9R s55 55 55 21 8 11 := certify9R (by decide +kernel)
private theorem u55_21_2 : Slice9R s55 55 55 21 11 42 := certify9R (by decide +kernel)
private theorem u55_21_3 : Slice9R s55 55 55 21 42 45 := certify9R (by decide +kernel)
private theorem u55_21_4 : Slice9R s55 55 55 21 45 78 := certify9R (by decide +kernel)
private theorem u55_21_5 : Slice9R s55 55 55 21 78 113 := certify9R (by decide +kernel)
private theorem u55_21_6 : Slice9R s55 55 55 21 113 253 := certify9R (by decide +kernel)
private theorem u55_21_7 : Slice9R s55 55 55 21 253 1296 := certify9R (by decide +kernel)
private theorem run55_21 : Slice9R s55 55 55 21 0 1296 := (link9R (link9R (link9R u55_21_0 u55_21_1) (link9R u55_21_2 u55_21_3)) (link9R (link9R u55_21_4 u55_21_5) (link9R u55_21_6 u55_21_7)))
private theorem u55_22_0 : Slice9R s55 55 55 22 0 8 := certify9R (by decide +kernel)
private theorem u55_22_1 : Slice9R s55 55 55 22 8 37 := certify9R (by decide +kernel)
private theorem u55_22_2 : Slice9R s55 55 55 22 37 44 := certify9R (by decide +kernel)
private theorem u55_22_3 : Slice9R s55 55 55 22 44 78 := certify9R (by decide +kernel)
private theorem u55_22_4 : Slice9R s55 55 55 22 78 182 := certify9R (by decide +kernel)
private theorem u55_22_5 : Slice9R s55 55 55 22 182 1296 := certify9R (by decide +kernel)
private theorem run55_22 : Slice9R s55 55 55 22 0 1296 := (link9R (link9R u55_22_0 (link9R u55_22_1 u55_22_2)) (link9R u55_22_3 (link9R u55_22_4 u55_22_5)))
private theorem u55_23_0 : Slice9R s55 55 55 23 0 8 := certify9R (by decide +kernel)
private theorem u55_23_1 : Slice9R s55 55 55 23 8 40 := certify9R (by decide +kernel)
private theorem u55_23_2 : Slice9R s55 55 55 23 40 75 := certify9R (by decide +kernel)
private theorem u55_23_3 : Slice9R s55 55 55 23 75 182 := certify9R (by decide +kernel)
private theorem u55_23_4 : Slice9R s55 55 55 23 182 1296 := certify9R (by decide +kernel)
private theorem run55_23 : Slice9R s55 55 55 23 0 1296 := (link9R (link9R u55_23_0 u55_23_1) (link9R u55_23_2 (link9R u55_23_3 u55_23_4)))
private theorem u55_24_0 : Slice9R s55 55 55 24 0 7 := certify9R (by decide +kernel)
private theorem u55_24_1 : Slice9R s55 55 55 24 7 41 := certify9R (by decide +kernel)
private theorem u55_24_2 : Slice9R s55 55 55 24 41 145 := certify9R (by decide +kernel)
private theorem u55_24_3 : Slice9R s55 55 55 24 145 1296 := certify9R (by decide +kernel)
private theorem run55_24 : Slice9R s55 55 55 24 0 1296 := (link9R (link9R u55_24_0 u55_24_1) (link9R u55_24_2 u55_24_3))
private theorem u55_25_0 : Slice9R s55 55 55 25 0 7 := certify9R (by decide +kernel)
private theorem u55_25_1 : Slice9R s55 55 55 25 7 75 := certify9R (by decide +kernel)
private theorem u55_25_2 : Slice9R s55 55 55 25 75 1296 := certify9R (by decide +kernel)
private theorem run55_25 : Slice9R s55 55 55 25 0 1296 := (link9R u55_25_0 (link9R u55_25_1 u55_25_2))
private theorem u55_26_0 : Slice9R s55 55 55 26 0 39 := certify9R (by decide +kernel)
private theorem u55_26_1 : Slice9R s55 55 55 26 39 1296 := certify9R (by decide +kernel)
private theorem run55_26 : Slice9R s55 55 55 26 0 1296 := (link9R u55_26_0 u55_26_1)
private theorem u55_27_0 : Slice9R s55 55 55 27 0 180 := certify9R (by decide +kernel)
private theorem u55_27_1 : Slice9R s55 55 55 27 180 1296 := certify9R (by decide +kernel)
private theorem run55_27 : Slice9R s55 55 55 27 0 1296 := (link9R u55_27_0 u55_27_1)
private theorem u55_28_0 : Slice9R s55 55 55 28 0 1296 := certify9R (by decide +kernel)
private theorem run55_28 : Slice9R s55 55 55 28 0 1296 := u55_28_0
private theorem u55_29_0 : Slice9R s55 55 55 29 0 1296 := certify9R (by decide +kernel)
private theorem run55_29 : Slice9R s55 55 55 29 0 1296 := u55_29_0
private theorem u55_30_0 : Slice9R s55 55 55 30 0 1296 := certify9R (by decide +kernel)
private theorem run55_30 : Slice9R s55 55 55 30 0 1296 := u55_30_0
private theorem u55_31_0 : Slice9R s55 55 55 31 0 1296 := certify9R (by decide +kernel)
private theorem run55_31 : Slice9R s55 55 55 31 0 1296 := u55_31_0
private theorem u55_32_0 : Slice9R s55 55 55 32 0 1296 := certify9R (by decide +kernel)
private theorem run55_32 : Slice9R s55 55 55 32 0 1296 := u55_32_0
theorem full55 : Full9R s55 55 55 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run55_7
  by_cases e8 : q = 8
  · subst q; exact run55_8
  by_cases e9 : q = 9
  · subst q; exact run55_9
  by_cases e10 : q = 10
  · subst q; exact run55_10
  by_cases e11 : q = 11
  · subst q; exact run55_11
  by_cases e12 : q = 12
  · subst q; exact run55_12
  by_cases e13 : q = 13
  · subst q; exact run55_13
  by_cases e14 : q = 14
  · subst q; exact run55_14
  by_cases e15 : q = 15
  · subst q; exact run55_15
  by_cases e16 : q = 16
  · subst q; exact run55_16
  by_cases e17 : q = 17
  · subst q; exact run55_17
  by_cases e18 : q = 18
  · subst q; exact run55_18
  by_cases e19 : q = 19
  · subst q; exact run55_19
  by_cases e20 : q = 20
  · subst q; exact run55_20
  by_cases e21 : q = 21
  · subst q; exact run55_21
  by_cases e22 : q = 22
  · subst q; exact run55_22
  by_cases e23 : q = 23
  · subst q; exact run55_23
  by_cases e24 : q = 24
  · subst q; exact run55_24
  by_cases e25 : q = 25
  · subst q; exact run55_25
  by_cases e26 : q = 26
  · subst q; exact run55_26
  by_cases e27 : q = 27
  · subst q; exact run55_27
  by_cases e28 : q = 28
  · subst q; exact run55_28
  by_cases e29 : q = 29
  · subst q; exact run55_29
  by_cases e30 : q = 30
  · subst q; exact run55_30
  by_cases e31 : q = 31
  · subst q; exact run55_31
  by_cases e32 : q = 32
  · subst q; exact run55_32
  omega
end E612.Odd.Keel.Low
