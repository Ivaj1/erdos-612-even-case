import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s70 : Stream := keelInput% 70 70 ".lake/keel/70-70.bin"
theorem grid70 : grid 70 = true := by decide +kernel
theorem page70 : pages s70 70 70 = true := by decide +kernel
theorem cap70 : SharpR s70 70 70 := by unfold SharpR; decide +kernel
private theorem u70_7_0 : Slice9R s70 70 70 7 0 1296 := certify9R (by decide +kernel)
private theorem run70_7 : Slice9R s70 70 70 7 0 1296 := u70_7_0
private theorem u70_8_0 : Slice9R s70 70 70 8 0 1296 := certify9R (by decide +kernel)
private theorem run70_8 : Slice9R s70 70 70 8 0 1296 := u70_8_0
private theorem u70_9_0 : Slice9R s70 70 70 9 0 31 := certify9R (by decide +kernel)
private theorem u70_9_1 : Slice9R s70 70 70 9 31 96 := certify9R (by decide +kernel)
private theorem u70_9_2 : Slice9R s70 70 70 9 96 1296 := certify9R (by decide +kernel)
private theorem run70_9 : Slice9R s70 70 70 9 0 1296 := (link9R u70_9_0 (link9R u70_9_1 u70_9_2))
private theorem u70_10_0 : Slice9R s70 70 70 10 0 23 := certify9R (by decide +kernel)
private theorem u70_10_1 : Slice9R s70 70 70 10 23 27 := certify9R (by decide +kernel)
private theorem u70_10_2 : Slice9R s70 70 70 10 27 55 := certify9R (by decide +kernel)
private theorem u70_10_3 : Slice9R s70 70 70 10 55 59 := certify9R (by decide +kernel)
private theorem u70_10_4 : Slice9R s70 70 70 10 59 89 := certify9R (by decide +kernel)
private theorem u70_10_5 : Slice9R s70 70 70 10 89 94 := certify9R (by decide +kernel)
private theorem u70_10_6 : Slice9R s70 70 70 10 94 127 := certify9R (by decide +kernel)
private theorem u70_10_7 : Slice9R s70 70 70 10 127 580 := certify9R (by decide +kernel)
private theorem u70_10_8 : Slice9R s70 70 70 10 580 793 := certify9R (by decide +kernel)
private theorem u70_10_9 : Slice9R s70 70 70 10 793 1296 := certify9R (by decide +kernel)
private theorem run70_10 : Slice9R s70 70 70 10 0 1296 := (link9R (link9R (link9R u70_10_0 u70_10_1) (link9R u70_10_2 (link9R u70_10_3 u70_10_4))) (link9R (link9R u70_10_5 u70_10_6) (link9R u70_10_7 (link9R u70_10_8 u70_10_9))))
private theorem u70_11_0 : Slice9R s70 70 70 11 0 19 := certify9R (by decide +kernel)
private theorem u70_11_1 : Slice9R s70 70 70 11 19 22 := certify9R (by decide +kernel)
private theorem u70_11_2 : Slice9R s70 70 70 11 22 25 := certify9R (by decide +kernel)
private theorem u70_11_3 : Slice9R s70 70 70 11 25 52 := certify9R (by decide +kernel)
private theorem u70_11_4 : Slice9R s70 70 70 11 52 55 := certify9R (by decide +kernel)
private theorem u70_11_5 : Slice9R s70 70 70 11 55 58 := certify9R (by decide +kernel)
private theorem u70_11_6 : Slice9R s70 70 70 11 58 86 := certify9R (by decide +kernel)
private theorem u70_11_7 : Slice9R s70 70 70 11 86 89 := certify9R (by decide +kernel)
private theorem u70_11_8 : Slice9R s70 70 70 11 89 92 := certify9R (by decide +kernel)
private theorem u70_11_9 : Slice9R s70 70 70 11 92 123 := certify9R (by decide +kernel)
private theorem u70_11_10 : Slice9R s70 70 70 11 123 126 := certify9R (by decide +kernel)
private theorem u70_11_11 : Slice9R s70 70 70 11 126 159 := certify9R (by decide +kernel)
private theorem u70_11_12 : Slice9R s70 70 70 11 159 544 := certify9R (by decide +kernel)
private theorem u70_11_13 : Slice9R s70 70 70 11 544 721 := certify9R (by decide +kernel)
private theorem u70_11_14 : Slice9R s70 70 70 11 721 1296 := certify9R (by decide +kernel)
private theorem run70_11 : Slice9R s70 70 70 11 0 1296 := (link9R (link9R (link9R u70_11_0 (link9R u70_11_1 u70_11_2)) (link9R (link9R u70_11_3 u70_11_4) (link9R u70_11_5 u70_11_6))) (link9R (link9R (link9R u70_11_7 u70_11_8) (link9R u70_11_9 u70_11_10)) (link9R (link9R u70_11_11 u70_11_12) (link9R u70_11_13 u70_11_14))))
private theorem u70_12_0 : Slice9R s70 70 70 12 0 16 := certify9R (by decide +kernel)
private theorem u70_12_1 : Slice9R s70 70 70 12 16 18 := certify9R (by decide +kernel)
private theorem u70_12_2 : Slice9R s70 70 70 12 18 20 := certify9R (by decide +kernel)
private theorem u70_12_3 : Slice9R s70 70 70 12 20 22 := certify9R (by decide +kernel)
private theorem u70_12_4 : Slice9R s70 70 70 12 22 24 := certify9R (by decide +kernel)
private theorem u70_12_5 : Slice9R s70 70 70 12 24 51 := certify9R (by decide +kernel)
private theorem u70_12_6 : Slice9R s70 70 70 12 51 53 := certify9R (by decide +kernel)
private theorem u70_12_7 : Slice9R s70 70 70 12 53 55 := certify9R (by decide +kernel)
private theorem u70_12_8 : Slice9R s70 70 70 12 55 57 := certify9R (by decide +kernel)
private theorem u70_12_9 : Slice9R s70 70 70 12 57 86 := certify9R (by decide +kernel)
private theorem u70_12_10 : Slice9R s70 70 70 12 86 88 := certify9R (by decide +kernel)
private theorem u70_12_11 : Slice9R s70 70 70 12 88 90 := certify9R (by decide +kernel)
private theorem u70_12_12 : Slice9R s70 70 70 12 90 121 := certify9R (by decide +kernel)
private theorem u70_12_13 : Slice9R s70 70 70 12 121 124 := certify9R (by decide +kernel)
private theorem u70_12_14 : Slice9R s70 70 70 12 124 156 := certify9R (by decide +kernel)
private theorem u70_12_15 : Slice9R s70 70 70 12 156 224 := certify9R (by decide +kernel)
private theorem u70_12_16 : Slice9R s70 70 70 12 224 506 := certify9R (by decide +kernel)
private theorem u70_12_17 : Slice9R s70 70 70 12 506 648 := certify9R (by decide +kernel)
private theorem u70_12_18 : Slice9R s70 70 70 12 648 1296 := certify9R (by decide +kernel)
private theorem run70_12 : Slice9R s70 70 70 12 0 1296 := (link9R (link9R (link9R (link9R u70_12_0 u70_12_1) (link9R u70_12_2 u70_12_3)) (link9R (link9R u70_12_4 u70_12_5) (link9R u70_12_6 (link9R u70_12_7 u70_12_8)))) (link9R (link9R (link9R u70_12_9 u70_12_10) (link9R u70_12_11 (link9R u70_12_12 u70_12_13))) (link9R (link9R u70_12_14 u70_12_15) (link9R u70_12_16 (link9R u70_12_17 u70_12_18)))))
private theorem u70_13_0 : Slice9R s70 70 70 13 0 15 := certify9R (by decide +kernel)
private theorem u70_13_1 : Slice9R s70 70 70 13 15 17 := certify9R (by decide +kernel)
private theorem u70_13_2 : Slice9R s70 70 70 13 17 19 := certify9R (by decide +kernel)
private theorem u70_13_3 : Slice9R s70 70 70 13 19 21 := certify9R (by decide +kernel)
private theorem u70_13_4 : Slice9R s70 70 70 13 21 48 := certify9R (by decide +kernel)
private theorem u70_13_5 : Slice9R s70 70 70 13 48 50 := certify9R (by decide +kernel)
private theorem u70_13_6 : Slice9R s70 70 70 13 50 52 := certify9R (by decide +kernel)
private theorem u70_13_7 : Slice9R s70 70 70 13 52 54 := certify9R (by decide +kernel)
private theorem u70_13_8 : Slice9R s70 70 70 13 54 83 := certify9R (by decide +kernel)
private theorem u70_13_9 : Slice9R s70 70 70 13 83 85 := certify9R (by decide +kernel)
private theorem u70_13_10 : Slice9R s70 70 70 13 85 87 := certify9R (by decide +kernel)
private theorem u70_13_11 : Slice9R s70 70 70 13 87 118 := certify9R (by decide +kernel)
private theorem u70_13_12 : Slice9R s70 70 70 13 118 120 := certify9R (by decide +kernel)
private theorem u70_13_13 : Slice9R s70 70 70 13 120 153 := certify9R (by decide +kernel)
private theorem u70_13_14 : Slice9R s70 70 70 13 153 188 := certify9R (by decide +kernel)
private theorem u70_13_15 : Slice9R s70 70 70 13 188 293 := certify9R (by decide +kernel)
private theorem u70_13_16 : Slice9R s70 70 70 13 293 434 := certify9R (by decide +kernel)
private theorem u70_13_17 : Slice9R s70 70 70 13 434 578 := certify9R (by decide +kernel)
private theorem u70_13_18 : Slice9R s70 70 70 13 578 1296 := certify9R (by decide +kernel)
private theorem run70_13 : Slice9R s70 70 70 13 0 1296 := (link9R (link9R (link9R (link9R u70_13_0 u70_13_1) (link9R u70_13_2 u70_13_3)) (link9R (link9R u70_13_4 u70_13_5) (link9R u70_13_6 (link9R u70_13_7 u70_13_8)))) (link9R (link9R (link9R u70_13_9 u70_13_10) (link9R u70_13_11 (link9R u70_13_12 u70_13_13))) (link9R (link9R u70_13_14 u70_13_15) (link9R u70_13_16 (link9R u70_13_17 u70_13_18)))))
private theorem u70_14_0 : Slice9R s70 70 70 14 0 12 := certify9R (by decide +kernel)
private theorem u70_14_1 : Slice9R s70 70 70 14 12 14 := certify9R (by decide +kernel)
private theorem u70_14_2 : Slice9R s70 70 70 14 14 16 := certify9R (by decide +kernel)
private theorem u70_14_3 : Slice9R s70 70 70 14 16 18 := certify9R (by decide +kernel)
private theorem u70_14_4 : Slice9R s70 70 70 14 18 20 := certify9R (by decide +kernel)
private theorem u70_14_5 : Slice9R s70 70 70 14 20 46 := certify9R (by decide +kernel)
private theorem u70_14_6 : Slice9R s70 70 70 14 46 48 := certify9R (by decide +kernel)
private theorem u70_14_7 : Slice9R s70 70 70 14 48 50 := certify9R (by decide +kernel)
private theorem u70_14_8 : Slice9R s70 70 70 14 50 52 := certify9R (by decide +kernel)
private theorem u70_14_9 : Slice9R s70 70 70 14 52 79 := certify9R (by decide +kernel)
private theorem u70_14_10 : Slice9R s70 70 70 14 79 83 := certify9R (by decide +kernel)
private theorem u70_14_11 : Slice9R s70 70 70 14 83 85 := certify9R (by decide +kernel)
private theorem u70_14_12 : Slice9R s70 70 70 14 85 114 := certify9R (by decide +kernel)
private theorem u70_14_13 : Slice9R s70 70 70 14 114 118 := certify9R (by decide +kernel)
private theorem u70_14_14 : Slice9R s70 70 70 14 118 120 := certify9R (by decide +kernel)
private theorem u70_14_15 : Slice9R s70 70 70 14 120 152 := certify9R (by decide +kernel)
private theorem u70_14_16 : Slice9R s70 70 70 14 152 181 := certify9R (by decide +kernel)
private theorem u70_14_17 : Slice9R s70 70 70 14 181 219 := certify9R (by decide +kernel)
private theorem u70_14_18 : Slice9R s70 70 70 14 219 289 := certify9R (by decide +kernel)
private theorem u70_14_19 : Slice9R s70 70 70 14 289 361 := certify9R (by decide +kernel)
private theorem u70_14_20 : Slice9R s70 70 70 14 361 435 := certify9R (by decide +kernel)
private theorem u70_14_21 : Slice9R s70 70 70 14 435 1296 := certify9R (by decide +kernel)
private theorem run70_14 : Slice9R s70 70 70 14 0 1296 := (link9R (link9R (link9R (link9R u70_14_0 u70_14_1) (link9R u70_14_2 (link9R u70_14_3 u70_14_4))) (link9R (link9R u70_14_5 (link9R u70_14_6 u70_14_7)) (link9R u70_14_8 (link9R u70_14_9 u70_14_10)))) (link9R (link9R (link9R u70_14_11 u70_14_12) (link9R u70_14_13 (link9R u70_14_14 u70_14_15))) (link9R (link9R u70_14_16 (link9R u70_14_17 u70_14_18)) (link9R u70_14_19 (link9R u70_14_20 u70_14_21)))))
private theorem u70_15_0 : Slice9R s70 70 70 15 0 10 := certify9R (by decide +kernel)
private theorem u70_15_1 : Slice9R s70 70 70 15 10 12 := certify9R (by decide +kernel)
private theorem u70_15_2 : Slice9R s70 70 70 15 12 14 := certify9R (by decide +kernel)
private theorem u70_15_3 : Slice9R s70 70 70 15 14 16 := certify9R (by decide +kernel)
private theorem u70_15_4 : Slice9R s70 70 70 15 16 18 := certify9R (by decide +kernel)
private theorem u70_15_5 : Slice9R s70 70 70 15 18 44 := certify9R (by decide +kernel)
private theorem u70_15_6 : Slice9R s70 70 70 15 44 47 := certify9R (by decide +kernel)
private theorem u70_15_7 : Slice9R s70 70 70 15 47 49 := certify9R (by decide +kernel)
private theorem u70_15_8 : Slice9R s70 70 70 15 49 51 := certify9R (by decide +kernel)
private theorem u70_15_9 : Slice9R s70 70 70 15 51 80 := certify9R (by decide +kernel)
private theorem u70_15_10 : Slice9R s70 70 70 15 80 82 := certify9R (by decide +kernel)
private theorem u70_15_11 : Slice9R s70 70 70 15 82 84 := certify9R (by decide +kernel)
private theorem u70_15_12 : Slice9R s70 70 70 15 84 112 := certify9R (by decide +kernel)
private theorem u70_15_13 : Slice9R s70 70 70 15 112 117 := certify9R (by decide +kernel)
private theorem u70_15_14 : Slice9R s70 70 70 15 117 119 := certify9R (by decide +kernel)
private theorem u70_15_15 : Slice9R s70 70 70 15 119 151 := certify9R (by decide +kernel)
private theorem u70_15_16 : Slice9R s70 70 70 15 151 182 := certify9R (by decide +kernel)
private theorem u70_15_17 : Slice9R s70 70 70 15 182 218 := certify9R (by decide +kernel)
private theorem u70_15_18 : Slice9R s70 70 70 15 218 257 := certify9R (by decide +kernel)
private theorem u70_15_19 : Slice9R s70 70 70 15 257 327 := certify9R (by decide +kernel)
private theorem u70_15_20 : Slice9R s70 70 70 15 327 399 := certify9R (by decide +kernel)
private theorem u70_15_21 : Slice9R s70 70 70 15 399 1296 := certify9R (by decide +kernel)
private theorem run70_15 : Slice9R s70 70 70 15 0 1296 := (link9R (link9R (link9R (link9R u70_15_0 u70_15_1) (link9R u70_15_2 (link9R u70_15_3 u70_15_4))) (link9R (link9R u70_15_5 (link9R u70_15_6 u70_15_7)) (link9R u70_15_8 (link9R u70_15_9 u70_15_10)))) (link9R (link9R (link9R u70_15_11 u70_15_12) (link9R u70_15_13 (link9R u70_15_14 u70_15_15))) (link9R (link9R u70_15_16 (link9R u70_15_17 u70_15_18)) (link9R u70_15_19 (link9R u70_15_20 u70_15_21)))))
private theorem u70_16_0 : Slice9R s70 70 70 16 0 9 := certify9R (by decide +kernel)
private theorem u70_16_1 : Slice9R s70 70 70 16 9 11 := certify9R (by decide +kernel)
private theorem u70_16_2 : Slice9R s70 70 70 16 11 13 := certify9R (by decide +kernel)
private theorem u70_16_3 : Slice9R s70 70 70 16 13 15 := certify9R (by decide +kernel)
private theorem u70_16_4 : Slice9R s70 70 70 16 15 40 := certify9R (by decide +kernel)
private theorem u70_16_5 : Slice9R s70 70 70 16 40 45 := certify9R (by decide +kernel)
private theorem u70_16_6 : Slice9R s70 70 70 16 45 47 := certify9R (by decide +kernel)
private theorem u70_16_7 : Slice9R s70 70 70 16 47 49 := certify9R (by decide +kernel)
private theorem u70_16_8 : Slice9R s70 70 70 16 49 79 := certify9R (by decide +kernel)
private theorem u70_16_9 : Slice9R s70 70 70 16 79 82 := certify9R (by decide +kernel)
private theorem u70_16_10 : Slice9R s70 70 70 16 82 84 := certify9R (by decide +kernel)
private theorem u70_16_11 : Slice9R s70 70 70 16 84 114 := certify9R (by decide +kernel)
private theorem u70_16_12 : Slice9R s70 70 70 16 114 117 := certify9R (by decide +kernel)
private theorem u70_16_13 : Slice9R s70 70 70 16 117 148 := certify9R (by decide +kernel)
private theorem u70_16_14 : Slice9R s70 70 70 16 148 152 := certify9R (by decide +kernel)
private theorem u70_16_15 : Slice9R s70 70 70 16 152 186 := certify9R (by decide +kernel)
private theorem u70_16_16 : Slice9R s70 70 70 16 186 254 := certify9R (by decide +kernel)
private theorem u70_16_17 : Slice9R s70 70 70 16 254 325 := certify9R (by decide +kernel)
private theorem u70_16_18 : Slice9R s70 70 70 16 325 433 := certify9R (by decide +kernel)
private theorem u70_16_19 : Slice9R s70 70 70 16 433 1296 := certify9R (by decide +kernel)
private theorem run70_16 : Slice9R s70 70 70 16 0 1296 := (link9R (link9R (link9R (link9R u70_16_0 u70_16_1) (link9R u70_16_2 (link9R u70_16_3 u70_16_4))) (link9R (link9R u70_16_5 u70_16_6) (link9R u70_16_7 (link9R u70_16_8 u70_16_9)))) (link9R (link9R (link9R u70_16_10 u70_16_11) (link9R u70_16_12 (link9R u70_16_13 u70_16_14))) (link9R (link9R u70_16_15 u70_16_16) (link9R u70_16_17 (link9R u70_16_18 u70_16_19)))))
private theorem u70_17_0 : Slice9R s70 70 70 17 0 8 := certify9R (by decide +kernel)
private theorem u70_17_1 : Slice9R s70 70 70 17 8 10 := certify9R (by decide +kernel)
private theorem u70_17_2 : Slice9R s70 70 70 17 10 12 := certify9R (by decide +kernel)
private theorem u70_17_3 : Slice9R s70 70 70 17 12 14 := certify9R (by decide +kernel)
private theorem u70_17_4 : Slice9R s70 70 70 17 14 42 := certify9R (by decide +kernel)
private theorem u70_17_5 : Slice9R s70 70 70 17 42 45 := certify9R (by decide +kernel)
private theorem u70_17_6 : Slice9R s70 70 70 17 45 47 := certify9R (by decide +kernel)
private theorem u70_17_7 : Slice9R s70 70 70 17 47 75 := certify9R (by decide +kernel)
private theorem u70_17_8 : Slice9R s70 70 70 17 75 80 := certify9R (by decide +kernel)
private theorem u70_17_9 : Slice9R s70 70 70 17 80 82 := certify9R (by decide +kernel)
private theorem u70_17_10 : Slice9R s70 70 70 17 82 111 := certify9R (by decide +kernel)
private theorem u70_17_11 : Slice9R s70 70 70 17 111 116 := certify9R (by decide +kernel)
private theorem u70_17_12 : Slice9R s70 70 70 17 116 148 := certify9R (by decide +kernel)
private theorem u70_17_13 : Slice9R s70 70 70 17 148 182 := certify9R (by decide +kernel)
private theorem u70_17_14 : Slice9R s70 70 70 17 182 220 := certify9R (by decide +kernel)
private theorem u70_17_15 : Slice9R s70 70 70 17 220 291 := certify9R (by decide +kernel)
private theorem u70_17_16 : Slice9R s70 70 70 17 291 432 := certify9R (by decide +kernel)
private theorem u70_17_17 : Slice9R s70 70 70 17 432 1296 := certify9R (by decide +kernel)
private theorem run70_17 : Slice9R s70 70 70 17 0 1296 := (link9R (link9R (link9R (link9R u70_17_0 u70_17_1) (link9R u70_17_2 u70_17_3)) (link9R (link9R u70_17_4 u70_17_5) (link9R u70_17_6 (link9R u70_17_7 u70_17_8)))) (link9R (link9R (link9R u70_17_9 u70_17_10) (link9R u70_17_11 u70_17_12)) (link9R (link9R u70_17_13 u70_17_14) (link9R u70_17_15 (link9R u70_17_16 u70_17_17)))))
private theorem u70_18_0 : Slice9R s70 70 70 18 0 8 := certify9R (by decide +kernel)
private theorem u70_18_1 : Slice9R s70 70 70 18 8 10 := certify9R (by decide +kernel)
private theorem u70_18_2 : Slice9R s70 70 70 18 10 12 := certify9R (by decide +kernel)
private theorem u70_18_3 : Slice9R s70 70 70 18 12 39 := certify9R (by decide +kernel)
private theorem u70_18_4 : Slice9R s70 70 70 18 39 44 := certify9R (by decide +kernel)
private theorem u70_18_5 : Slice9R s70 70 70 18 44 46 := certify9R (by decide +kernel)
private theorem u70_18_6 : Slice9R s70 70 70 18 46 48 := certify9R (by decide +kernel)
private theorem u70_18_7 : Slice9R s70 70 70 18 48 78 := certify9R (by decide +kernel)
private theorem u70_18_8 : Slice9R s70 70 70 18 78 81 := certify9R (by decide +kernel)
private theorem u70_18_9 : Slice9R s70 70 70 18 81 111 := certify9R (by decide +kernel)
private theorem u70_18_10 : Slice9R s70 70 70 18 111 115 := certify9R (by decide +kernel)
private theorem u70_18_11 : Slice9R s70 70 70 18 115 148 := certify9R (by decide +kernel)
private theorem u70_18_12 : Slice9R s70 70 70 18 148 184 := certify9R (by decide +kernel)
private theorem u70_18_13 : Slice9R s70 70 70 18 184 255 := certify9R (by decide +kernel)
private theorem u70_18_14 : Slice9R s70 70 70 18 255 362 := certify9R (by decide +kernel)
private theorem u70_18_15 : Slice9R s70 70 70 18 362 1296 := certify9R (by decide +kernel)
private theorem run70_18 : Slice9R s70 70 70 18 0 1296 := (link9R (link9R (link9R (link9R u70_18_0 u70_18_1) (link9R u70_18_2 u70_18_3)) (link9R (link9R u70_18_4 u70_18_5) (link9R u70_18_6 u70_18_7))) (link9R (link9R (link9R u70_18_8 u70_18_9) (link9R u70_18_10 u70_18_11)) (link9R (link9R u70_18_12 u70_18_13) (link9R u70_18_14 u70_18_15))))
private theorem u70_19_0 : Slice9R s70 70 70 19 0 8 := certify9R (by decide +kernel)
private theorem u70_19_1 : Slice9R s70 70 70 19 8 10 := certify9R (by decide +kernel)
private theorem u70_19_2 : Slice9R s70 70 70 19 10 12 := certify9R (by decide +kernel)
private theorem u70_19_3 : Slice9R s70 70 70 19 12 42 := certify9R (by decide +kernel)
private theorem u70_19_4 : Slice9R s70 70 70 19 42 45 := certify9R (by decide +kernel)
private theorem u70_19_5 : Slice9R s70 70 70 19 45 47 := certify9R (by decide +kernel)
private theorem u70_19_6 : Slice9R s70 70 70 19 47 77 := certify9R (by decide +kernel)
private theorem u70_19_7 : Slice9R s70 70 70 19 77 80 := certify9R (by decide +kernel)
private theorem u70_19_8 : Slice9R s70 70 70 19 80 111 := certify9R (by decide +kernel)
private theorem u70_19_9 : Slice9R s70 70 70 19 111 115 := certify9R (by decide +kernel)
private theorem u70_19_10 : Slice9R s70 70 70 19 115 149 := certify9R (by decide +kernel)
private theorem u70_19_11 : Slice9R s70 70 70 19 149 219 := certify9R (by decide +kernel)
private theorem u70_19_12 : Slice9R s70 70 70 19 219 326 := certify9R (by decide +kernel)
private theorem u70_19_13 : Slice9R s70 70 70 19 326 1296 := certify9R (by decide +kernel)
private theorem run70_19 : Slice9R s70 70 70 19 0 1296 := (link9R (link9R (link9R u70_19_0 (link9R u70_19_1 u70_19_2)) (link9R (link9R u70_19_3 u70_19_4) (link9R u70_19_5 u70_19_6))) (link9R (link9R u70_19_7 (link9R u70_19_8 u70_19_9)) (link9R (link9R u70_19_10 u70_19_11) (link9R u70_19_12 u70_19_13))))
private theorem u70_20_0 : Slice9R s70 70 70 20 0 7 := certify9R (by decide +kernel)
private theorem u70_20_1 : Slice9R s70 70 70 20 7 9 := certify9R (by decide +kernel)
private theorem u70_20_2 : Slice9R s70 70 70 20 9 11 := certify9R (by decide +kernel)
private theorem u70_20_3 : Slice9R s70 70 70 20 11 41 := certify9R (by decide +kernel)
private theorem u70_20_4 : Slice9R s70 70 70 20 41 44 := certify9R (by decide +kernel)
private theorem u70_20_5 : Slice9R s70 70 70 20 44 46 := certify9R (by decide +kernel)
private theorem u70_20_6 : Slice9R s70 70 70 20 46 77 := certify9R (by decide +kernel)
private theorem u70_20_7 : Slice9R s70 70 70 20 77 80 := certify9R (by decide +kernel)
private theorem u70_20_8 : Slice9R s70 70 70 20 80 113 := certify9R (by decide +kernel)
private theorem u70_20_9 : Slice9R s70 70 70 20 113 148 := certify9R (by decide +kernel)
private theorem u70_20_10 : Slice9R s70 70 70 20 148 253 := certify9R (by decide +kernel)
private theorem u70_20_11 : Slice9R s70 70 70 20 253 1296 := certify9R (by decide +kernel)
private theorem run70_20 : Slice9R s70 70 70 20 0 1296 := (link9R (link9R (link9R u70_20_0 (link9R u70_20_1 u70_20_2)) (link9R u70_20_3 (link9R u70_20_4 u70_20_5))) (link9R (link9R u70_20_6 (link9R u70_20_7 u70_20_8)) (link9R u70_20_9 (link9R u70_20_10 u70_20_11))))
private theorem u70_21_0 : Slice9R s70 70 70 21 0 7 := certify9R (by decide +kernel)
private theorem u70_21_1 : Slice9R s70 70 70 21 7 9 := certify9R (by decide +kernel)
private theorem u70_21_2 : Slice9R s70 70 70 21 9 38 := certify9R (by decide +kernel)
private theorem u70_21_3 : Slice9R s70 70 70 21 38 43 := certify9R (by decide +kernel)
private theorem u70_21_4 : Slice9R s70 70 70 21 43 45 := certify9R (by decide +kernel)
private theorem u70_21_5 : Slice9R s70 70 70 21 45 77 := certify9R (by decide +kernel)
private theorem u70_21_6 : Slice9R s70 70 70 21 77 110 := certify9R (by decide +kernel)
private theorem u70_21_7 : Slice9R s70 70 70 21 110 147 := certify9R (by decide +kernel)
private theorem u70_21_8 : Slice9R s70 70 70 21 147 288 := certify9R (by decide +kernel)
private theorem u70_21_9 : Slice9R s70 70 70 21 288 1296 := certify9R (by decide +kernel)
private theorem run70_21 : Slice9R s70 70 70 21 0 1296 := (link9R (link9R (link9R u70_21_0 u70_21_1) (link9R u70_21_2 (link9R u70_21_3 u70_21_4))) (link9R (link9R u70_21_5 u70_21_6) (link9R u70_21_7 (link9R u70_21_8 u70_21_9))))
private theorem u70_22_0 : Slice9R s70 70 70 22 0 7 := certify9R (by decide +kernel)
private theorem u70_22_1 : Slice9R s70 70 70 22 7 9 := certify9R (by decide +kernel)
private theorem u70_22_2 : Slice9R s70 70 70 22 9 38 := certify9R (by decide +kernel)
private theorem u70_22_3 : Slice9R s70 70 70 22 38 43 := certify9R (by decide +kernel)
private theorem u70_22_4 : Slice9R s70 70 70 22 43 75 := certify9R (by decide +kernel)
private theorem u70_22_5 : Slice9R s70 70 70 22 75 110 := certify9R (by decide +kernel)
private theorem u70_22_6 : Slice9R s70 70 70 22 110 182 := certify9R (by decide +kernel)
private theorem u70_22_7 : Slice9R s70 70 70 22 182 1296 := certify9R (by decide +kernel)
private theorem run70_22 : Slice9R s70 70 70 22 0 1296 := (link9R (link9R (link9R u70_22_0 u70_22_1) (link9R u70_22_2 u70_22_3)) (link9R (link9R u70_22_4 u70_22_5) (link9R u70_22_6 u70_22_7)))
private theorem u70_23_0 : Slice9R s70 70 70 23 0 7 := certify9R (by decide +kernel)
private theorem u70_23_1 : Slice9R s70 70 70 23 7 9 := certify9R (by decide +kernel)
private theorem u70_23_2 : Slice9R s70 70 70 23 9 41 := certify9R (by decide +kernel)
private theorem u70_23_3 : Slice9R s70 70 70 23 41 74 := certify9R (by decide +kernel)
private theorem u70_23_4 : Slice9R s70 70 70 23 74 111 := certify9R (by decide +kernel)
private theorem u70_23_5 : Slice9R s70 70 70 23 111 1296 := certify9R (by decide +kernel)
private theorem run70_23 : Slice9R s70 70 70 23 0 1296 := (link9R (link9R u70_23_0 (link9R u70_23_1 u70_23_2)) (link9R u70_23_3 (link9R u70_23_4 u70_23_5)))
private theorem u70_24_0 : Slice9R s70 70 70 24 0 7 := certify9R (by decide +kernel)
private theorem u70_24_1 : Slice9R s70 70 70 24 7 39 := certify9R (by decide +kernel)
private theorem u70_24_2 : Slice9R s70 70 70 24 39 74 := certify9R (by decide +kernel)
private theorem u70_24_3 : Slice9R s70 70 70 24 74 217 := certify9R (by decide +kernel)
private theorem u70_24_4 : Slice9R s70 70 70 24 217 1296 := certify9R (by decide +kernel)
private theorem run70_24 : Slice9R s70 70 70 24 0 1296 := (link9R (link9R u70_24_0 u70_24_1) (link9R u70_24_2 (link9R u70_24_3 u70_24_4)))
private theorem u70_25_0 : Slice9R s70 70 70 25 0 7 := certify9R (by decide +kernel)
private theorem u70_25_1 : Slice9R s70 70 70 25 7 41 := certify9R (by decide +kernel)
private theorem u70_25_2 : Slice9R s70 70 70 25 41 216 := certify9R (by decide +kernel)
private theorem u70_25_3 : Slice9R s70 70 70 25 216 1296 := certify9R (by decide +kernel)
private theorem run70_25 : Slice9R s70 70 70 25 0 1296 := (link9R (link9R u70_25_0 u70_25_1) (link9R u70_25_2 u70_25_3))
private theorem u70_26_0 : Slice9R s70 70 70 26 0 6 := certify9R (by decide +kernel)
private theorem u70_26_1 : Slice9R s70 70 70 26 6 74 := certify9R (by decide +kernel)
private theorem u70_26_2 : Slice9R s70 70 70 26 74 1296 := certify9R (by decide +kernel)
private theorem run70_26 : Slice9R s70 70 70 26 0 1296 := (link9R u70_26_0 (link9R u70_26_1 u70_26_2))
private theorem u70_27_0 : Slice9R s70 70 70 27 0 39 := certify9R (by decide +kernel)
private theorem u70_27_1 : Slice9R s70 70 70 27 39 1296 := certify9R (by decide +kernel)
private theorem run70_27 : Slice9R s70 70 70 27 0 1296 := (link9R u70_27_0 u70_27_1)
private theorem u70_28_0 : Slice9R s70 70 70 28 0 1296 := certify9R (by decide +kernel)
private theorem run70_28 : Slice9R s70 70 70 28 0 1296 := u70_28_0
private theorem u70_29_0 : Slice9R s70 70 70 29 0 1296 := certify9R (by decide +kernel)
private theorem run70_29 : Slice9R s70 70 70 29 0 1296 := u70_29_0
private theorem u70_30_0 : Slice9R s70 70 70 30 0 1296 := certify9R (by decide +kernel)
private theorem run70_30 : Slice9R s70 70 70 30 0 1296 := u70_30_0
private theorem u70_31_0 : Slice9R s70 70 70 31 0 1296 := certify9R (by decide +kernel)
private theorem run70_31 : Slice9R s70 70 70 31 0 1296 := u70_31_0
private theorem u70_32_0 : Slice9R s70 70 70 32 0 1296 := certify9R (by decide +kernel)
private theorem run70_32 : Slice9R s70 70 70 32 0 1296 := u70_32_0
theorem full70 : Full9R s70 70 70 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run70_7
  by_cases e8 : q = 8
  · subst q; exact run70_8
  by_cases e9 : q = 9
  · subst q; exact run70_9
  by_cases e10 : q = 10
  · subst q; exact run70_10
  by_cases e11 : q = 11
  · subst q; exact run70_11
  by_cases e12 : q = 12
  · subst q; exact run70_12
  by_cases e13 : q = 13
  · subst q; exact run70_13
  by_cases e14 : q = 14
  · subst q; exact run70_14
  by_cases e15 : q = 15
  · subst q; exact run70_15
  by_cases e16 : q = 16
  · subst q; exact run70_16
  by_cases e17 : q = 17
  · subst q; exact run70_17
  by_cases e18 : q = 18
  · subst q; exact run70_18
  by_cases e19 : q = 19
  · subst q; exact run70_19
  by_cases e20 : q = 20
  · subst q; exact run70_20
  by_cases e21 : q = 21
  · subst q; exact run70_21
  by_cases e22 : q = 22
  · subst q; exact run70_22
  by_cases e23 : q = 23
  · subst q; exact run70_23
  by_cases e24 : q = 24
  · subst q; exact run70_24
  by_cases e25 : q = 25
  · subst q; exact run70_25
  by_cases e26 : q = 26
  · subst q; exact run70_26
  by_cases e27 : q = 27
  · subst q; exact run70_27
  by_cases e28 : q = 28
  · subst q; exact run70_28
  by_cases e29 : q = 29
  · subst q; exact run70_29
  by_cases e30 : q = 30
  · subst q; exact run70_30
  by_cases e31 : q = 31
  · subst q; exact run70_31
  by_cases e32 : q = 32
  · subst q; exact run70_32
  omega
end E612.Odd.Keel.Low
