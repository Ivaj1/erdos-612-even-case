import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s67 : Stream := keelInput% 67 67 ".lake/keel/67-67.bin"
theorem grid67 : grid 67 = true := by decide +kernel
theorem page67 : pages s67 67 67 = true := by decide +kernel
theorem cap67 : SharpR s67 67 67 := by unfold SharpR; decide +kernel
private theorem u67_7_0 : Slice9R s67 67 67 7 0 1296 := certify9R (by decide +kernel)
private theorem run67_7 : Slice9R s67 67 67 7 0 1296 := u67_7_0
private theorem u67_8_0 : Slice9R s67 67 67 8 0 1296 := certify9R (by decide +kernel)
private theorem run67_8 : Slice9R s67 67 67 8 0 1296 := u67_8_0
private theorem u67_9_0 : Slice9R s67 67 67 9 0 31 := certify9R (by decide +kernel)
private theorem u67_9_1 : Slice9R s67 67 67 9 31 96 := certify9R (by decide +kernel)
private theorem u67_9_2 : Slice9R s67 67 67 9 96 1296 := certify9R (by decide +kernel)
private theorem run67_9 : Slice9R s67 67 67 9 0 1296 := (link9R u67_9_0 (link9R u67_9_1 u67_9_2))
private theorem u67_10_0 : Slice9R s67 67 67 10 0 23 := certify9R (by decide +kernel)
private theorem u67_10_1 : Slice9R s67 67 67 10 23 27 := certify9R (by decide +kernel)
private theorem u67_10_2 : Slice9R s67 67 67 10 27 55 := certify9R (by decide +kernel)
private theorem u67_10_3 : Slice9R s67 67 67 10 55 59 := certify9R (by decide +kernel)
private theorem u67_10_4 : Slice9R s67 67 67 10 59 89 := certify9R (by decide +kernel)
private theorem u67_10_5 : Slice9R s67 67 67 10 89 94 := certify9R (by decide +kernel)
private theorem u67_10_6 : Slice9R s67 67 67 10 94 127 := certify9R (by decide +kernel)
private theorem u67_10_7 : Slice9R s67 67 67 10 127 615 := certify9R (by decide +kernel)
private theorem u67_10_8 : Slice9R s67 67 67 10 615 829 := certify9R (by decide +kernel)
private theorem u67_10_9 : Slice9R s67 67 67 10 829 1296 := certify9R (by decide +kernel)
private theorem run67_10 : Slice9R s67 67 67 10 0 1296 := (link9R (link9R (link9R u67_10_0 u67_10_1) (link9R u67_10_2 (link9R u67_10_3 u67_10_4))) (link9R (link9R u67_10_5 u67_10_6) (link9R u67_10_7 (link9R u67_10_8 u67_10_9))))
private theorem u67_11_0 : Slice9R s67 67 67 11 0 19 := certify9R (by decide +kernel)
private theorem u67_11_1 : Slice9R s67 67 67 11 19 22 := certify9R (by decide +kernel)
private theorem u67_11_2 : Slice9R s67 67 67 11 22 25 := certify9R (by decide +kernel)
private theorem u67_11_3 : Slice9R s67 67 67 11 25 52 := certify9R (by decide +kernel)
private theorem u67_11_4 : Slice9R s67 67 67 11 52 55 := certify9R (by decide +kernel)
private theorem u67_11_5 : Slice9R s67 67 67 11 55 58 := certify9R (by decide +kernel)
private theorem u67_11_6 : Slice9R s67 67 67 11 58 86 := certify9R (by decide +kernel)
private theorem u67_11_7 : Slice9R s67 67 67 11 86 90 := certify9R (by decide +kernel)
private theorem u67_11_8 : Slice9R s67 67 67 11 90 93 := certify9R (by decide +kernel)
private theorem u67_11_9 : Slice9R s67 67 67 11 93 124 := certify9R (by decide +kernel)
private theorem u67_11_10 : Slice9R s67 67 67 11 124 157 := certify9R (by decide +kernel)
private theorem u67_11_11 : Slice9R s67 67 67 11 157 437 := certify9R (by decide +kernel)
private theorem u67_11_12 : Slice9R s67 67 67 11 437 648 := certify9R (by decide +kernel)
private theorem u67_11_13 : Slice9R s67 67 67 11 648 936 := certify9R (by decide +kernel)
private theorem u67_11_14 : Slice9R s67 67 67 11 936 1296 := certify9R (by decide +kernel)
private theorem run67_11 : Slice9R s67 67 67 11 0 1296 := (link9R (link9R (link9R u67_11_0 (link9R u67_11_1 u67_11_2)) (link9R (link9R u67_11_3 u67_11_4) (link9R u67_11_5 u67_11_6))) (link9R (link9R (link9R u67_11_7 u67_11_8) (link9R u67_11_9 u67_11_10)) (link9R (link9R u67_11_11 u67_11_12) (link9R u67_11_13 u67_11_14))))
private theorem u67_12_0 : Slice9R s67 67 67 12 0 17 := certify9R (by decide +kernel)
private theorem u67_12_1 : Slice9R s67 67 67 12 17 19 := certify9R (by decide +kernel)
private theorem u67_12_2 : Slice9R s67 67 67 12 19 21 := certify9R (by decide +kernel)
private theorem u67_12_3 : Slice9R s67 67 67 12 21 23 := certify9R (by decide +kernel)
private theorem u67_12_4 : Slice9R s67 67 67 12 23 50 := certify9R (by decide +kernel)
private theorem u67_12_5 : Slice9R s67 67 67 12 50 53 := certify9R (by decide +kernel)
private theorem u67_12_6 : Slice9R s67 67 67 12 53 55 := certify9R (by decide +kernel)
private theorem u67_12_7 : Slice9R s67 67 67 12 55 57 := certify9R (by decide +kernel)
private theorem u67_12_8 : Slice9R s67 67 67 12 57 86 := certify9R (by decide +kernel)
private theorem u67_12_9 : Slice9R s67 67 67 12 86 89 := certify9R (by decide +kernel)
private theorem u67_12_10 : Slice9R s67 67 67 12 89 120 := certify9R (by decide +kernel)
private theorem u67_12_11 : Slice9R s67 67 67 12 120 123 := certify9R (by decide +kernel)
private theorem u67_12_12 : Slice9R s67 67 67 12 123 155 := certify9R (by decide +kernel)
private theorem u67_12_13 : Slice9R s67 67 67 12 155 190 := certify9R (by decide +kernel)
private theorem u67_12_14 : Slice9R s67 67 67 12 190 472 := certify9R (by decide +kernel)
private theorem u67_12_15 : Slice9R s67 67 67 12 472 614 := certify9R (by decide +kernel)
private theorem u67_12_16 : Slice9R s67 67 67 12 614 1296 := certify9R (by decide +kernel)
private theorem run67_12 : Slice9R s67 67 67 12 0 1296 := (link9R (link9R (link9R (link9R u67_12_0 u67_12_1) (link9R u67_12_2 u67_12_3)) (link9R (link9R u67_12_4 u67_12_5) (link9R u67_12_6 u67_12_7))) (link9R (link9R (link9R u67_12_8 u67_12_9) (link9R u67_12_10 u67_12_11)) (link9R (link9R u67_12_12 u67_12_13) (link9R u67_12_14 (link9R u67_12_15 u67_12_16)))))
private theorem u67_13_0 : Slice9R s67 67 67 13 0 15 := certify9R (by decide +kernel)
private theorem u67_13_1 : Slice9R s67 67 67 13 15 17 := certify9R (by decide +kernel)
private theorem u67_13_2 : Slice9R s67 67 67 13 17 19 := certify9R (by decide +kernel)
private theorem u67_13_3 : Slice9R s67 67 67 13 19 21 := certify9R (by decide +kernel)
private theorem u67_13_4 : Slice9R s67 67 67 13 21 48 := certify9R (by decide +kernel)
private theorem u67_13_5 : Slice9R s67 67 67 13 48 50 := certify9R (by decide +kernel)
private theorem u67_13_6 : Slice9R s67 67 67 13 50 52 := certify9R (by decide +kernel)
private theorem u67_13_7 : Slice9R s67 67 67 13 52 54 := certify9R (by decide +kernel)
private theorem u67_13_8 : Slice9R s67 67 67 13 54 83 := certify9R (by decide +kernel)
private theorem u67_13_9 : Slice9R s67 67 67 13 83 85 := certify9R (by decide +kernel)
private theorem u67_13_10 : Slice9R s67 67 67 13 85 87 := certify9R (by decide +kernel)
private theorem u67_13_11 : Slice9R s67 67 67 13 87 118 := certify9R (by decide +kernel)
private theorem u67_13_12 : Slice9R s67 67 67 13 118 121 := certify9R (by decide +kernel)
private theorem u67_13_13 : Slice9R s67 67 67 13 121 155 := certify9R (by decide +kernel)
private theorem u67_13_14 : Slice9R s67 67 67 13 155 223 := certify9R (by decide +kernel)
private theorem u67_13_15 : Slice9R s67 67 67 13 223 364 := certify9R (by decide +kernel)
private theorem u67_13_16 : Slice9R s67 67 67 13 364 505 := certify9R (by decide +kernel)
private theorem u67_13_17 : Slice9R s67 67 67 13 505 792 := certify9R (by decide +kernel)
private theorem u67_13_18 : Slice9R s67 67 67 13 792 1296 := certify9R (by decide +kernel)
private theorem run67_13 : Slice9R s67 67 67 13 0 1296 := (link9R (link9R (link9R (link9R u67_13_0 u67_13_1) (link9R u67_13_2 u67_13_3)) (link9R (link9R u67_13_4 u67_13_5) (link9R u67_13_6 (link9R u67_13_7 u67_13_8)))) (link9R (link9R (link9R u67_13_9 u67_13_10) (link9R u67_13_11 (link9R u67_13_12 u67_13_13))) (link9R (link9R u67_13_14 u67_13_15) (link9R u67_13_16 (link9R u67_13_17 u67_13_18)))))
private theorem u67_14_0 : Slice9R s67 67 67 14 0 12 := certify9R (by decide +kernel)
private theorem u67_14_1 : Slice9R s67 67 67 14 12 14 := certify9R (by decide +kernel)
private theorem u67_14_2 : Slice9R s67 67 67 14 14 16 := certify9R (by decide +kernel)
private theorem u67_14_3 : Slice9R s67 67 67 14 16 18 := certify9R (by decide +kernel)
private theorem u67_14_4 : Slice9R s67 67 67 14 18 20 := certify9R (by decide +kernel)
private theorem u67_14_5 : Slice9R s67 67 67 14 20 46 := certify9R (by decide +kernel)
private theorem u67_14_6 : Slice9R s67 67 67 14 46 48 := certify9R (by decide +kernel)
private theorem u67_14_7 : Slice9R s67 67 67 14 48 50 := certify9R (by decide +kernel)
private theorem u67_14_8 : Slice9R s67 67 67 14 50 52 := certify9R (by decide +kernel)
private theorem u67_14_9 : Slice9R s67 67 67 14 52 79 := certify9R (by decide +kernel)
private theorem u67_14_10 : Slice9R s67 67 67 14 79 83 := certify9R (by decide +kernel)
private theorem u67_14_11 : Slice9R s67 67 67 14 83 85 := certify9R (by decide +kernel)
private theorem u67_14_12 : Slice9R s67 67 67 14 85 115 := certify9R (by decide +kernel)
private theorem u67_14_13 : Slice9R s67 67 67 14 115 118 := certify9R (by decide +kernel)
private theorem u67_14_14 : Slice9R s67 67 67 14 118 120 := certify9R (by decide +kernel)
private theorem u67_14_15 : Slice9R s67 67 67 14 120 152 := certify9R (by decide +kernel)
private theorem u67_14_16 : Slice9R s67 67 67 14 152 184 := certify9R (by decide +kernel)
private theorem u67_14_17 : Slice9R s67 67 67 14 184 221 := certify9R (by decide +kernel)
private theorem u67_14_18 : Slice9R s67 67 67 14 221 291 := certify9R (by decide +kernel)
private theorem u67_14_19 : Slice9R s67 67 67 14 291 362 := certify9R (by decide +kernel)
private theorem u67_14_20 : Slice9R s67 67 67 14 362 435 := certify9R (by decide +kernel)
private theorem u67_14_21 : Slice9R s67 67 67 14 435 1296 := certify9R (by decide +kernel)
private theorem run67_14 : Slice9R s67 67 67 14 0 1296 := (link9R (link9R (link9R (link9R u67_14_0 u67_14_1) (link9R u67_14_2 (link9R u67_14_3 u67_14_4))) (link9R (link9R u67_14_5 (link9R u67_14_6 u67_14_7)) (link9R u67_14_8 (link9R u67_14_9 u67_14_10)))) (link9R (link9R (link9R u67_14_11 u67_14_12) (link9R u67_14_13 (link9R u67_14_14 u67_14_15))) (link9R (link9R u67_14_16 (link9R u67_14_17 u67_14_18)) (link9R u67_14_19 (link9R u67_14_20 u67_14_21)))))
private theorem u67_15_0 : Slice9R s67 67 67 15 0 10 := certify9R (by decide +kernel)
private theorem u67_15_1 : Slice9R s67 67 67 15 10 12 := certify9R (by decide +kernel)
private theorem u67_15_2 : Slice9R s67 67 67 15 12 14 := certify9R (by decide +kernel)
private theorem u67_15_3 : Slice9R s67 67 67 15 14 16 := certify9R (by decide +kernel)
private theorem u67_15_4 : Slice9R s67 67 67 15 16 18 := certify9R (by decide +kernel)
private theorem u67_15_5 : Slice9R s67 67 67 15 18 44 := certify9R (by decide +kernel)
private theorem u67_15_6 : Slice9R s67 67 67 15 44 47 := certify9R (by decide +kernel)
private theorem u67_15_7 : Slice9R s67 67 67 15 47 49 := certify9R (by decide +kernel)
private theorem u67_15_8 : Slice9R s67 67 67 15 49 51 := certify9R (by decide +kernel)
private theorem u67_15_9 : Slice9R s67 67 67 15 51 80 := certify9R (by decide +kernel)
private theorem u67_15_10 : Slice9R s67 67 67 15 80 83 := certify9R (by decide +kernel)
private theorem u67_15_11 : Slice9R s67 67 67 15 83 85 := certify9R (by decide +kernel)
private theorem u67_15_12 : Slice9R s67 67 67 15 85 115 := certify9R (by decide +kernel)
private theorem u67_15_13 : Slice9R s67 67 67 15 115 118 := certify9R (by decide +kernel)
private theorem u67_15_14 : Slice9R s67 67 67 15 118 149 := certify9R (by decide +kernel)
private theorem u67_15_15 : Slice9R s67 67 67 15 149 153 := certify9R (by decide +kernel)
private theorem u67_15_16 : Slice9R s67 67 67 15 153 187 := certify9R (by decide +kernel)
private theorem u67_15_17 : Slice9R s67 67 67 15 187 255 := certify9R (by decide +kernel)
private theorem u67_15_18 : Slice9R s67 67 67 15 255 325 := certify9R (by decide +kernel)
private theorem u67_15_19 : Slice9R s67 67 67 15 325 399 := certify9R (by decide +kernel)
private theorem u67_15_20 : Slice9R s67 67 67 15 399 1296 := certify9R (by decide +kernel)
private theorem run67_15 : Slice9R s67 67 67 15 0 1296 := (link9R (link9R (link9R (link9R u67_15_0 u67_15_1) (link9R u67_15_2 (link9R u67_15_3 u67_15_4))) (link9R (link9R u67_15_5 u67_15_6) (link9R u67_15_7 (link9R u67_15_8 u67_15_9)))) (link9R (link9R (link9R u67_15_10 u67_15_11) (link9R u67_15_12 (link9R u67_15_13 u67_15_14))) (link9R (link9R u67_15_15 (link9R u67_15_16 u67_15_17)) (link9R u67_15_18 (link9R u67_15_19 u67_15_20)))))
private theorem u67_16_0 : Slice9R s67 67 67 16 0 9 := certify9R (by decide +kernel)
private theorem u67_16_1 : Slice9R s67 67 67 16 9 11 := certify9R (by decide +kernel)
private theorem u67_16_2 : Slice9R s67 67 67 16 11 13 := certify9R (by decide +kernel)
private theorem u67_16_3 : Slice9R s67 67 67 16 13 15 := certify9R (by decide +kernel)
private theorem u67_16_4 : Slice9R s67 67 67 16 15 40 := certify9R (by decide +kernel)
private theorem u67_16_5 : Slice9R s67 67 67 16 40 45 := certify9R (by decide +kernel)
private theorem u67_16_6 : Slice9R s67 67 67 16 45 47 := certify9R (by decide +kernel)
private theorem u67_16_7 : Slice9R s67 67 67 16 47 49 := certify9R (by decide +kernel)
private theorem u67_16_8 : Slice9R s67 67 67 16 49 79 := certify9R (by decide +kernel)
private theorem u67_16_9 : Slice9R s67 67 67 16 79 82 := certify9R (by decide +kernel)
private theorem u67_16_10 : Slice9R s67 67 67 16 82 84 := certify9R (by decide +kernel)
private theorem u67_16_11 : Slice9R s67 67 67 16 84 114 := certify9R (by decide +kernel)
private theorem u67_16_12 : Slice9R s67 67 67 16 114 117 := certify9R (by decide +kernel)
private theorem u67_16_13 : Slice9R s67 67 67 16 117 148 := certify9R (by decide +kernel)
private theorem u67_16_14 : Slice9R s67 67 67 16 148 152 := certify9R (by decide +kernel)
private theorem u67_16_15 : Slice9R s67 67 67 16 152 186 := certify9R (by decide +kernel)
private theorem u67_16_16 : Slice9R s67 67 67 16 186 254 := certify9R (by decide +kernel)
private theorem u67_16_17 : Slice9R s67 67 67 16 254 326 := certify9R (by decide +kernel)
private theorem u67_16_18 : Slice9R s67 67 67 16 326 434 := certify9R (by decide +kernel)
private theorem u67_16_19 : Slice9R s67 67 67 16 434 1296 := certify9R (by decide +kernel)
private theorem run67_16 : Slice9R s67 67 67 16 0 1296 := (link9R (link9R (link9R (link9R u67_16_0 u67_16_1) (link9R u67_16_2 (link9R u67_16_3 u67_16_4))) (link9R (link9R u67_16_5 u67_16_6) (link9R u67_16_7 (link9R u67_16_8 u67_16_9)))) (link9R (link9R (link9R u67_16_10 u67_16_11) (link9R u67_16_12 (link9R u67_16_13 u67_16_14))) (link9R (link9R u67_16_15 u67_16_16) (link9R u67_16_17 (link9R u67_16_18 u67_16_19)))))
private theorem u67_17_0 : Slice9R s67 67 67 17 0 9 := certify9R (by decide +kernel)
private theorem u67_17_1 : Slice9R s67 67 67 17 9 11 := certify9R (by decide +kernel)
private theorem u67_17_2 : Slice9R s67 67 67 17 11 13 := certify9R (by decide +kernel)
private theorem u67_17_3 : Slice9R s67 67 67 17 13 40 := certify9R (by decide +kernel)
private theorem u67_17_4 : Slice9R s67 67 67 17 40 45 := certify9R (by decide +kernel)
private theorem u67_17_5 : Slice9R s67 67 67 17 45 47 := certify9R (by decide +kernel)
private theorem u67_17_6 : Slice9R s67 67 67 17 47 75 := certify9R (by decide +kernel)
private theorem u67_17_7 : Slice9R s67 67 67 17 75 80 := certify9R (by decide +kernel)
private theorem u67_17_8 : Slice9R s67 67 67 17 80 82 := certify9R (by decide +kernel)
private theorem u67_17_9 : Slice9R s67 67 67 17 82 111 := certify9R (by decide +kernel)
private theorem u67_17_10 : Slice9R s67 67 67 17 111 116 := certify9R (by decide +kernel)
private theorem u67_17_11 : Slice9R s67 67 67 17 116 148 := certify9R (by decide +kernel)
private theorem u67_17_12 : Slice9R s67 67 67 17 148 182 := certify9R (by decide +kernel)
private theorem u67_17_13 : Slice9R s67 67 67 17 182 220 := certify9R (by decide +kernel)
private theorem u67_17_14 : Slice9R s67 67 67 17 220 291 := certify9R (by decide +kernel)
private theorem u67_17_15 : Slice9R s67 67 67 17 291 433 := certify9R (by decide +kernel)
private theorem u67_17_16 : Slice9R s67 67 67 17 433 1296 := certify9R (by decide +kernel)
private theorem run67_17 : Slice9R s67 67 67 17 0 1296 := (link9R (link9R (link9R (link9R u67_17_0 u67_17_1) (link9R u67_17_2 u67_17_3)) (link9R (link9R u67_17_4 u67_17_5) (link9R u67_17_6 u67_17_7))) (link9R (link9R (link9R u67_17_8 u67_17_9) (link9R u67_17_10 u67_17_11)) (link9R (link9R u67_17_12 u67_17_13) (link9R u67_17_14 (link9R u67_17_15 u67_17_16)))))
private theorem u67_18_0 : Slice9R s67 67 67 18 0 8 := certify9R (by decide +kernel)
private theorem u67_18_1 : Slice9R s67 67 67 18 8 10 := certify9R (by decide +kernel)
private theorem u67_18_2 : Slice9R s67 67 67 18 10 12 := certify9R (by decide +kernel)
private theorem u67_18_3 : Slice9R s67 67 67 18 12 39 := certify9R (by decide +kernel)
private theorem u67_18_4 : Slice9R s67 67 67 18 39 44 := certify9R (by decide +kernel)
private theorem u67_18_5 : Slice9R s67 67 67 18 44 46 := certify9R (by decide +kernel)
private theorem u67_18_6 : Slice9R s67 67 67 18 46 48 := certify9R (by decide +kernel)
private theorem u67_18_7 : Slice9R s67 67 67 18 48 78 := certify9R (by decide +kernel)
private theorem u67_18_8 : Slice9R s67 67 67 18 78 81 := certify9R (by decide +kernel)
private theorem u67_18_9 : Slice9R s67 67 67 18 81 111 := certify9R (by decide +kernel)
private theorem u67_18_10 : Slice9R s67 67 67 18 111 115 := certify9R (by decide +kernel)
private theorem u67_18_11 : Slice9R s67 67 67 18 115 148 := certify9R (by decide +kernel)
private theorem u67_18_12 : Slice9R s67 67 67 18 148 184 := certify9R (by decide +kernel)
private theorem u67_18_13 : Slice9R s67 67 67 18 184 255 := certify9R (by decide +kernel)
private theorem u67_18_14 : Slice9R s67 67 67 18 255 397 := certify9R (by decide +kernel)
private theorem u67_18_15 : Slice9R s67 67 67 18 397 1296 := certify9R (by decide +kernel)
private theorem run67_18 : Slice9R s67 67 67 18 0 1296 := (link9R (link9R (link9R (link9R u67_18_0 u67_18_1) (link9R u67_18_2 u67_18_3)) (link9R (link9R u67_18_4 u67_18_5) (link9R u67_18_6 u67_18_7))) (link9R (link9R (link9R u67_18_8 u67_18_9) (link9R u67_18_10 u67_18_11)) (link9R (link9R u67_18_12 u67_18_13) (link9R u67_18_14 u67_18_15))))
private theorem u67_19_0 : Slice9R s67 67 67 19 0 8 := certify9R (by decide +kernel)
private theorem u67_19_1 : Slice9R s67 67 67 19 8 10 := certify9R (by decide +kernel)
private theorem u67_19_2 : Slice9R s67 67 67 19 10 12 := certify9R (by decide +kernel)
private theorem u67_19_3 : Slice9R s67 67 67 19 12 42 := certify9R (by decide +kernel)
private theorem u67_19_4 : Slice9R s67 67 67 19 42 45 := certify9R (by decide +kernel)
private theorem u67_19_5 : Slice9R s67 67 67 19 45 47 := certify9R (by decide +kernel)
private theorem u67_19_6 : Slice9R s67 67 67 19 47 78 := certify9R (by decide +kernel)
private theorem u67_19_7 : Slice9R s67 67 67 19 78 81 := certify9R (by decide +kernel)
private theorem u67_19_8 : Slice9R s67 67 67 19 81 113 := certify9R (by decide +kernel)
private theorem u67_19_9 : Slice9R s67 67 67 19 113 147 := certify9R (by decide +kernel)
private theorem u67_19_10 : Slice9R s67 67 67 19 147 184 := certify9R (by decide +kernel)
private theorem u67_19_11 : Slice9R s67 67 67 19 184 289 := certify9R (by decide +kernel)
private theorem u67_19_12 : Slice9R s67 67 67 19 289 1296 := certify9R (by decide +kernel)
private theorem run67_19 : Slice9R s67 67 67 19 0 1296 := (link9R (link9R (link9R u67_19_0 (link9R u67_19_1 u67_19_2)) (link9R u67_19_3 (link9R u67_19_4 u67_19_5))) (link9R (link9R u67_19_6 (link9R u67_19_7 u67_19_8)) (link9R (link9R u67_19_9 u67_19_10) (link9R u67_19_11 u67_19_12))))
private theorem u67_20_0 : Slice9R s67 67 67 20 0 7 := certify9R (by decide +kernel)
private theorem u67_20_1 : Slice9R s67 67 67 20 7 9 := certify9R (by decide +kernel)
private theorem u67_20_2 : Slice9R s67 67 67 20 9 11 := certify9R (by decide +kernel)
private theorem u67_20_3 : Slice9R s67 67 67 20 11 42 := certify9R (by decide +kernel)
private theorem u67_20_4 : Slice9R s67 67 67 20 42 45 := certify9R (by decide +kernel)
private theorem u67_20_5 : Slice9R s67 67 67 20 45 75 := certify9R (by decide +kernel)
private theorem u67_20_6 : Slice9R s67 67 67 20 75 79 := certify9R (by decide +kernel)
private theorem u67_20_7 : Slice9R s67 67 67 20 79 112 := certify9R (by decide +kernel)
private theorem u67_20_8 : Slice9R s67 67 67 20 112 148 := certify9R (by decide +kernel)
private theorem u67_20_9 : Slice9R s67 67 67 20 148 254 := certify9R (by decide +kernel)
private theorem u67_20_10 : Slice9R s67 67 67 20 254 1296 := certify9R (by decide +kernel)
private theorem run67_20 : Slice9R s67 67 67 20 0 1296 := (link9R (link9R (link9R u67_20_0 u67_20_1) (link9R u67_20_2 (link9R u67_20_3 u67_20_4))) (link9R (link9R u67_20_5 (link9R u67_20_6 u67_20_7)) (link9R u67_20_8 (link9R u67_20_9 u67_20_10))))
private theorem u67_21_0 : Slice9R s67 67 67 21 0 7 := certify9R (by decide +kernel)
private theorem u67_21_1 : Slice9R s67 67 67 21 7 9 := certify9R (by decide +kernel)
private theorem u67_21_2 : Slice9R s67 67 67 21 9 39 := certify9R (by decide +kernel)
private theorem u67_21_3 : Slice9R s67 67 67 21 39 43 := certify9R (by decide +kernel)
private theorem u67_21_4 : Slice9R s67 67 67 21 43 45 := certify9R (by decide +kernel)
private theorem u67_21_5 : Slice9R s67 67 67 21 45 77 := certify9R (by decide +kernel)
private theorem u67_21_6 : Slice9R s67 67 67 21 77 111 := certify9R (by decide +kernel)
private theorem u67_21_7 : Slice9R s67 67 67 21 111 182 := certify9R (by decide +kernel)
private theorem u67_21_8 : Slice9R s67 67 67 21 182 1296 := certify9R (by decide +kernel)
private theorem run67_21 : Slice9R s67 67 67 21 0 1296 := (link9R (link9R (link9R u67_21_0 u67_21_1) (link9R u67_21_2 u67_21_3)) (link9R (link9R u67_21_4 u67_21_5) (link9R u67_21_6 (link9R u67_21_7 u67_21_8))))
private theorem u67_22_0 : Slice9R s67 67 67 22 0 7 := certify9R (by decide +kernel)
private theorem u67_22_1 : Slice9R s67 67 67 22 7 9 := certify9R (by decide +kernel)
private theorem u67_22_2 : Slice9R s67 67 67 22 9 39 := certify9R (by decide +kernel)
private theorem u67_22_3 : Slice9R s67 67 67 22 39 43 := certify9R (by decide +kernel)
private theorem u67_22_4 : Slice9R s67 67 67 22 43 76 := certify9R (by decide +kernel)
private theorem u67_22_5 : Slice9R s67 67 67 22 76 112 := certify9R (by decide +kernel)
private theorem u67_22_6 : Slice9R s67 67 67 22 112 253 := certify9R (by decide +kernel)
private theorem u67_22_7 : Slice9R s67 67 67 22 253 1296 := certify9R (by decide +kernel)
private theorem run67_22 : Slice9R s67 67 67 22 0 1296 := (link9R (link9R (link9R u67_22_0 u67_22_1) (link9R u67_22_2 u67_22_3)) (link9R (link9R u67_22_4 u67_22_5) (link9R u67_22_6 u67_22_7)))
private theorem u67_23_0 : Slice9R s67 67 67 23 0 7 := certify9R (by decide +kernel)
private theorem u67_23_1 : Slice9R s67 67 67 23 7 9 := certify9R (by decide +kernel)
private theorem u67_23_2 : Slice9R s67 67 67 23 9 41 := certify9R (by decide +kernel)
private theorem u67_23_3 : Slice9R s67 67 67 23 41 74 := certify9R (by decide +kernel)
private theorem u67_23_4 : Slice9R s67 67 67 23 74 145 := certify9R (by decide +kernel)
private theorem u67_23_5 : Slice9R s67 67 67 23 145 1296 := certify9R (by decide +kernel)
private theorem run67_23 : Slice9R s67 67 67 23 0 1296 := (link9R (link9R u67_23_0 (link9R u67_23_1 u67_23_2)) (link9R u67_23_3 (link9R u67_23_4 u67_23_5)))
private theorem u67_24_0 : Slice9R s67 67 67 24 0 7 := certify9R (by decide +kernel)
private theorem u67_24_1 : Slice9R s67 67 67 24 7 39 := certify9R (by decide +kernel)
private theorem u67_24_2 : Slice9R s67 67 67 24 39 75 := certify9R (by decide +kernel)
private theorem u67_24_3 : Slice9R s67 67 67 24 75 288 := certify9R (by decide +kernel)
private theorem u67_24_4 : Slice9R s67 67 67 24 288 1296 := certify9R (by decide +kernel)
private theorem run67_24 : Slice9R s67 67 67 24 0 1296 := (link9R (link9R u67_24_0 u67_24_1) (link9R u67_24_2 (link9R u67_24_3 u67_24_4)))
private theorem u67_25_0 : Slice9R s67 67 67 25 0 7 := certify9R (by decide +kernel)
private theorem u67_25_1 : Slice9R s67 67 67 25 7 41 := certify9R (by decide +kernel)
private theorem u67_25_2 : Slice9R s67 67 67 25 41 252 := certify9R (by decide +kernel)
private theorem u67_25_3 : Slice9R s67 67 67 25 252 1296 := certify9R (by decide +kernel)
private theorem run67_25 : Slice9R s67 67 67 25 0 1296 := (link9R (link9R u67_25_0 u67_25_1) (link9R u67_25_2 u67_25_3))
private theorem u67_26_0 : Slice9R s67 67 67 26 0 36 := certify9R (by decide +kernel)
private theorem u67_26_1 : Slice9R s67 67 67 26 36 1296 := certify9R (by decide +kernel)
private theorem run67_26 : Slice9R s67 67 67 26 0 1296 := (link9R u67_26_0 u67_26_1)
private theorem u67_27_0 : Slice9R s67 67 67 27 0 39 := certify9R (by decide +kernel)
private theorem u67_27_1 : Slice9R s67 67 67 27 39 1296 := certify9R (by decide +kernel)
private theorem run67_27 : Slice9R s67 67 67 27 0 1296 := (link9R u67_27_0 u67_27_1)
private theorem u67_28_0 : Slice9R s67 67 67 28 0 1296 := certify9R (by decide +kernel)
private theorem run67_28 : Slice9R s67 67 67 28 0 1296 := u67_28_0
private theorem u67_29_0 : Slice9R s67 67 67 29 0 1296 := certify9R (by decide +kernel)
private theorem run67_29 : Slice9R s67 67 67 29 0 1296 := u67_29_0
private theorem u67_30_0 : Slice9R s67 67 67 30 0 1296 := certify9R (by decide +kernel)
private theorem run67_30 : Slice9R s67 67 67 30 0 1296 := u67_30_0
private theorem u67_31_0 : Slice9R s67 67 67 31 0 1296 := certify9R (by decide +kernel)
private theorem run67_31 : Slice9R s67 67 67 31 0 1296 := u67_31_0
private theorem u67_32_0 : Slice9R s67 67 67 32 0 1296 := certify9R (by decide +kernel)
private theorem run67_32 : Slice9R s67 67 67 32 0 1296 := u67_32_0
theorem full67 : Full9R s67 67 67 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run67_7
  by_cases e8 : q = 8
  · subst q; exact run67_8
  by_cases e9 : q = 9
  · subst q; exact run67_9
  by_cases e10 : q = 10
  · subst q; exact run67_10
  by_cases e11 : q = 11
  · subst q; exact run67_11
  by_cases e12 : q = 12
  · subst q; exact run67_12
  by_cases e13 : q = 13
  · subst q; exact run67_13
  by_cases e14 : q = 14
  · subst q; exact run67_14
  by_cases e15 : q = 15
  · subst q; exact run67_15
  by_cases e16 : q = 16
  · subst q; exact run67_16
  by_cases e17 : q = 17
  · subst q; exact run67_17
  by_cases e18 : q = 18
  · subst q; exact run67_18
  by_cases e19 : q = 19
  · subst q; exact run67_19
  by_cases e20 : q = 20
  · subst q; exact run67_20
  by_cases e21 : q = 21
  · subst q; exact run67_21
  by_cases e22 : q = 22
  · subst q; exact run67_22
  by_cases e23 : q = 23
  · subst q; exact run67_23
  by_cases e24 : q = 24
  · subst q; exact run67_24
  by_cases e25 : q = 25
  · subst q; exact run67_25
  by_cases e26 : q = 26
  · subst q; exact run67_26
  by_cases e27 : q = 27
  · subst q; exact run67_27
  by_cases e28 : q = 28
  · subst q; exact run67_28
  by_cases e29 : q = 29
  · subst q; exact run67_29
  by_cases e30 : q = 30
  · subst q; exact run67_30
  by_cases e31 : q = 31
  · subst q; exact run67_31
  by_cases e32 : q = 32
  · subst q; exact run67_32
  omega
end E612.Odd.Keel.Low
