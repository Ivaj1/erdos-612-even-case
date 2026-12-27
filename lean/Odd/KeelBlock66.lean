import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s66 : Stream := keelInput% 66 66 ".lake/keel/66-66.bin"
theorem grid66 : grid 66 = true := by decide +kernel
theorem page66 : pages s66 66 66 = true := by decide +kernel
theorem cap66 : SharpR s66 66 66 := by unfold SharpR; decide +kernel
private theorem u66_7_0 : Slice9R s66 66 66 7 0 1296 := certify9R (by decide +kernel)
private theorem run66_7 : Slice9R s66 66 66 7 0 1296 := u66_7_0
private theorem u66_8_0 : Slice9R s66 66 66 8 0 1296 := certify9R (by decide +kernel)
private theorem run66_8 : Slice9R s66 66 66 8 0 1296 := u66_8_0
private theorem u66_9_0 : Slice9R s66 66 66 9 0 31 := certify9R (by decide +kernel)
private theorem u66_9_1 : Slice9R s66 66 66 9 31 96 := certify9R (by decide +kernel)
private theorem u66_9_2 : Slice9R s66 66 66 9 96 1296 := certify9R (by decide +kernel)
private theorem run66_9 : Slice9R s66 66 66 9 0 1296 := (link9R u66_9_0 (link9R u66_9_1 u66_9_2))
private theorem u66_10_0 : Slice9R s66 66 66 10 0 23 := certify9R (by decide +kernel)
private theorem u66_10_1 : Slice9R s66 66 66 10 23 27 := certify9R (by decide +kernel)
private theorem u66_10_2 : Slice9R s66 66 66 10 27 56 := certify9R (by decide +kernel)
private theorem u66_10_3 : Slice9R s66 66 66 10 56 60 := certify9R (by decide +kernel)
private theorem u66_10_4 : Slice9R s66 66 66 10 60 91 := certify9R (by decide +kernel)
private theorem u66_10_5 : Slice9R s66 66 66 10 91 95 := certify9R (by decide +kernel)
private theorem u66_10_6 : Slice9R s66 66 66 10 95 128 := certify9R (by decide +kernel)
private theorem u66_10_7 : Slice9R s66 66 66 10 128 684 := certify9R (by decide +kernel)
private theorem u66_10_8 : Slice9R s66 66 66 10 684 900 := certify9R (by decide +kernel)
private theorem u66_10_9 : Slice9R s66 66 66 10 900 1296 := certify9R (by decide +kernel)
private theorem run66_10 : Slice9R s66 66 66 10 0 1296 := (link9R (link9R (link9R u66_10_0 u66_10_1) (link9R u66_10_2 (link9R u66_10_3 u66_10_4))) (link9R (link9R u66_10_5 u66_10_6) (link9R u66_10_7 (link9R u66_10_8 u66_10_9))))
private theorem u66_11_0 : Slice9R s66 66 66 11 0 19 := certify9R (by decide +kernel)
private theorem u66_11_1 : Slice9R s66 66 66 11 19 22 := certify9R (by decide +kernel)
private theorem u66_11_2 : Slice9R s66 66 66 11 22 25 := certify9R (by decide +kernel)
private theorem u66_11_3 : Slice9R s66 66 66 11 25 51 := certify9R (by decide +kernel)
private theorem u66_11_4 : Slice9R s66 66 66 11 51 54 := certify9R (by decide +kernel)
private theorem u66_11_5 : Slice9R s66 66 66 11 54 57 := certify9R (by decide +kernel)
private theorem u66_11_6 : Slice9R s66 66 66 11 57 60 := certify9R (by decide +kernel)
private theorem u66_11_7 : Slice9R s66 66 66 11 60 89 := certify9R (by decide +kernel)
private theorem u66_11_8 : Slice9R s66 66 66 11 89 92 := certify9R (by decide +kernel)
private theorem u66_11_9 : Slice9R s66 66 66 11 92 123 := certify9R (by decide +kernel)
private theorem u66_11_10 : Slice9R s66 66 66 11 123 126 := certify9R (by decide +kernel)
private theorem u66_11_11 : Slice9R s66 66 66 11 126 159 := certify9R (by decide +kernel)
private theorem u66_11_12 : Slice9R s66 66 66 11 159 544 := certify9R (by decide +kernel)
private theorem u66_11_13 : Slice9R s66 66 66 11 544 721 := certify9R (by decide +kernel)
private theorem u66_11_14 : Slice9R s66 66 66 11 721 1296 := certify9R (by decide +kernel)
private theorem run66_11 : Slice9R s66 66 66 11 0 1296 := (link9R (link9R (link9R u66_11_0 (link9R u66_11_1 u66_11_2)) (link9R (link9R u66_11_3 u66_11_4) (link9R u66_11_5 u66_11_6))) (link9R (link9R (link9R u66_11_7 u66_11_8) (link9R u66_11_9 u66_11_10)) (link9R (link9R u66_11_11 u66_11_12) (link9R u66_11_13 u66_11_14))))
private theorem u66_12_0 : Slice9R s66 66 66 12 0 17 := certify9R (by decide +kernel)
private theorem u66_12_1 : Slice9R s66 66 66 12 17 20 := certify9R (by decide +kernel)
private theorem u66_12_2 : Slice9R s66 66 66 12 20 23 := certify9R (by decide +kernel)
private theorem u66_12_3 : Slice9R s66 66 66 12 23 50 := certify9R (by decide +kernel)
private theorem u66_12_4 : Slice9R s66 66 66 12 50 53 := certify9R (by decide +kernel)
private theorem u66_12_5 : Slice9R s66 66 66 12 53 56 := certify9R (by decide +kernel)
private theorem u66_12_6 : Slice9R s66 66 66 12 56 85 := certify9R (by decide +kernel)
private theorem u66_12_7 : Slice9R s66 66 66 12 85 88 := certify9R (by decide +kernel)
private theorem u66_12_8 : Slice9R s66 66 66 12 88 119 := certify9R (by decide +kernel)
private theorem u66_12_9 : Slice9R s66 66 66 12 119 122 := certify9R (by decide +kernel)
private theorem u66_12_10 : Slice9R s66 66 66 12 122 154 := certify9R (by decide +kernel)
private theorem u66_12_11 : Slice9R s66 66 66 12 154 189 := certify9R (by decide +kernel)
private theorem u66_12_12 : Slice9R s66 66 66 12 189 436 := certify9R (by decide +kernel)
private theorem u66_12_13 : Slice9R s66 66 66 12 436 579 := certify9R (by decide +kernel)
private theorem u66_12_14 : Slice9R s66 66 66 12 579 1296 := certify9R (by decide +kernel)
private theorem run66_12 : Slice9R s66 66 66 12 0 1296 := (link9R (link9R (link9R u66_12_0 (link9R u66_12_1 u66_12_2)) (link9R (link9R u66_12_3 u66_12_4) (link9R u66_12_5 u66_12_6))) (link9R (link9R (link9R u66_12_7 u66_12_8) (link9R u66_12_9 u66_12_10)) (link9R (link9R u66_12_11 u66_12_12) (link9R u66_12_13 u66_12_14))))
private theorem u66_13_0 : Slice9R s66 66 66 13 0 15 := certify9R (by decide +kernel)
private theorem u66_13_1 : Slice9R s66 66 66 13 15 17 := certify9R (by decide +kernel)
private theorem u66_13_2 : Slice9R s66 66 66 13 17 19 := certify9R (by decide +kernel)
private theorem u66_13_3 : Slice9R s66 66 66 13 19 21 := certify9R (by decide +kernel)
private theorem u66_13_4 : Slice9R s66 66 66 13 21 48 := certify9R (by decide +kernel)
private theorem u66_13_5 : Slice9R s66 66 66 13 48 50 := certify9R (by decide +kernel)
private theorem u66_13_6 : Slice9R s66 66 66 13 50 52 := certify9R (by decide +kernel)
private theorem u66_13_7 : Slice9R s66 66 66 13 52 54 := certify9R (by decide +kernel)
private theorem u66_13_8 : Slice9R s66 66 66 13 54 83 := certify9R (by decide +kernel)
private theorem u66_13_9 : Slice9R s66 66 66 13 83 85 := certify9R (by decide +kernel)
private theorem u66_13_10 : Slice9R s66 66 66 13 85 87 := certify9R (by decide +kernel)
private theorem u66_13_11 : Slice9R s66 66 66 13 87 118 := certify9R (by decide +kernel)
private theorem u66_13_12 : Slice9R s66 66 66 13 118 121 := certify9R (by decide +kernel)
private theorem u66_13_13 : Slice9R s66 66 66 13 121 155 := certify9R (by decide +kernel)
private theorem u66_13_14 : Slice9R s66 66 66 13 155 223 := certify9R (by decide +kernel)
private theorem u66_13_15 : Slice9R s66 66 66 13 223 398 := certify9R (by decide +kernel)
private theorem u66_13_16 : Slice9R s66 66 66 13 398 540 := certify9R (by decide +kernel)
private theorem u66_13_17 : Slice9R s66 66 66 13 540 1296 := certify9R (by decide +kernel)
private theorem run66_13 : Slice9R s66 66 66 13 0 1296 := (link9R (link9R (link9R (link9R u66_13_0 u66_13_1) (link9R u66_13_2 u66_13_3)) (link9R (link9R u66_13_4 u66_13_5) (link9R u66_13_6 (link9R u66_13_7 u66_13_8)))) (link9R (link9R (link9R u66_13_9 u66_13_10) (link9R u66_13_11 u66_13_12)) (link9R (link9R u66_13_13 u66_13_14) (link9R u66_13_15 (link9R u66_13_16 u66_13_17)))))
private theorem u66_14_0 : Slice9R s66 66 66 14 0 12 := certify9R (by decide +kernel)
private theorem u66_14_1 : Slice9R s66 66 66 14 12 14 := certify9R (by decide +kernel)
private theorem u66_14_2 : Slice9R s66 66 66 14 14 16 := certify9R (by decide +kernel)
private theorem u66_14_3 : Slice9R s66 66 66 14 16 18 := certify9R (by decide +kernel)
private theorem u66_14_4 : Slice9R s66 66 66 14 18 20 := certify9R (by decide +kernel)
private theorem u66_14_5 : Slice9R s66 66 66 14 20 46 := certify9R (by decide +kernel)
private theorem u66_14_6 : Slice9R s66 66 66 14 46 48 := certify9R (by decide +kernel)
private theorem u66_14_7 : Slice9R s66 66 66 14 48 50 := certify9R (by decide +kernel)
private theorem u66_14_8 : Slice9R s66 66 66 14 50 52 := certify9R (by decide +kernel)
private theorem u66_14_9 : Slice9R s66 66 66 14 52 79 := certify9R (by decide +kernel)
private theorem u66_14_10 : Slice9R s66 66 66 14 79 83 := certify9R (by decide +kernel)
private theorem u66_14_11 : Slice9R s66 66 66 14 83 85 := certify9R (by decide +kernel)
private theorem u66_14_12 : Slice9R s66 66 66 14 85 115 := certify9R (by decide +kernel)
private theorem u66_14_13 : Slice9R s66 66 66 14 115 118 := certify9R (by decide +kernel)
private theorem u66_14_14 : Slice9R s66 66 66 14 118 120 := certify9R (by decide +kernel)
private theorem u66_14_15 : Slice9R s66 66 66 14 120 152 := certify9R (by decide +kernel)
private theorem u66_14_16 : Slice9R s66 66 66 14 152 184 := certify9R (by decide +kernel)
private theorem u66_14_17 : Slice9R s66 66 66 14 184 221 := certify9R (by decide +kernel)
private theorem u66_14_18 : Slice9R s66 66 66 14 221 292 := certify9R (by decide +kernel)
private theorem u66_14_19 : Slice9R s66 66 66 14 292 363 := certify9R (by decide +kernel)
private theorem u66_14_20 : Slice9R s66 66 66 14 363 469 := certify9R (by decide +kernel)
private theorem u66_14_21 : Slice9R s66 66 66 14 469 1296 := certify9R (by decide +kernel)
private theorem run66_14 : Slice9R s66 66 66 14 0 1296 := (link9R (link9R (link9R (link9R u66_14_0 u66_14_1) (link9R u66_14_2 (link9R u66_14_3 u66_14_4))) (link9R (link9R u66_14_5 (link9R u66_14_6 u66_14_7)) (link9R u66_14_8 (link9R u66_14_9 u66_14_10)))) (link9R (link9R (link9R u66_14_11 u66_14_12) (link9R u66_14_13 (link9R u66_14_14 u66_14_15))) (link9R (link9R u66_14_16 (link9R u66_14_17 u66_14_18)) (link9R u66_14_19 (link9R u66_14_20 u66_14_21)))))
private theorem u66_15_0 : Slice9R s66 66 66 15 0 10 := certify9R (by decide +kernel)
private theorem u66_15_1 : Slice9R s66 66 66 15 10 12 := certify9R (by decide +kernel)
private theorem u66_15_2 : Slice9R s66 66 66 15 12 14 := certify9R (by decide +kernel)
private theorem u66_15_3 : Slice9R s66 66 66 15 14 16 := certify9R (by decide +kernel)
private theorem u66_15_4 : Slice9R s66 66 66 15 16 18 := certify9R (by decide +kernel)
private theorem u66_15_5 : Slice9R s66 66 66 15 18 44 := certify9R (by decide +kernel)
private theorem u66_15_6 : Slice9R s66 66 66 15 44 47 := certify9R (by decide +kernel)
private theorem u66_15_7 : Slice9R s66 66 66 15 47 49 := certify9R (by decide +kernel)
private theorem u66_15_8 : Slice9R s66 66 66 15 49 51 := certify9R (by decide +kernel)
private theorem u66_15_9 : Slice9R s66 66 66 15 51 80 := certify9R (by decide +kernel)
private theorem u66_15_10 : Slice9R s66 66 66 15 80 83 := certify9R (by decide +kernel)
private theorem u66_15_11 : Slice9R s66 66 66 15 83 85 := certify9R (by decide +kernel)
private theorem u66_15_12 : Slice9R s66 66 66 15 85 115 := certify9R (by decide +kernel)
private theorem u66_15_13 : Slice9R s66 66 66 15 115 118 := certify9R (by decide +kernel)
private theorem u66_15_14 : Slice9R s66 66 66 15 118 149 := certify9R (by decide +kernel)
private theorem u66_15_15 : Slice9R s66 66 66 15 149 153 := certify9R (by decide +kernel)
private theorem u66_15_16 : Slice9R s66 66 66 15 153 187 := certify9R (by decide +kernel)
private theorem u66_15_17 : Slice9R s66 66 66 15 187 256 := certify9R (by decide +kernel)
private theorem u66_15_18 : Slice9R s66 66 66 15 256 327 := certify9R (by decide +kernel)
private theorem u66_15_19 : Slice9R s66 66 66 15 327 433 := certify9R (by decide +kernel)
private theorem u66_15_20 : Slice9R s66 66 66 15 433 1296 := certify9R (by decide +kernel)
private theorem run66_15 : Slice9R s66 66 66 15 0 1296 := (link9R (link9R (link9R (link9R u66_15_0 u66_15_1) (link9R u66_15_2 (link9R u66_15_3 u66_15_4))) (link9R (link9R u66_15_5 u66_15_6) (link9R u66_15_7 (link9R u66_15_8 u66_15_9)))) (link9R (link9R (link9R u66_15_10 u66_15_11) (link9R u66_15_12 (link9R u66_15_13 u66_15_14))) (link9R (link9R u66_15_15 (link9R u66_15_16 u66_15_17)) (link9R u66_15_18 (link9R u66_15_19 u66_15_20)))))
private theorem u66_16_0 : Slice9R s66 66 66 16 0 9 := certify9R (by decide +kernel)
private theorem u66_16_1 : Slice9R s66 66 66 16 9 11 := certify9R (by decide +kernel)
private theorem u66_16_2 : Slice9R s66 66 66 16 11 13 := certify9R (by decide +kernel)
private theorem u66_16_3 : Slice9R s66 66 66 16 13 15 := certify9R (by decide +kernel)
private theorem u66_16_4 : Slice9R s66 66 66 16 15 40 := certify9R (by decide +kernel)
private theorem u66_16_5 : Slice9R s66 66 66 16 40 45 := certify9R (by decide +kernel)
private theorem u66_16_6 : Slice9R s66 66 66 16 45 47 := certify9R (by decide +kernel)
private theorem u66_16_7 : Slice9R s66 66 66 16 47 49 := certify9R (by decide +kernel)
private theorem u66_16_8 : Slice9R s66 66 66 16 49 79 := certify9R (by decide +kernel)
private theorem u66_16_9 : Slice9R s66 66 66 16 79 82 := certify9R (by decide +kernel)
private theorem u66_16_10 : Slice9R s66 66 66 16 82 84 := certify9R (by decide +kernel)
private theorem u66_16_11 : Slice9R s66 66 66 16 84 115 := certify9R (by decide +kernel)
private theorem u66_16_12 : Slice9R s66 66 66 16 115 118 := certify9R (by decide +kernel)
private theorem u66_16_13 : Slice9R s66 66 66 16 118 150 := certify9R (by decide +kernel)
private theorem u66_16_14 : Slice9R s66 66 66 16 150 183 := certify9R (by decide +kernel)
private theorem u66_16_15 : Slice9R s66 66 66 16 183 220 := certify9R (by decide +kernel)
private theorem u66_16_16 : Slice9R s66 66 66 16 220 290 := certify9R (by decide +kernel)
private theorem u66_16_17 : Slice9R s66 66 66 16 290 363 := certify9R (by decide +kernel)
private theorem u66_16_18 : Slice9R s66 66 66 16 363 1296 := certify9R (by decide +kernel)
private theorem run66_16 : Slice9R s66 66 66 16 0 1296 := (link9R (link9R (link9R (link9R u66_16_0 u66_16_1) (link9R u66_16_2 u66_16_3)) (link9R (link9R u66_16_4 u66_16_5) (link9R u66_16_6 (link9R u66_16_7 u66_16_8)))) (link9R (link9R (link9R u66_16_9 u66_16_10) (link9R u66_16_11 (link9R u66_16_12 u66_16_13))) (link9R (link9R u66_16_14 u66_16_15) (link9R u66_16_16 (link9R u66_16_17 u66_16_18)))))
private theorem u66_17_0 : Slice9R s66 66 66 17 0 9 := certify9R (by decide +kernel)
private theorem u66_17_1 : Slice9R s66 66 66 17 9 11 := certify9R (by decide +kernel)
private theorem u66_17_2 : Slice9R s66 66 66 17 11 13 := certify9R (by decide +kernel)
private theorem u66_17_3 : Slice9R s66 66 66 17 13 40 := certify9R (by decide +kernel)
private theorem u66_17_4 : Slice9R s66 66 66 17 40 45 := certify9R (by decide +kernel)
private theorem u66_17_5 : Slice9R s66 66 66 17 45 47 := certify9R (by decide +kernel)
private theorem u66_17_6 : Slice9R s66 66 66 17 47 76 := certify9R (by decide +kernel)
private theorem u66_17_7 : Slice9R s66 66 66 17 76 80 := certify9R (by decide +kernel)
private theorem u66_17_8 : Slice9R s66 66 66 17 80 82 := certify9R (by decide +kernel)
private theorem u66_17_9 : Slice9R s66 66 66 17 82 112 := certify9R (by decide +kernel)
private theorem u66_17_10 : Slice9R s66 66 66 17 112 116 := certify9R (by decide +kernel)
private theorem u66_17_11 : Slice9R s66 66 66 17 116 148 := certify9R (by decide +kernel)
private theorem u66_17_12 : Slice9R s66 66 66 17 148 182 := certify9R (by decide +kernel)
private theorem u66_17_13 : Slice9R s66 66 66 17 182 220 := certify9R (by decide +kernel)
private theorem u66_17_14 : Slice9R s66 66 66 17 220 291 := certify9R (by decide +kernel)
private theorem u66_17_15 : Slice9R s66 66 66 17 291 433 := certify9R (by decide +kernel)
private theorem u66_17_16 : Slice9R s66 66 66 17 433 1296 := certify9R (by decide +kernel)
private theorem run66_17 : Slice9R s66 66 66 17 0 1296 := (link9R (link9R (link9R (link9R u66_17_0 u66_17_1) (link9R u66_17_2 u66_17_3)) (link9R (link9R u66_17_4 u66_17_5) (link9R u66_17_6 u66_17_7))) (link9R (link9R (link9R u66_17_8 u66_17_9) (link9R u66_17_10 u66_17_11)) (link9R (link9R u66_17_12 u66_17_13) (link9R u66_17_14 (link9R u66_17_15 u66_17_16)))))
private theorem u66_18_0 : Slice9R s66 66 66 18 0 8 := certify9R (by decide +kernel)
private theorem u66_18_1 : Slice9R s66 66 66 18 8 10 := certify9R (by decide +kernel)
private theorem u66_18_2 : Slice9R s66 66 66 18 10 12 := certify9R (by decide +kernel)
private theorem u66_18_3 : Slice9R s66 66 66 18 12 40 := certify9R (by decide +kernel)
private theorem u66_18_4 : Slice9R s66 66 66 18 40 44 := certify9R (by decide +kernel)
private theorem u66_18_5 : Slice9R s66 66 66 18 44 46 := certify9R (by decide +kernel)
private theorem u66_18_6 : Slice9R s66 66 66 18 46 48 := certify9R (by decide +kernel)
private theorem u66_18_7 : Slice9R s66 66 66 18 48 78 := certify9R (by decide +kernel)
private theorem u66_18_8 : Slice9R s66 66 66 18 78 81 := certify9R (by decide +kernel)
private theorem u66_18_9 : Slice9R s66 66 66 18 81 111 := certify9R (by decide +kernel)
private theorem u66_18_10 : Slice9R s66 66 66 18 111 116 := certify9R (by decide +kernel)
private theorem u66_18_11 : Slice9R s66 66 66 18 116 150 := certify9R (by decide +kernel)
private theorem u66_18_12 : Slice9R s66 66 66 18 150 219 := certify9R (by decide +kernel)
private theorem u66_18_13 : Slice9R s66 66 66 18 219 291 := certify9R (by decide +kernel)
private theorem u66_18_14 : Slice9R s66 66 66 18 291 1296 := certify9R (by decide +kernel)
private theorem run66_18 : Slice9R s66 66 66 18 0 1296 := (link9R (link9R (link9R u66_18_0 (link9R u66_18_1 u66_18_2)) (link9R (link9R u66_18_3 u66_18_4) (link9R u66_18_5 u66_18_6))) (link9R (link9R (link9R u66_18_7 u66_18_8) (link9R u66_18_9 u66_18_10)) (link9R (link9R u66_18_11 u66_18_12) (link9R u66_18_13 u66_18_14))))
private theorem u66_19_0 : Slice9R s66 66 66 19 0 8 := certify9R (by decide +kernel)
private theorem u66_19_1 : Slice9R s66 66 66 19 8 10 := certify9R (by decide +kernel)
private theorem u66_19_2 : Slice9R s66 66 66 19 10 12 := certify9R (by decide +kernel)
private theorem u66_19_3 : Slice9R s66 66 66 19 12 42 := certify9R (by decide +kernel)
private theorem u66_19_4 : Slice9R s66 66 66 19 42 45 := certify9R (by decide +kernel)
private theorem u66_19_5 : Slice9R s66 66 66 19 45 47 := certify9R (by decide +kernel)
private theorem u66_19_6 : Slice9R s66 66 66 19 47 78 := certify9R (by decide +kernel)
private theorem u66_19_7 : Slice9R s66 66 66 19 78 81 := certify9R (by decide +kernel)
private theorem u66_19_8 : Slice9R s66 66 66 19 81 114 := certify9R (by decide +kernel)
private theorem u66_19_9 : Slice9R s66 66 66 19 114 148 := certify9R (by decide +kernel)
private theorem u66_19_10 : Slice9R s66 66 66 19 148 218 := certify9R (by decide +kernel)
private theorem u66_19_11 : Slice9R s66 66 66 19 218 326 := certify9R (by decide +kernel)
private theorem u66_19_12 : Slice9R s66 66 66 19 326 1296 := certify9R (by decide +kernel)
private theorem run66_19 : Slice9R s66 66 66 19 0 1296 := (link9R (link9R (link9R u66_19_0 (link9R u66_19_1 u66_19_2)) (link9R u66_19_3 (link9R u66_19_4 u66_19_5))) (link9R (link9R u66_19_6 (link9R u66_19_7 u66_19_8)) (link9R (link9R u66_19_9 u66_19_10) (link9R u66_19_11 u66_19_12))))
private theorem u66_20_0 : Slice9R s66 66 66 20 0 8 := certify9R (by decide +kernel)
private theorem u66_20_1 : Slice9R s66 66 66 20 8 10 := certify9R (by decide +kernel)
private theorem u66_20_2 : Slice9R s66 66 66 20 10 39 := certify9R (by decide +kernel)
private theorem u66_20_3 : Slice9R s66 66 66 20 39 44 := certify9R (by decide +kernel)
private theorem u66_20_4 : Slice9R s66 66 66 20 44 46 := certify9R (by decide +kernel)
private theorem u66_20_5 : Slice9R s66 66 66 20 46 77 := certify9R (by decide +kernel)
private theorem u66_20_6 : Slice9R s66 66 66 20 77 80 := certify9R (by decide +kernel)
private theorem u66_20_7 : Slice9R s66 66 66 20 80 113 := certify9R (by decide +kernel)
private theorem u66_20_8 : Slice9R s66 66 66 20 113 180 := certify9R (by decide +kernel)
private theorem u66_20_9 : Slice9R s66 66 66 20 180 289 := certify9R (by decide +kernel)
private theorem u66_20_10 : Slice9R s66 66 66 20 289 1296 := certify9R (by decide +kernel)
private theorem run66_20 : Slice9R s66 66 66 20 0 1296 := (link9R (link9R (link9R u66_20_0 u66_20_1) (link9R u66_20_2 (link9R u66_20_3 u66_20_4))) (link9R (link9R u66_20_5 (link9R u66_20_6 u66_20_7)) (link9R u66_20_8 (link9R u66_20_9 u66_20_10))))
private theorem u66_21_0 : Slice9R s66 66 66 21 0 7 := certify9R (by decide +kernel)
private theorem u66_21_1 : Slice9R s66 66 66 21 7 9 := certify9R (by decide +kernel)
private theorem u66_21_2 : Slice9R s66 66 66 21 9 39 := certify9R (by decide +kernel)
private theorem u66_21_3 : Slice9R s66 66 66 21 39 43 := certify9R (by decide +kernel)
private theorem u66_21_4 : Slice9R s66 66 66 21 43 45 := certify9R (by decide +kernel)
private theorem u66_21_5 : Slice9R s66 66 66 21 45 77 := certify9R (by decide +kernel)
private theorem u66_21_6 : Slice9R s66 66 66 21 77 111 := certify9R (by decide +kernel)
private theorem u66_21_7 : Slice9R s66 66 66 21 111 182 := certify9R (by decide +kernel)
private theorem u66_21_8 : Slice9R s66 66 66 21 182 1296 := certify9R (by decide +kernel)
private theorem run66_21 : Slice9R s66 66 66 21 0 1296 := (link9R (link9R (link9R u66_21_0 u66_21_1) (link9R u66_21_2 u66_21_3)) (link9R (link9R u66_21_4 u66_21_5) (link9R u66_21_6 (link9R u66_21_7 u66_21_8))))
private theorem u66_22_0 : Slice9R s66 66 66 22 0 7 := certify9R (by decide +kernel)
private theorem u66_22_1 : Slice9R s66 66 66 22 7 9 := certify9R (by decide +kernel)
private theorem u66_22_2 : Slice9R s66 66 66 22 9 39 := certify9R (by decide +kernel)
private theorem u66_22_3 : Slice9R s66 66 66 22 39 43 := certify9R (by decide +kernel)
private theorem u66_22_4 : Slice9R s66 66 66 22 43 76 := certify9R (by decide +kernel)
private theorem u66_22_5 : Slice9R s66 66 66 22 76 112 := certify9R (by decide +kernel)
private theorem u66_22_6 : Slice9R s66 66 66 22 112 253 := certify9R (by decide +kernel)
private theorem u66_22_7 : Slice9R s66 66 66 22 253 1296 := certify9R (by decide +kernel)
private theorem run66_22 : Slice9R s66 66 66 22 0 1296 := (link9R (link9R (link9R u66_22_0 u66_22_1) (link9R u66_22_2 u66_22_3)) (link9R (link9R u66_22_4 u66_22_5) (link9R u66_22_6 u66_22_7)))
private theorem u66_23_0 : Slice9R s66 66 66 23 0 7 := certify9R (by decide +kernel)
private theorem u66_23_1 : Slice9R s66 66 66 23 7 9 := certify9R (by decide +kernel)
private theorem u66_23_2 : Slice9R s66 66 66 23 9 41 := certify9R (by decide +kernel)
private theorem u66_23_3 : Slice9R s66 66 66 23 41 75 := certify9R (by decide +kernel)
private theorem u66_23_4 : Slice9R s66 66 66 23 75 146 := certify9R (by decide +kernel)
private theorem u66_23_5 : Slice9R s66 66 66 23 146 1296 := certify9R (by decide +kernel)
private theorem run66_23 : Slice9R s66 66 66 23 0 1296 := (link9R (link9R u66_23_0 (link9R u66_23_1 u66_23_2)) (link9R u66_23_3 (link9R u66_23_4 u66_23_5)))
private theorem u66_24_0 : Slice9R s66 66 66 24 0 7 := certify9R (by decide +kernel)
private theorem u66_24_1 : Slice9R s66 66 66 24 7 40 := certify9R (by decide +kernel)
private theorem u66_24_2 : Slice9R s66 66 66 24 40 76 := certify9R (by decide +kernel)
private theorem u66_24_3 : Slice9R s66 66 66 24 76 1296 := certify9R (by decide +kernel)
private theorem run66_24 : Slice9R s66 66 66 24 0 1296 := (link9R (link9R u66_24_0 u66_24_1) (link9R u66_24_2 u66_24_3))
private theorem u66_25_0 : Slice9R s66 66 66 25 0 7 := certify9R (by decide +kernel)
private theorem u66_25_1 : Slice9R s66 66 66 25 7 41 := certify9R (by decide +kernel)
private theorem u66_25_2 : Slice9R s66 66 66 25 41 252 := certify9R (by decide +kernel)
private theorem u66_25_3 : Slice9R s66 66 66 25 252 1296 := certify9R (by decide +kernel)
private theorem run66_25 : Slice9R s66 66 66 25 0 1296 := (link9R (link9R u66_25_0 u66_25_1) (link9R u66_25_2 u66_25_3))
private theorem u66_26_0 : Slice9R s66 66 66 26 0 37 := certify9R (by decide +kernel)
private theorem u66_26_1 : Slice9R s66 66 66 26 37 1296 := certify9R (by decide +kernel)
private theorem run66_26 : Slice9R s66 66 66 26 0 1296 := (link9R u66_26_0 u66_26_1)
private theorem u66_27_0 : Slice9R s66 66 66 27 0 39 := certify9R (by decide +kernel)
private theorem u66_27_1 : Slice9R s66 66 66 27 39 1296 := certify9R (by decide +kernel)
private theorem run66_27 : Slice9R s66 66 66 27 0 1296 := (link9R u66_27_0 u66_27_1)
private theorem u66_28_0 : Slice9R s66 66 66 28 0 1296 := certify9R (by decide +kernel)
private theorem run66_28 : Slice9R s66 66 66 28 0 1296 := u66_28_0
private theorem u66_29_0 : Slice9R s66 66 66 29 0 1296 := certify9R (by decide +kernel)
private theorem run66_29 : Slice9R s66 66 66 29 0 1296 := u66_29_0
private theorem u66_30_0 : Slice9R s66 66 66 30 0 1296 := certify9R (by decide +kernel)
private theorem run66_30 : Slice9R s66 66 66 30 0 1296 := u66_30_0
private theorem u66_31_0 : Slice9R s66 66 66 31 0 1296 := certify9R (by decide +kernel)
private theorem run66_31 : Slice9R s66 66 66 31 0 1296 := u66_31_0
private theorem u66_32_0 : Slice9R s66 66 66 32 0 1296 := certify9R (by decide +kernel)
private theorem run66_32 : Slice9R s66 66 66 32 0 1296 := u66_32_0
theorem full66 : Full9R s66 66 66 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run66_7
  by_cases e8 : q = 8
  · subst q; exact run66_8
  by_cases e9 : q = 9
  · subst q; exact run66_9
  by_cases e10 : q = 10
  · subst q; exact run66_10
  by_cases e11 : q = 11
  · subst q; exact run66_11
  by_cases e12 : q = 12
  · subst q; exact run66_12
  by_cases e13 : q = 13
  · subst q; exact run66_13
  by_cases e14 : q = 14
  · subst q; exact run66_14
  by_cases e15 : q = 15
  · subst q; exact run66_15
  by_cases e16 : q = 16
  · subst q; exact run66_16
  by_cases e17 : q = 17
  · subst q; exact run66_17
  by_cases e18 : q = 18
  · subst q; exact run66_18
  by_cases e19 : q = 19
  · subst q; exact run66_19
  by_cases e20 : q = 20
  · subst q; exact run66_20
  by_cases e21 : q = 21
  · subst q; exact run66_21
  by_cases e22 : q = 22
  · subst q; exact run66_22
  by_cases e23 : q = 23
  · subst q; exact run66_23
  by_cases e24 : q = 24
  · subst q; exact run66_24
  by_cases e25 : q = 25
  · subst q; exact run66_25
  by_cases e26 : q = 26
  · subst q; exact run66_26
  by_cases e27 : q = 27
  · subst q; exact run66_27
  by_cases e28 : q = 28
  · subst q; exact run66_28
  by_cases e29 : q = 29
  · subst q; exact run66_29
  by_cases e30 : q = 30
  · subst q; exact run66_30
  by_cases e31 : q = 31
  · subst q; exact run66_31
  by_cases e32 : q = 32
  · subst q; exact run66_32
  omega
end E612.Odd.Keel.Low
