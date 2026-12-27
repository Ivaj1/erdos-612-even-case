import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s65 : Stream := keelInput% 65 65 ".lake/keel/65-65.bin"
theorem grid65 : grid 65 = true := by decide +kernel
theorem page65 : pages s65 65 65 = true := by decide +kernel
theorem cap65 : SharpR s65 65 65 := by unfold SharpR; decide +kernel
private theorem u65_7_0 : Slice9R s65 65 65 7 0 1296 := certify9R (by decide +kernel)
private theorem run65_7 : Slice9R s65 65 65 7 0 1296 := u65_7_0
private theorem u65_8_0 : Slice9R s65 65 65 8 0 1296 := certify9R (by decide +kernel)
private theorem run65_8 : Slice9R s65 65 65 8 0 1296 := u65_8_0
private theorem u65_9_0 : Slice9R s65 65 65 9 0 31 := certify9R (by decide +kernel)
private theorem u65_9_1 : Slice9R s65 65 65 9 31 96 := certify9R (by decide +kernel)
private theorem u65_9_2 : Slice9R s65 65 65 9 96 1296 := certify9R (by decide +kernel)
private theorem run65_9 : Slice9R s65 65 65 9 0 1296 := (link9R u65_9_0 (link9R u65_9_1 u65_9_2))
private theorem u65_10_0 : Slice9R s65 65 65 10 0 23 := certify9R (by decide +kernel)
private theorem u65_10_1 : Slice9R s65 65 65 10 23 27 := certify9R (by decide +kernel)
private theorem u65_10_2 : Slice9R s65 65 65 10 27 56 := certify9R (by decide +kernel)
private theorem u65_10_3 : Slice9R s65 65 65 10 56 60 := certify9R (by decide +kernel)
private theorem u65_10_4 : Slice9R s65 65 65 10 60 91 := certify9R (by decide +kernel)
private theorem u65_10_5 : Slice9R s65 65 65 10 91 95 := certify9R (by decide +kernel)
private theorem u65_10_6 : Slice9R s65 65 65 10 95 128 := certify9R (by decide +kernel)
private theorem u65_10_7 : Slice9R s65 65 65 10 128 684 := certify9R (by decide +kernel)
private theorem u65_10_8 : Slice9R s65 65 65 10 684 900 := certify9R (by decide +kernel)
private theorem u65_10_9 : Slice9R s65 65 65 10 900 1296 := certify9R (by decide +kernel)
private theorem run65_10 : Slice9R s65 65 65 10 0 1296 := (link9R (link9R (link9R u65_10_0 u65_10_1) (link9R u65_10_2 (link9R u65_10_3 u65_10_4))) (link9R (link9R u65_10_5 u65_10_6) (link9R u65_10_7 (link9R u65_10_8 u65_10_9))))
private theorem u65_11_0 : Slice9R s65 65 65 11 0 19 := certify9R (by decide +kernel)
private theorem u65_11_1 : Slice9R s65 65 65 11 19 22 := certify9R (by decide +kernel)
private theorem u65_11_2 : Slice9R s65 65 65 11 22 25 := certify9R (by decide +kernel)
private theorem u65_11_3 : Slice9R s65 65 65 11 25 51 := certify9R (by decide +kernel)
private theorem u65_11_4 : Slice9R s65 65 65 11 51 54 := certify9R (by decide +kernel)
private theorem u65_11_5 : Slice9R s65 65 65 11 54 57 := certify9R (by decide +kernel)
private theorem u65_11_6 : Slice9R s65 65 65 11 57 60 := certify9R (by decide +kernel)
private theorem u65_11_7 : Slice9R s65 65 65 11 60 89 := certify9R (by decide +kernel)
private theorem u65_11_8 : Slice9R s65 65 65 11 89 92 := certify9R (by decide +kernel)
private theorem u65_11_9 : Slice9R s65 65 65 11 92 123 := certify9R (by decide +kernel)
private theorem u65_11_10 : Slice9R s65 65 65 11 123 126 := certify9R (by decide +kernel)
private theorem u65_11_11 : Slice9R s65 65 65 11 126 159 := certify9R (by decide +kernel)
private theorem u65_11_12 : Slice9R s65 65 65 11 159 544 := certify9R (by decide +kernel)
private theorem u65_11_13 : Slice9R s65 65 65 11 544 721 := certify9R (by decide +kernel)
private theorem u65_11_14 : Slice9R s65 65 65 11 721 1296 := certify9R (by decide +kernel)
private theorem run65_11 : Slice9R s65 65 65 11 0 1296 := (link9R (link9R (link9R u65_11_0 (link9R u65_11_1 u65_11_2)) (link9R (link9R u65_11_3 u65_11_4) (link9R u65_11_5 u65_11_6))) (link9R (link9R (link9R u65_11_7 u65_11_8) (link9R u65_11_9 u65_11_10)) (link9R (link9R u65_11_11 u65_11_12) (link9R u65_11_13 u65_11_14))))
private theorem u65_12_0 : Slice9R s65 65 65 12 0 17 := certify9R (by decide +kernel)
private theorem u65_12_1 : Slice9R s65 65 65 12 17 20 := certify9R (by decide +kernel)
private theorem u65_12_2 : Slice9R s65 65 65 12 20 23 := certify9R (by decide +kernel)
private theorem u65_12_3 : Slice9R s65 65 65 12 23 50 := certify9R (by decide +kernel)
private theorem u65_12_4 : Slice9R s65 65 65 12 50 53 := certify9R (by decide +kernel)
private theorem u65_12_5 : Slice9R s65 65 65 12 53 56 := certify9R (by decide +kernel)
private theorem u65_12_6 : Slice9R s65 65 65 12 56 85 := certify9R (by decide +kernel)
private theorem u65_12_7 : Slice9R s65 65 65 12 85 88 := certify9R (by decide +kernel)
private theorem u65_12_8 : Slice9R s65 65 65 12 88 119 := certify9R (by decide +kernel)
private theorem u65_12_9 : Slice9R s65 65 65 12 119 122 := certify9R (by decide +kernel)
private theorem u65_12_10 : Slice9R s65 65 65 12 122 154 := certify9R (by decide +kernel)
private theorem u65_12_11 : Slice9R s65 65 65 12 154 189 := certify9R (by decide +kernel)
private theorem u65_12_12 : Slice9R s65 65 65 12 189 469 := certify9R (by decide +kernel)
private theorem u65_12_13 : Slice9R s65 65 65 12 469 613 := certify9R (by decide +kernel)
private theorem u65_12_14 : Slice9R s65 65 65 12 613 1296 := certify9R (by decide +kernel)
private theorem run65_12 : Slice9R s65 65 65 12 0 1296 := (link9R (link9R (link9R u65_12_0 (link9R u65_12_1 u65_12_2)) (link9R (link9R u65_12_3 u65_12_4) (link9R u65_12_5 u65_12_6))) (link9R (link9R (link9R u65_12_7 u65_12_8) (link9R u65_12_9 u65_12_10)) (link9R (link9R u65_12_11 u65_12_12) (link9R u65_12_13 u65_12_14))))
private theorem u65_13_0 : Slice9R s65 65 65 13 0 15 := certify9R (by decide +kernel)
private theorem u65_13_1 : Slice9R s65 65 65 13 15 17 := certify9R (by decide +kernel)
private theorem u65_13_2 : Slice9R s65 65 65 13 17 19 := certify9R (by decide +kernel)
private theorem u65_13_3 : Slice9R s65 65 65 13 19 21 := certify9R (by decide +kernel)
private theorem u65_13_4 : Slice9R s65 65 65 13 21 48 := certify9R (by decide +kernel)
private theorem u65_13_5 : Slice9R s65 65 65 13 48 50 := certify9R (by decide +kernel)
private theorem u65_13_6 : Slice9R s65 65 65 13 50 52 := certify9R (by decide +kernel)
private theorem u65_13_7 : Slice9R s65 65 65 13 52 54 := certify9R (by decide +kernel)
private theorem u65_13_8 : Slice9R s65 65 65 13 54 83 := certify9R (by decide +kernel)
private theorem u65_13_9 : Slice9R s65 65 65 13 83 85 := certify9R (by decide +kernel)
private theorem u65_13_10 : Slice9R s65 65 65 13 85 87 := certify9R (by decide +kernel)
private theorem u65_13_11 : Slice9R s65 65 65 13 87 118 := certify9R (by decide +kernel)
private theorem u65_13_12 : Slice9R s65 65 65 13 118 121 := certify9R (by decide +kernel)
private theorem u65_13_13 : Slice9R s65 65 65 13 121 155 := certify9R (by decide +kernel)
private theorem u65_13_14 : Slice9R s65 65 65 13 155 223 := certify9R (by decide +kernel)
private theorem u65_13_15 : Slice9R s65 65 65 13 223 398 := certify9R (by decide +kernel)
private theorem u65_13_16 : Slice9R s65 65 65 13 398 540 := certify9R (by decide +kernel)
private theorem u65_13_17 : Slice9R s65 65 65 13 540 1296 := certify9R (by decide +kernel)
private theorem run65_13 : Slice9R s65 65 65 13 0 1296 := (link9R (link9R (link9R (link9R u65_13_0 u65_13_1) (link9R u65_13_2 u65_13_3)) (link9R (link9R u65_13_4 u65_13_5) (link9R u65_13_6 (link9R u65_13_7 u65_13_8)))) (link9R (link9R (link9R u65_13_9 u65_13_10) (link9R u65_13_11 u65_13_12)) (link9R (link9R u65_13_13 u65_13_14) (link9R u65_13_15 (link9R u65_13_16 u65_13_17)))))
private theorem u65_14_0 : Slice9R s65 65 65 14 0 12 := certify9R (by decide +kernel)
private theorem u65_14_1 : Slice9R s65 65 65 14 12 14 := certify9R (by decide +kernel)
private theorem u65_14_2 : Slice9R s65 65 65 14 14 16 := certify9R (by decide +kernel)
private theorem u65_14_3 : Slice9R s65 65 65 14 16 18 := certify9R (by decide +kernel)
private theorem u65_14_4 : Slice9R s65 65 65 14 18 20 := certify9R (by decide +kernel)
private theorem u65_14_5 : Slice9R s65 65 65 14 20 46 := certify9R (by decide +kernel)
private theorem u65_14_6 : Slice9R s65 65 65 14 46 48 := certify9R (by decide +kernel)
private theorem u65_14_7 : Slice9R s65 65 65 14 48 50 := certify9R (by decide +kernel)
private theorem u65_14_8 : Slice9R s65 65 65 14 50 52 := certify9R (by decide +kernel)
private theorem u65_14_9 : Slice9R s65 65 65 14 52 80 := certify9R (by decide +kernel)
private theorem u65_14_10 : Slice9R s65 65 65 14 80 83 := certify9R (by decide +kernel)
private theorem u65_14_11 : Slice9R s65 65 65 14 83 85 := certify9R (by decide +kernel)
private theorem u65_14_12 : Slice9R s65 65 65 14 85 115 := certify9R (by decide +kernel)
private theorem u65_14_13 : Slice9R s65 65 65 14 115 119 := certify9R (by decide +kernel)
private theorem u65_14_14 : Slice9R s65 65 65 14 119 151 := certify9R (by decide +kernel)
private theorem u65_14_15 : Slice9R s65 65 65 14 151 154 := certify9R (by decide +kernel)
private theorem u65_14_16 : Slice9R s65 65 65 14 154 188 := certify9R (by decide +kernel)
private theorem u65_14_17 : Slice9R s65 65 65 14 188 256 := certify9R (by decide +kernel)
private theorem u65_14_18 : Slice9R s65 65 65 14 256 327 := certify9R (by decide +kernel)
private theorem u65_14_19 : Slice9R s65 65 65 14 327 399 := certify9R (by decide +kernel)
private theorem u65_14_20 : Slice9R s65 65 65 14 399 577 := certify9R (by decide +kernel)
private theorem u65_14_21 : Slice9R s65 65 65 14 577 1296 := certify9R (by decide +kernel)
private theorem run65_14 : Slice9R s65 65 65 14 0 1296 := (link9R (link9R (link9R (link9R u65_14_0 u65_14_1) (link9R u65_14_2 (link9R u65_14_3 u65_14_4))) (link9R (link9R u65_14_5 (link9R u65_14_6 u65_14_7)) (link9R u65_14_8 (link9R u65_14_9 u65_14_10)))) (link9R (link9R (link9R u65_14_11 u65_14_12) (link9R u65_14_13 (link9R u65_14_14 u65_14_15))) (link9R (link9R u65_14_16 (link9R u65_14_17 u65_14_18)) (link9R u65_14_19 (link9R u65_14_20 u65_14_21)))))
private theorem u65_15_0 : Slice9R s65 65 65 15 0 10 := certify9R (by decide +kernel)
private theorem u65_15_1 : Slice9R s65 65 65 15 10 12 := certify9R (by decide +kernel)
private theorem u65_15_2 : Slice9R s65 65 65 15 12 14 := certify9R (by decide +kernel)
private theorem u65_15_3 : Slice9R s65 65 65 15 14 16 := certify9R (by decide +kernel)
private theorem u65_15_4 : Slice9R s65 65 65 15 16 18 := certify9R (by decide +kernel)
private theorem u65_15_5 : Slice9R s65 65 65 15 18 45 := certify9R (by decide +kernel)
private theorem u65_15_6 : Slice9R s65 65 65 15 45 47 := certify9R (by decide +kernel)
private theorem u65_15_7 : Slice9R s65 65 65 15 47 49 := certify9R (by decide +kernel)
private theorem u65_15_8 : Slice9R s65 65 65 15 49 51 := certify9R (by decide +kernel)
private theorem u65_15_9 : Slice9R s65 65 65 15 51 80 := certify9R (by decide +kernel)
private theorem u65_15_10 : Slice9R s65 65 65 15 80 83 := certify9R (by decide +kernel)
private theorem u65_15_11 : Slice9R s65 65 65 15 83 85 := certify9R (by decide +kernel)
private theorem u65_15_12 : Slice9R s65 65 65 15 85 115 := certify9R (by decide +kernel)
private theorem u65_15_13 : Slice9R s65 65 65 15 115 118 := certify9R (by decide +kernel)
private theorem u65_15_14 : Slice9R s65 65 65 15 118 149 := certify9R (by decide +kernel)
private theorem u65_15_15 : Slice9R s65 65 65 15 149 153 := certify9R (by decide +kernel)
private theorem u65_15_16 : Slice9R s65 65 65 15 153 187 := certify9R (by decide +kernel)
private theorem u65_15_17 : Slice9R s65 65 65 15 187 256 := certify9R (by decide +kernel)
private theorem u65_15_18 : Slice9R s65 65 65 15 256 327 := certify9R (by decide +kernel)
private theorem u65_15_19 : Slice9R s65 65 65 15 327 433 := certify9R (by decide +kernel)
private theorem u65_15_20 : Slice9R s65 65 65 15 433 1296 := certify9R (by decide +kernel)
private theorem run65_15 : Slice9R s65 65 65 15 0 1296 := (link9R (link9R (link9R (link9R u65_15_0 u65_15_1) (link9R u65_15_2 (link9R u65_15_3 u65_15_4))) (link9R (link9R u65_15_5 u65_15_6) (link9R u65_15_7 (link9R u65_15_8 u65_15_9)))) (link9R (link9R (link9R u65_15_10 u65_15_11) (link9R u65_15_12 (link9R u65_15_13 u65_15_14))) (link9R (link9R u65_15_15 (link9R u65_15_16 u65_15_17)) (link9R u65_15_18 (link9R u65_15_19 u65_15_20)))))
private theorem u65_16_0 : Slice9R s65 65 65 16 0 9 := certify9R (by decide +kernel)
private theorem u65_16_1 : Slice9R s65 65 65 16 9 11 := certify9R (by decide +kernel)
private theorem u65_16_2 : Slice9R s65 65 65 16 11 13 := certify9R (by decide +kernel)
private theorem u65_16_3 : Slice9R s65 65 65 16 13 15 := certify9R (by decide +kernel)
private theorem u65_16_4 : Slice9R s65 65 65 16 15 41 := certify9R (by decide +kernel)
private theorem u65_16_5 : Slice9R s65 65 65 16 41 45 := certify9R (by decide +kernel)
private theorem u65_16_6 : Slice9R s65 65 65 16 45 47 := certify9R (by decide +kernel)
private theorem u65_16_7 : Slice9R s65 65 65 16 47 49 := certify9R (by decide +kernel)
private theorem u65_16_8 : Slice9R s65 65 65 16 49 79 := certify9R (by decide +kernel)
private theorem u65_16_9 : Slice9R s65 65 65 16 79 82 := certify9R (by decide +kernel)
private theorem u65_16_10 : Slice9R s65 65 65 16 82 84 := certify9R (by decide +kernel)
private theorem u65_16_11 : Slice9R s65 65 65 16 84 115 := certify9R (by decide +kernel)
private theorem u65_16_12 : Slice9R s65 65 65 16 115 118 := certify9R (by decide +kernel)
private theorem u65_16_13 : Slice9R s65 65 65 16 118 150 := certify9R (by decide +kernel)
private theorem u65_16_14 : Slice9R s65 65 65 16 150 183 := certify9R (by decide +kernel)
private theorem u65_16_15 : Slice9R s65 65 65 16 183 220 := certify9R (by decide +kernel)
private theorem u65_16_16 : Slice9R s65 65 65 16 220 290 := certify9R (by decide +kernel)
private theorem u65_16_17 : Slice9R s65 65 65 16 290 363 := certify9R (by decide +kernel)
private theorem u65_16_18 : Slice9R s65 65 65 16 363 1296 := certify9R (by decide +kernel)
private theorem run65_16 : Slice9R s65 65 65 16 0 1296 := (link9R (link9R (link9R (link9R u65_16_0 u65_16_1) (link9R u65_16_2 u65_16_3)) (link9R (link9R u65_16_4 u65_16_5) (link9R u65_16_6 (link9R u65_16_7 u65_16_8)))) (link9R (link9R (link9R u65_16_9 u65_16_10) (link9R u65_16_11 (link9R u65_16_12 u65_16_13))) (link9R (link9R u65_16_14 u65_16_15) (link9R u65_16_16 (link9R u65_16_17 u65_16_18)))))
private theorem u65_17_0 : Slice9R s65 65 65 17 0 9 := certify9R (by decide +kernel)
private theorem u65_17_1 : Slice9R s65 65 65 17 9 11 := certify9R (by decide +kernel)
private theorem u65_17_2 : Slice9R s65 65 65 17 11 13 := certify9R (by decide +kernel)
private theorem u65_17_3 : Slice9R s65 65 65 17 13 40 := certify9R (by decide +kernel)
private theorem u65_17_4 : Slice9R s65 65 65 17 40 45 := certify9R (by decide +kernel)
private theorem u65_17_5 : Slice9R s65 65 65 17 45 47 := certify9R (by decide +kernel)
private theorem u65_17_6 : Slice9R s65 65 65 17 47 76 := certify9R (by decide +kernel)
private theorem u65_17_7 : Slice9R s65 65 65 17 76 80 := certify9R (by decide +kernel)
private theorem u65_17_8 : Slice9R s65 65 65 17 80 82 := certify9R (by decide +kernel)
private theorem u65_17_9 : Slice9R s65 65 65 17 82 112 := certify9R (by decide +kernel)
private theorem u65_17_10 : Slice9R s65 65 65 17 112 116 := certify9R (by decide +kernel)
private theorem u65_17_11 : Slice9R s65 65 65 17 116 148 := certify9R (by decide +kernel)
private theorem u65_17_12 : Slice9R s65 65 65 17 148 183 := certify9R (by decide +kernel)
private theorem u65_17_13 : Slice9R s65 65 65 17 183 253 := certify9R (by decide +kernel)
private theorem u65_17_14 : Slice9R s65 65 65 17 253 326 := certify9R (by decide +kernel)
private theorem u65_17_15 : Slice9R s65 65 65 17 326 1296 := certify9R (by decide +kernel)
private theorem run65_17 : Slice9R s65 65 65 17 0 1296 := (link9R (link9R (link9R (link9R u65_17_0 u65_17_1) (link9R u65_17_2 u65_17_3)) (link9R (link9R u65_17_4 u65_17_5) (link9R u65_17_6 u65_17_7))) (link9R (link9R (link9R u65_17_8 u65_17_9) (link9R u65_17_10 u65_17_11)) (link9R (link9R u65_17_12 u65_17_13) (link9R u65_17_14 u65_17_15))))
private theorem u65_18_0 : Slice9R s65 65 65 18 0 8 := certify9R (by decide +kernel)
private theorem u65_18_1 : Slice9R s65 65 65 18 8 10 := certify9R (by decide +kernel)
private theorem u65_18_2 : Slice9R s65 65 65 18 10 12 := certify9R (by decide +kernel)
private theorem u65_18_3 : Slice9R s65 65 65 18 12 40 := certify9R (by decide +kernel)
private theorem u65_18_4 : Slice9R s65 65 65 18 40 44 := certify9R (by decide +kernel)
private theorem u65_18_5 : Slice9R s65 65 65 18 44 46 := certify9R (by decide +kernel)
private theorem u65_18_6 : Slice9R s65 65 65 18 46 48 := certify9R (by decide +kernel)
private theorem u65_18_7 : Slice9R s65 65 65 18 48 78 := certify9R (by decide +kernel)
private theorem u65_18_8 : Slice9R s65 65 65 18 78 81 := certify9R (by decide +kernel)
private theorem u65_18_9 : Slice9R s65 65 65 18 81 112 := certify9R (by decide +kernel)
private theorem u65_18_10 : Slice9R s65 65 65 18 112 116 := certify9R (by decide +kernel)
private theorem u65_18_11 : Slice9R s65 65 65 18 116 150 := certify9R (by decide +kernel)
private theorem u65_18_12 : Slice9R s65 65 65 18 150 219 := certify9R (by decide +kernel)
private theorem u65_18_13 : Slice9R s65 65 65 18 219 291 := certify9R (by decide +kernel)
private theorem u65_18_14 : Slice9R s65 65 65 18 291 1296 := certify9R (by decide +kernel)
private theorem run65_18 : Slice9R s65 65 65 18 0 1296 := (link9R (link9R (link9R u65_18_0 (link9R u65_18_1 u65_18_2)) (link9R (link9R u65_18_3 u65_18_4) (link9R u65_18_5 u65_18_6))) (link9R (link9R (link9R u65_18_7 u65_18_8) (link9R u65_18_9 u65_18_10)) (link9R (link9R u65_18_11 u65_18_12) (link9R u65_18_13 u65_18_14))))
private theorem u65_19_0 : Slice9R s65 65 65 19 0 8 := certify9R (by decide +kernel)
private theorem u65_19_1 : Slice9R s65 65 65 19 8 10 := certify9R (by decide +kernel)
private theorem u65_19_2 : Slice9R s65 65 65 19 10 12 := certify9R (by decide +kernel)
private theorem u65_19_3 : Slice9R s65 65 65 19 12 42 := certify9R (by decide +kernel)
private theorem u65_19_4 : Slice9R s65 65 65 19 42 45 := certify9R (by decide +kernel)
private theorem u65_19_5 : Slice9R s65 65 65 19 45 47 := certify9R (by decide +kernel)
private theorem u65_19_6 : Slice9R s65 65 65 19 47 78 := certify9R (by decide +kernel)
private theorem u65_19_7 : Slice9R s65 65 65 19 78 81 := certify9R (by decide +kernel)
private theorem u65_19_8 : Slice9R s65 65 65 19 81 114 := certify9R (by decide +kernel)
private theorem u65_19_9 : Slice9R s65 65 65 19 114 148 := certify9R (by decide +kernel)
private theorem u65_19_10 : Slice9R s65 65 65 19 148 218 := certify9R (by decide +kernel)
private theorem u65_19_11 : Slice9R s65 65 65 19 218 326 := certify9R (by decide +kernel)
private theorem u65_19_12 : Slice9R s65 65 65 19 326 1296 := certify9R (by decide +kernel)
private theorem run65_19 : Slice9R s65 65 65 19 0 1296 := (link9R (link9R (link9R u65_19_0 (link9R u65_19_1 u65_19_2)) (link9R u65_19_3 (link9R u65_19_4 u65_19_5))) (link9R (link9R u65_19_6 (link9R u65_19_7 u65_19_8)) (link9R (link9R u65_19_9 u65_19_10) (link9R u65_19_11 u65_19_12))))
private theorem u65_20_0 : Slice9R s65 65 65 20 0 8 := certify9R (by decide +kernel)
private theorem u65_20_1 : Slice9R s65 65 65 20 8 10 := certify9R (by decide +kernel)
private theorem u65_20_2 : Slice9R s65 65 65 20 10 39 := certify9R (by decide +kernel)
private theorem u65_20_3 : Slice9R s65 65 65 20 39 44 := certify9R (by decide +kernel)
private theorem u65_20_4 : Slice9R s65 65 65 20 44 46 := certify9R (by decide +kernel)
private theorem u65_20_5 : Slice9R s65 65 65 20 46 78 := certify9R (by decide +kernel)
private theorem u65_20_6 : Slice9R s65 65 65 20 78 110 := certify9R (by decide +kernel)
private theorem u65_20_7 : Slice9R s65 65 65 20 110 146 := certify9R (by decide +kernel)
private theorem u65_20_8 : Slice9R s65 65 65 20 146 219 := certify9R (by decide +kernel)
private theorem u65_20_9 : Slice9R s65 65 65 20 219 1296 := certify9R (by decide +kernel)
private theorem run65_20 : Slice9R s65 65 65 20 0 1296 := (link9R (link9R (link9R u65_20_0 u65_20_1) (link9R u65_20_2 (link9R u65_20_3 u65_20_4))) (link9R (link9R u65_20_5 u65_20_6) (link9R u65_20_7 (link9R u65_20_8 u65_20_9))))
private theorem u65_21_0 : Slice9R s65 65 65 21 0 7 := certify9R (by decide +kernel)
private theorem u65_21_1 : Slice9R s65 65 65 21 7 9 := certify9R (by decide +kernel)
private theorem u65_21_2 : Slice9R s65 65 65 21 9 39 := certify9R (by decide +kernel)
private theorem u65_21_3 : Slice9R s65 65 65 21 39 43 := certify9R (by decide +kernel)
private theorem u65_21_4 : Slice9R s65 65 65 21 43 45 := certify9R (by decide +kernel)
private theorem u65_21_5 : Slice9R s65 65 65 21 45 77 := certify9R (by decide +kernel)
private theorem u65_21_6 : Slice9R s65 65 65 21 77 111 := certify9R (by decide +kernel)
private theorem u65_21_7 : Slice9R s65 65 65 21 111 182 := certify9R (by decide +kernel)
private theorem u65_21_8 : Slice9R s65 65 65 21 182 1296 := certify9R (by decide +kernel)
private theorem run65_21 : Slice9R s65 65 65 21 0 1296 := (link9R (link9R (link9R u65_21_0 u65_21_1) (link9R u65_21_2 u65_21_3)) (link9R (link9R u65_21_4 u65_21_5) (link9R u65_21_6 (link9R u65_21_7 u65_21_8))))
private theorem u65_22_0 : Slice9R s65 65 65 22 0 7 := certify9R (by decide +kernel)
private theorem u65_22_1 : Slice9R s65 65 65 22 7 9 := certify9R (by decide +kernel)
private theorem u65_22_2 : Slice9R s65 65 65 22 9 39 := certify9R (by decide +kernel)
private theorem u65_22_3 : Slice9R s65 65 65 22 39 43 := certify9R (by decide +kernel)
private theorem u65_22_4 : Slice9R s65 65 65 22 43 76 := certify9R (by decide +kernel)
private theorem u65_22_5 : Slice9R s65 65 65 22 76 112 := certify9R (by decide +kernel)
private theorem u65_22_6 : Slice9R s65 65 65 22 112 253 := certify9R (by decide +kernel)
private theorem u65_22_7 : Slice9R s65 65 65 22 253 1296 := certify9R (by decide +kernel)
private theorem run65_22 : Slice9R s65 65 65 22 0 1296 := (link9R (link9R (link9R u65_22_0 u65_22_1) (link9R u65_22_2 u65_22_3)) (link9R (link9R u65_22_4 u65_22_5) (link9R u65_22_6 u65_22_7)))
private theorem u65_23_0 : Slice9R s65 65 65 23 0 7 := certify9R (by decide +kernel)
private theorem u65_23_1 : Slice9R s65 65 65 23 7 9 := certify9R (by decide +kernel)
private theorem u65_23_2 : Slice9R s65 65 65 23 9 41 := certify9R (by decide +kernel)
private theorem u65_23_3 : Slice9R s65 65 65 23 41 75 := certify9R (by decide +kernel)
private theorem u65_23_4 : Slice9R s65 65 65 23 75 146 := certify9R (by decide +kernel)
private theorem u65_23_5 : Slice9R s65 65 65 23 146 1296 := certify9R (by decide +kernel)
private theorem run65_23 : Slice9R s65 65 65 23 0 1296 := (link9R (link9R u65_23_0 (link9R u65_23_1 u65_23_2)) (link9R u65_23_3 (link9R u65_23_4 u65_23_5)))
private theorem u65_24_0 : Slice9R s65 65 65 24 0 7 := certify9R (by decide +kernel)
private theorem u65_24_1 : Slice9R s65 65 65 24 7 40 := certify9R (by decide +kernel)
private theorem u65_24_2 : Slice9R s65 65 65 24 40 76 := certify9R (by decide +kernel)
private theorem u65_24_3 : Slice9R s65 65 65 24 76 1296 := certify9R (by decide +kernel)
private theorem run65_24 : Slice9R s65 65 65 24 0 1296 := (link9R (link9R u65_24_0 u65_24_1) (link9R u65_24_2 u65_24_3))
private theorem u65_25_0 : Slice9R s65 65 65 25 0 7 := certify9R (by decide +kernel)
private theorem u65_25_1 : Slice9R s65 65 65 25 7 41 := certify9R (by decide +kernel)
private theorem u65_25_2 : Slice9R s65 65 65 25 41 252 := certify9R (by decide +kernel)
private theorem u65_25_3 : Slice9R s65 65 65 25 252 1296 := certify9R (by decide +kernel)
private theorem run65_25 : Slice9R s65 65 65 25 0 1296 := (link9R (link9R u65_25_0 u65_25_1) (link9R u65_25_2 u65_25_3))
private theorem u65_26_0 : Slice9R s65 65 65 26 0 37 := certify9R (by decide +kernel)
private theorem u65_26_1 : Slice9R s65 65 65 26 37 1296 := certify9R (by decide +kernel)
private theorem run65_26 : Slice9R s65 65 65 26 0 1296 := (link9R u65_26_0 u65_26_1)
private theorem u65_27_0 : Slice9R s65 65 65 27 0 39 := certify9R (by decide +kernel)
private theorem u65_27_1 : Slice9R s65 65 65 27 39 1296 := certify9R (by decide +kernel)
private theorem run65_27 : Slice9R s65 65 65 27 0 1296 := (link9R u65_27_0 u65_27_1)
private theorem u65_28_0 : Slice9R s65 65 65 28 0 1296 := certify9R (by decide +kernel)
private theorem run65_28 : Slice9R s65 65 65 28 0 1296 := u65_28_0
private theorem u65_29_0 : Slice9R s65 65 65 29 0 1296 := certify9R (by decide +kernel)
private theorem run65_29 : Slice9R s65 65 65 29 0 1296 := u65_29_0
private theorem u65_30_0 : Slice9R s65 65 65 30 0 1296 := certify9R (by decide +kernel)
private theorem run65_30 : Slice9R s65 65 65 30 0 1296 := u65_30_0
private theorem u65_31_0 : Slice9R s65 65 65 31 0 1296 := certify9R (by decide +kernel)
private theorem run65_31 : Slice9R s65 65 65 31 0 1296 := u65_31_0
private theorem u65_32_0 : Slice9R s65 65 65 32 0 1296 := certify9R (by decide +kernel)
private theorem run65_32 : Slice9R s65 65 65 32 0 1296 := u65_32_0
theorem full65 : Full9R s65 65 65 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run65_7
  by_cases e8 : q = 8
  · subst q; exact run65_8
  by_cases e9 : q = 9
  · subst q; exact run65_9
  by_cases e10 : q = 10
  · subst q; exact run65_10
  by_cases e11 : q = 11
  · subst q; exact run65_11
  by_cases e12 : q = 12
  · subst q; exact run65_12
  by_cases e13 : q = 13
  · subst q; exact run65_13
  by_cases e14 : q = 14
  · subst q; exact run65_14
  by_cases e15 : q = 15
  · subst q; exact run65_15
  by_cases e16 : q = 16
  · subst q; exact run65_16
  by_cases e17 : q = 17
  · subst q; exact run65_17
  by_cases e18 : q = 18
  · subst q; exact run65_18
  by_cases e19 : q = 19
  · subst q; exact run65_19
  by_cases e20 : q = 20
  · subst q; exact run65_20
  by_cases e21 : q = 21
  · subst q; exact run65_21
  by_cases e22 : q = 22
  · subst q; exact run65_22
  by_cases e23 : q = 23
  · subst q; exact run65_23
  by_cases e24 : q = 24
  · subst q; exact run65_24
  by_cases e25 : q = 25
  · subst q; exact run65_25
  by_cases e26 : q = 26
  · subst q; exact run65_26
  by_cases e27 : q = 27
  · subst q; exact run65_27
  by_cases e28 : q = 28
  · subst q; exact run65_28
  by_cases e29 : q = 29
  · subst q; exact run65_29
  by_cases e30 : q = 30
  · subst q; exact run65_30
  by_cases e31 : q = 31
  · subst q; exact run65_31
  by_cases e32 : q = 32
  · subst q; exact run65_32
  omega
end E612.Odd.Keel.Low
