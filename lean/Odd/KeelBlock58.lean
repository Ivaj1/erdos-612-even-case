import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s58 : Stream := keelInput% 58 58 ".lake/keel/58-58.bin"
theorem grid58 : grid 58 = true := by decide +kernel
theorem page58 : pages s58 58 58 = true := by decide +kernel
theorem cap58 : SharpR s58 58 58 := by unfold SharpR; decide +kernel
private theorem u58_7_0 : Slice9R s58 58 58 7 0 1296 := certify9R (by decide +kernel)
private theorem run58_7 : Slice9R s58 58 58 7 0 1296 := u58_7_0
private theorem u58_8_0 : Slice9R s58 58 58 8 0 1296 := certify9R (by decide +kernel)
private theorem run58_8 : Slice9R s58 58 58 8 0 1296 := u58_8_0
private theorem u58_9_0 : Slice9R s58 58 58 9 0 61 := certify9R (by decide +kernel)
private theorem u58_9_1 : Slice9R s58 58 58 9 61 902 := certify9R (by decide +kernel)
private theorem u58_9_2 : Slice9R s58 58 58 9 902 1296 := certify9R (by decide +kernel)
private theorem run58_9 : Slice9R s58 58 58 9 0 1296 := (link9R u58_9_0 (link9R u58_9_1 u58_9_2))
private theorem u58_10_0 : Slice9R s58 58 58 10 0 24 := certify9R (by decide +kernel)
private theorem u58_10_1 : Slice9R s58 58 58 10 24 29 := certify9R (by decide +kernel)
private theorem u58_10_2 : Slice9R s58 58 58 10 29 58 := certify9R (by decide +kernel)
private theorem u58_10_3 : Slice9R s58 58 58 10 58 89 := certify9R (by decide +kernel)
private theorem u58_10_4 : Slice9R s58 58 58 10 89 95 := certify9R (by decide +kernel)
private theorem u58_10_5 : Slice9R s58 58 58 10 95 159 := certify9R (by decide +kernel)
private theorem u58_10_6 : Slice9R s58 58 58 10 159 720 := certify9R (by decide +kernel)
private theorem u58_10_7 : Slice9R s58 58 58 10 720 1296 := certify9R (by decide +kernel)
private theorem run58_10 : Slice9R s58 58 58 10 0 1296 := (link9R (link9R (link9R u58_10_0 u58_10_1) (link9R u58_10_2 u58_10_3)) (link9R (link9R u58_10_4 u58_10_5) (link9R u58_10_6 u58_10_7)))
private theorem u58_11_0 : Slice9R s58 58 58 11 0 20 := certify9R (by decide +kernel)
private theorem u58_11_1 : Slice9R s58 58 58 11 20 24 := certify9R (by decide +kernel)
private theorem u58_11_2 : Slice9R s58 58 58 11 24 51 := certify9R (by decide +kernel)
private theorem u58_11_3 : Slice9R s58 58 58 11 51 55 := certify9R (by decide +kernel)
private theorem u58_11_4 : Slice9R s58 58 58 11 55 59 := certify9R (by decide +kernel)
private theorem u58_11_5 : Slice9R s58 58 58 11 59 88 := certify9R (by decide +kernel)
private theorem u58_11_6 : Slice9R s58 58 58 11 88 92 := certify9R (by decide +kernel)
private theorem u58_11_7 : Slice9R s58 58 58 11 92 123 := certify9R (by decide +kernel)
private theorem u58_11_8 : Slice9R s58 58 58 11 123 156 := certify9R (by decide +kernel)
private theorem u58_11_9 : Slice9R s58 58 58 11 156 437 := certify9R (by decide +kernel)
private theorem u58_11_10 : Slice9R s58 58 58 11 437 649 := certify9R (by decide +kernel)
private theorem u58_11_11 : Slice9R s58 58 58 11 649 972 := certify9R (by decide +kernel)
private theorem u58_11_12 : Slice9R s58 58 58 11 972 1296 := certify9R (by decide +kernel)
private theorem run58_11 : Slice9R s58 58 58 11 0 1296 := (link9R (link9R (link9R u58_11_0 (link9R u58_11_1 u58_11_2)) (link9R u58_11_3 (link9R u58_11_4 u58_11_5))) (link9R (link9R u58_11_6 (link9R u58_11_7 u58_11_8)) (link9R (link9R u58_11_9 u58_11_10) (link9R u58_11_11 u58_11_12))))
private theorem u58_12_0 : Slice9R s58 58 58 12 0 17 := certify9R (by decide +kernel)
private theorem u58_12_1 : Slice9R s58 58 58 12 17 20 := certify9R (by decide +kernel)
private theorem u58_12_2 : Slice9R s58 58 58 12 20 23 := certify9R (by decide +kernel)
private theorem u58_12_3 : Slice9R s58 58 58 12 23 50 := certify9R (by decide +kernel)
private theorem u58_12_4 : Slice9R s58 58 58 12 50 53 := certify9R (by decide +kernel)
private theorem u58_12_5 : Slice9R s58 58 58 12 53 56 := certify9R (by decide +kernel)
private theorem u58_12_6 : Slice9R s58 58 58 12 56 85 := certify9R (by decide +kernel)
private theorem u58_12_7 : Slice9R s58 58 58 12 85 88 := certify9R (by decide +kernel)
private theorem u58_12_8 : Slice9R s58 58 58 12 88 91 := certify9R (by decide +kernel)
private theorem u58_12_9 : Slice9R s58 58 58 12 91 122 := certify9R (by decide +kernel)
private theorem u58_12_10 : Slice9R s58 58 58 12 122 154 := certify9R (by decide +kernel)
private theorem u58_12_11 : Slice9R s58 58 58 12 154 189 := certify9R (by decide +kernel)
private theorem u58_12_12 : Slice9R s58 58 58 12 189 471 := certify9R (by decide +kernel)
private theorem u58_12_13 : Slice9R s58 58 58 12 471 614 := certify9R (by decide +kernel)
private theorem u58_12_14 : Slice9R s58 58 58 12 614 1296 := certify9R (by decide +kernel)
private theorem run58_12 : Slice9R s58 58 58 12 0 1296 := (link9R (link9R (link9R u58_12_0 (link9R u58_12_1 u58_12_2)) (link9R (link9R u58_12_3 u58_12_4) (link9R u58_12_5 u58_12_6))) (link9R (link9R (link9R u58_12_7 u58_12_8) (link9R u58_12_9 u58_12_10)) (link9R (link9R u58_12_11 u58_12_12) (link9R u58_12_13 u58_12_14))))
private theorem u58_13_0 : Slice9R s58 58 58 13 0 15 := certify9R (by decide +kernel)
private theorem u58_13_1 : Slice9R s58 58 58 13 15 17 := certify9R (by decide +kernel)
private theorem u58_13_2 : Slice9R s58 58 58 13 17 19 := certify9R (by decide +kernel)
private theorem u58_13_3 : Slice9R s58 58 58 13 19 21 := certify9R (by decide +kernel)
private theorem u58_13_4 : Slice9R s58 58 58 13 21 49 := certify9R (by decide +kernel)
private theorem u58_13_5 : Slice9R s58 58 58 13 49 51 := certify9R (by decide +kernel)
private theorem u58_13_6 : Slice9R s58 58 58 13 51 53 := certify9R (by decide +kernel)
private theorem u58_13_7 : Slice9R s58 58 58 13 53 55 := certify9R (by decide +kernel)
private theorem u58_13_8 : Slice9R s58 58 58 13 55 85 := certify9R (by decide +kernel)
private theorem u58_13_9 : Slice9R s58 58 58 13 85 87 := certify9R (by decide +kernel)
private theorem u58_13_10 : Slice9R s58 58 58 13 87 119 := certify9R (by decide +kernel)
private theorem u58_13_11 : Slice9R s58 58 58 13 119 153 := certify9R (by decide +kernel)
private theorem u58_13_12 : Slice9R s58 58 58 13 153 189 := certify9R (by decide +kernel)
private theorem u58_13_13 : Slice9R s58 58 58 13 189 363 := certify9R (by decide +kernel)
private theorem u58_13_14 : Slice9R s58 58 58 13 363 541 := certify9R (by decide +kernel)
private theorem u58_13_15 : Slice9R s58 58 58 13 541 1296 := certify9R (by decide +kernel)
private theorem run58_13 : Slice9R s58 58 58 13 0 1296 := (link9R (link9R (link9R (link9R u58_13_0 u58_13_1) (link9R u58_13_2 u58_13_3)) (link9R (link9R u58_13_4 u58_13_5) (link9R u58_13_6 u58_13_7))) (link9R (link9R (link9R u58_13_8 u58_13_9) (link9R u58_13_10 u58_13_11)) (link9R (link9R u58_13_12 u58_13_13) (link9R u58_13_14 u58_13_15))))
private theorem u58_14_0 : Slice9R s58 58 58 14 0 13 := certify9R (by decide +kernel)
private theorem u58_14_1 : Slice9R s58 58 58 14 13 15 := certify9R (by decide +kernel)
private theorem u58_14_2 : Slice9R s58 58 58 14 15 17 := certify9R (by decide +kernel)
private theorem u58_14_3 : Slice9R s58 58 58 14 17 19 := certify9R (by decide +kernel)
private theorem u58_14_4 : Slice9R s58 58 58 14 19 45 := certify9R (by decide +kernel)
private theorem u58_14_5 : Slice9R s58 58 58 14 45 48 := certify9R (by decide +kernel)
private theorem u58_14_6 : Slice9R s58 58 58 14 48 50 := certify9R (by decide +kernel)
private theorem u58_14_7 : Slice9R s58 58 58 14 50 52 := certify9R (by decide +kernel)
private theorem u58_14_8 : Slice9R s58 58 58 14 52 81 := certify9R (by decide +kernel)
private theorem u58_14_9 : Slice9R s58 58 58 14 81 84 := certify9R (by decide +kernel)
private theorem u58_14_10 : Slice9R s58 58 58 14 84 86 := certify9R (by decide +kernel)
private theorem u58_14_11 : Slice9R s58 58 58 14 86 117 := certify9R (by decide +kernel)
private theorem u58_14_12 : Slice9R s58 58 58 14 117 120 := certify9R (by decide +kernel)
private theorem u58_14_13 : Slice9R s58 58 58 14 120 153 := certify9R (by decide +kernel)
private theorem u58_14_14 : Slice9R s58 58 58 14 153 187 := certify9R (by decide +kernel)
private theorem u58_14_15 : Slice9R s58 58 58 14 187 254 := certify9R (by decide +kernel)
private theorem u58_14_16 : Slice9R s58 58 58 14 254 327 := certify9R (by decide +kernel)
private theorem u58_14_17 : Slice9R s58 58 58 14 327 433 := certify9R (by decide +kernel)
private theorem u58_14_18 : Slice9R s58 58 58 14 433 613 := certify9R (by decide +kernel)
private theorem u58_14_19 : Slice9R s58 58 58 14 613 1296 := certify9R (by decide +kernel)
private theorem run58_14 : Slice9R s58 58 58 14 0 1296 := (link9R (link9R (link9R (link9R u58_14_0 u58_14_1) (link9R u58_14_2 (link9R u58_14_3 u58_14_4))) (link9R (link9R u58_14_5 u58_14_6) (link9R u58_14_7 (link9R u58_14_8 u58_14_9)))) (link9R (link9R (link9R u58_14_10 u58_14_11) (link9R u58_14_12 (link9R u58_14_13 u58_14_14))) (link9R (link9R u58_14_15 u58_14_16) (link9R u58_14_17 (link9R u58_14_18 u58_14_19)))))
private theorem u58_15_0 : Slice9R s58 58 58 15 0 11 := certify9R (by decide +kernel)
private theorem u58_15_1 : Slice9R s58 58 58 15 11 13 := certify9R (by decide +kernel)
private theorem u58_15_2 : Slice9R s58 58 58 15 13 15 := certify9R (by decide +kernel)
private theorem u58_15_3 : Slice9R s58 58 58 15 15 17 := certify9R (by decide +kernel)
private theorem u58_15_4 : Slice9R s58 58 58 15 17 43 := certify9R (by decide +kernel)
private theorem u58_15_5 : Slice9R s58 58 58 15 43 47 := certify9R (by decide +kernel)
private theorem u58_15_6 : Slice9R s58 58 58 15 47 49 := certify9R (by decide +kernel)
private theorem u58_15_7 : Slice9R s58 58 58 15 49 51 := certify9R (by decide +kernel)
private theorem u58_15_8 : Slice9R s58 58 58 15 51 80 := certify9R (by decide +kernel)
private theorem u58_15_9 : Slice9R s58 58 58 15 80 83 := certify9R (by decide +kernel)
private theorem u58_15_10 : Slice9R s58 58 58 15 83 85 := certify9R (by decide +kernel)
private theorem u58_15_11 : Slice9R s58 58 58 15 85 116 := certify9R (by decide +kernel)
private theorem u58_15_12 : Slice9R s58 58 58 15 116 119 := certify9R (by decide +kernel)
private theorem u58_15_13 : Slice9R s58 58 58 15 119 151 := certify9R (by decide +kernel)
private theorem u58_15_14 : Slice9R s58 58 58 15 151 185 := certify9R (by decide +kernel)
private theorem u58_15_15 : Slice9R s58 58 58 15 185 221 := certify9R (by decide +kernel)
private theorem u58_15_16 : Slice9R s58 58 58 15 221 292 := certify9R (by decide +kernel)
private theorem u58_15_17 : Slice9R s58 58 58 15 292 398 := certify9R (by decide +kernel)
private theorem u58_15_18 : Slice9R s58 58 58 15 398 1296 := certify9R (by decide +kernel)
private theorem run58_15 : Slice9R s58 58 58 15 0 1296 := (link9R (link9R (link9R (link9R u58_15_0 u58_15_1) (link9R u58_15_2 u58_15_3)) (link9R (link9R u58_15_4 u58_15_5) (link9R u58_15_6 (link9R u58_15_7 u58_15_8)))) (link9R (link9R (link9R u58_15_9 u58_15_10) (link9R u58_15_11 (link9R u58_15_12 u58_15_13))) (link9R (link9R u58_15_14 u58_15_15) (link9R u58_15_16 (link9R u58_15_17 u58_15_18)))))
private theorem u58_16_0 : Slice9R s58 58 58 16 0 10 := certify9R (by decide +kernel)
private theorem u58_16_1 : Slice9R s58 58 58 16 10 12 := certify9R (by decide +kernel)
private theorem u58_16_2 : Slice9R s58 58 58 16 12 14 := certify9R (by decide +kernel)
private theorem u58_16_3 : Slice9R s58 58 58 16 14 16 := certify9R (by decide +kernel)
private theorem u58_16_4 : Slice9R s58 58 58 16 16 44 := certify9R (by decide +kernel)
private theorem u58_16_5 : Slice9R s58 58 58 16 44 47 := certify9R (by decide +kernel)
private theorem u58_16_6 : Slice9R s58 58 58 16 47 49 := certify9R (by decide +kernel)
private theorem u58_16_7 : Slice9R s58 58 58 16 49 80 := certify9R (by decide +kernel)
private theorem u58_16_8 : Slice9R s58 58 58 16 80 83 := certify9R (by decide +kernel)
private theorem u58_16_9 : Slice9R s58 58 58 16 83 113 := certify9R (by decide +kernel)
private theorem u58_16_10 : Slice9R s58 58 58 16 113 117 := certify9R (by decide +kernel)
private theorem u58_16_11 : Slice9R s58 58 58 16 117 149 := certify9R (by decide +kernel)
private theorem u58_16_12 : Slice9R s58 58 58 16 149 183 := certify9R (by decide +kernel)
private theorem u58_16_13 : Slice9R s58 58 58 16 183 221 := certify9R (by decide +kernel)
private theorem u58_16_14 : Slice9R s58 58 58 16 221 292 := certify9R (by decide +kernel)
private theorem u58_16_15 : Slice9R s58 58 58 16 292 433 := certify9R (by decide +kernel)
private theorem u58_16_16 : Slice9R s58 58 58 16 433 1296 := certify9R (by decide +kernel)
private theorem run58_16 : Slice9R s58 58 58 16 0 1296 := (link9R (link9R (link9R (link9R u58_16_0 u58_16_1) (link9R u58_16_2 u58_16_3)) (link9R (link9R u58_16_4 u58_16_5) (link9R u58_16_6 u58_16_7))) (link9R (link9R (link9R u58_16_8 u58_16_9) (link9R u58_16_10 u58_16_11)) (link9R (link9R u58_16_12 u58_16_13) (link9R u58_16_14 (link9R u58_16_15 u58_16_16)))))
private theorem u58_17_0 : Slice9R s58 58 58 17 0 9 := certify9R (by decide +kernel)
private theorem u58_17_1 : Slice9R s58 58 58 17 9 11 := certify9R (by decide +kernel)
private theorem u58_17_2 : Slice9R s58 58 58 17 11 13 := certify9R (by decide +kernel)
private theorem u58_17_3 : Slice9R s58 58 58 17 13 41 := certify9R (by decide +kernel)
private theorem u58_17_4 : Slice9R s58 58 58 17 41 45 := certify9R (by decide +kernel)
private theorem u58_17_5 : Slice9R s58 58 58 17 45 47 := certify9R (by decide +kernel)
private theorem u58_17_6 : Slice9R s58 58 58 17 47 77 := certify9R (by decide +kernel)
private theorem u58_17_7 : Slice9R s58 58 58 17 77 81 := certify9R (by decide +kernel)
private theorem u58_17_8 : Slice9R s58 58 58 17 81 83 := certify9R (by decide +kernel)
private theorem u58_17_9 : Slice9R s58 58 58 17 83 115 := certify9R (by decide +kernel)
private theorem u58_17_10 : Slice9R s58 58 58 17 115 147 := certify9R (by decide +kernel)
private theorem u58_17_11 : Slice9R s58 58 58 17 147 183 := certify9R (by decide +kernel)
private theorem u58_17_12 : Slice9R s58 58 58 17 183 255 := certify9R (by decide +kernel)
private theorem u58_17_13 : Slice9R s58 58 58 17 255 362 := certify9R (by decide +kernel)
private theorem u58_17_14 : Slice9R s58 58 58 17 362 1296 := certify9R (by decide +kernel)
private theorem run58_17 : Slice9R s58 58 58 17 0 1296 := (link9R (link9R (link9R u58_17_0 (link9R u58_17_1 u58_17_2)) (link9R (link9R u58_17_3 u58_17_4) (link9R u58_17_5 u58_17_6))) (link9R (link9R (link9R u58_17_7 u58_17_8) (link9R u58_17_9 u58_17_10)) (link9R (link9R u58_17_11 u58_17_12) (link9R u58_17_13 u58_17_14))))
private theorem u58_18_0 : Slice9R s58 58 58 18 0 9 := certify9R (by decide +kernel)
private theorem u58_18_1 : Slice9R s58 58 58 18 9 11 := certify9R (by decide +kernel)
private theorem u58_18_2 : Slice9R s58 58 58 18 11 13 := certify9R (by decide +kernel)
private theorem u58_18_3 : Slice9R s58 58 58 18 13 43 := certify9R (by decide +kernel)
private theorem u58_18_4 : Slice9R s58 58 58 18 43 46 := certify9R (by decide +kernel)
private theorem u58_18_5 : Slice9R s58 58 58 18 46 48 := certify9R (by decide +kernel)
private theorem u58_18_6 : Slice9R s58 58 58 18 48 79 := certify9R (by decide +kernel)
private theorem u58_18_7 : Slice9R s58 58 58 18 79 82 := certify9R (by decide +kernel)
private theorem u58_18_8 : Slice9R s58 58 58 18 82 114 := certify9R (by decide +kernel)
private theorem u58_18_9 : Slice9R s58 58 58 18 114 148 := certify9R (by decide +kernel)
private theorem u58_18_10 : Slice9R s58 58 58 18 148 217 := certify9R (by decide +kernel)
private theorem u58_18_11 : Slice9R s58 58 58 18 217 291 := certify9R (by decide +kernel)
private theorem u58_18_12 : Slice9R s58 58 58 18 291 1296 := certify9R (by decide +kernel)
private theorem run58_18 : Slice9R s58 58 58 18 0 1296 := (link9R (link9R (link9R u58_18_0 (link9R u58_18_1 u58_18_2)) (link9R u58_18_3 (link9R u58_18_4 u58_18_5))) (link9R (link9R u58_18_6 (link9R u58_18_7 u58_18_8)) (link9R (link9R u58_18_9 u58_18_10) (link9R u58_18_11 u58_18_12))))
private theorem u58_19_0 : Slice9R s58 58 58 19 0 8 := certify9R (by decide +kernel)
private theorem u58_19_1 : Slice9R s58 58 58 19 8 11 := certify9R (by decide +kernel)
private theorem u58_19_2 : Slice9R s58 58 58 19 11 40 := certify9R (by decide +kernel)
private theorem u58_19_3 : Slice9R s58 58 58 19 40 45 := certify9R (by decide +kernel)
private theorem u58_19_4 : Slice9R s58 58 58 19 45 47 := certify9R (by decide +kernel)
private theorem u58_19_5 : Slice9R s58 58 58 19 47 78 := certify9R (by decide +kernel)
private theorem u58_19_6 : Slice9R s58 58 58 19 78 81 := certify9R (by decide +kernel)
private theorem u58_19_7 : Slice9R s58 58 58 19 81 114 := certify9R (by decide +kernel)
private theorem u58_19_8 : Slice9R s58 58 58 19 114 149 := certify9R (by decide +kernel)
private theorem u58_19_9 : Slice9R s58 58 58 19 149 253 := certify9R (by decide +kernel)
private theorem u58_19_10 : Slice9R s58 58 58 19 253 1296 := certify9R (by decide +kernel)
private theorem run58_19 : Slice9R s58 58 58 19 0 1296 := (link9R (link9R (link9R u58_19_0 u58_19_1) (link9R u58_19_2 (link9R u58_19_3 u58_19_4))) (link9R (link9R u58_19_5 (link9R u58_19_6 u58_19_7)) (link9R u58_19_8 (link9R u58_19_9 u58_19_10))))
private theorem u58_20_0 : Slice9R s58 58 58 20 0 8 := certify9R (by decide +kernel)
private theorem u58_20_1 : Slice9R s58 58 58 20 8 11 := certify9R (by decide +kernel)
private theorem u58_20_2 : Slice9R s58 58 58 20 11 42 := certify9R (by decide +kernel)
private theorem u58_20_3 : Slice9R s58 58 58 20 42 45 := certify9R (by decide +kernel)
private theorem u58_20_4 : Slice9R s58 58 58 20 45 76 := certify9R (by decide +kernel)
private theorem u58_20_5 : Slice9R s58 58 58 20 76 80 := certify9R (by decide +kernel)
private theorem u58_20_6 : Slice9R s58 58 58 20 80 114 := certify9R (by decide +kernel)
private theorem u58_20_7 : Slice9R s58 58 58 20 114 217 := certify9R (by decide +kernel)
private theorem u58_20_8 : Slice9R s58 58 58 20 217 1296 := certify9R (by decide +kernel)
private theorem run58_20 : Slice9R s58 58 58 20 0 1296 := (link9R (link9R (link9R u58_20_0 u58_20_1) (link9R u58_20_2 u58_20_3)) (link9R (link9R u58_20_4 u58_20_5) (link9R u58_20_6 (link9R u58_20_7 u58_20_8))))
private theorem u58_21_0 : Slice9R s58 58 58 21 0 8 := certify9R (by decide +kernel)
private theorem u58_21_1 : Slice9R s58 58 58 21 8 10 := certify9R (by decide +kernel)
private theorem u58_21_2 : Slice9R s58 58 58 21 10 40 := certify9R (by decide +kernel)
private theorem u58_21_3 : Slice9R s58 58 58 21 40 44 := certify9R (by decide +kernel)
private theorem u58_21_4 : Slice9R s58 58 58 21 44 76 := certify9R (by decide +kernel)
private theorem u58_21_5 : Slice9R s58 58 58 21 76 111 := certify9R (by decide +kernel)
private theorem u58_21_6 : Slice9R s58 58 58 21 111 183 := certify9R (by decide +kernel)
private theorem u58_21_7 : Slice9R s58 58 58 21 183 1296 := certify9R (by decide +kernel)
private theorem run58_21 : Slice9R s58 58 58 21 0 1296 := (link9R (link9R (link9R u58_21_0 u58_21_1) (link9R u58_21_2 u58_21_3)) (link9R (link9R u58_21_4 u58_21_5) (link9R u58_21_6 u58_21_7)))
private theorem u58_22_0 : Slice9R s58 58 58 22 0 8 := certify9R (by decide +kernel)
private theorem u58_22_1 : Slice9R s58 58 58 22 8 10 := certify9R (by decide +kernel)
private theorem u58_22_2 : Slice9R s58 58 58 22 10 42 := certify9R (by decide +kernel)
private theorem u58_22_3 : Slice9R s58 58 58 22 42 75 := certify9R (by decide +kernel)
private theorem u58_22_4 : Slice9R s58 58 58 22 75 112 := certify9R (by decide +kernel)
private theorem u58_22_5 : Slice9R s58 58 58 22 112 289 := certify9R (by decide +kernel)
private theorem u58_22_6 : Slice9R s58 58 58 22 289 1296 := certify9R (by decide +kernel)
private theorem run58_22 : Slice9R s58 58 58 22 0 1296 := (link9R (link9R u58_22_0 (link9R u58_22_1 u58_22_2)) (link9R (link9R u58_22_3 u58_22_4) (link9R u58_22_5 u58_22_6)))
private theorem u58_23_0 : Slice9R s58 58 58 23 0 7 := certify9R (by decide +kernel)
private theorem u58_23_1 : Slice9R s58 58 58 23 7 37 := certify9R (by decide +kernel)
private theorem u58_23_2 : Slice9R s58 58 58 23 37 43 := certify9R (by decide +kernel)
private theorem u58_23_3 : Slice9R s58 58 58 23 43 110 := certify9R (by decide +kernel)
private theorem u58_23_4 : Slice9R s58 58 58 23 110 1296 := certify9R (by decide +kernel)
private theorem run58_23 : Slice9R s58 58 58 23 0 1296 := (link9R (link9R u58_23_0 u58_23_1) (link9R u58_23_2 (link9R u58_23_3 u58_23_4)))
private theorem u58_24_0 : Slice9R s58 58 58 24 0 7 := certify9R (by decide +kernel)
private theorem u58_24_1 : Slice9R s58 58 58 24 7 40 := certify9R (by decide +kernel)
private theorem u58_24_2 : Slice9R s58 58 58 24 40 76 := certify9R (by decide +kernel)
private theorem u58_24_3 : Slice9R s58 58 58 24 76 1296 := certify9R (by decide +kernel)
private theorem run58_24 : Slice9R s58 58 58 24 0 1296 := (link9R (link9R u58_24_0 u58_24_1) (link9R u58_24_2 u58_24_3))
private theorem u58_25_0 : Slice9R s58 58 58 25 0 7 := certify9R (by decide +kernel)
private theorem u58_25_1 : Slice9R s58 58 58 25 7 74 := certify9R (by decide +kernel)
private theorem u58_25_2 : Slice9R s58 58 58 25 74 1296 := certify9R (by decide +kernel)
private theorem run58_25 : Slice9R s58 58 58 25 0 1296 := (link9R u58_25_0 (link9R u58_25_1 u58_25_2))
private theorem u58_26_0 : Slice9R s58 58 58 26 0 39 := certify9R (by decide +kernel)
private theorem u58_26_1 : Slice9R s58 58 58 26 39 1296 := certify9R (by decide +kernel)
private theorem run58_26 : Slice9R s58 58 58 26 0 1296 := (link9R u58_26_0 u58_26_1)
private theorem u58_27_0 : Slice9R s58 58 58 27 0 109 := certify9R (by decide +kernel)
private theorem u58_27_1 : Slice9R s58 58 58 27 109 1296 := certify9R (by decide +kernel)
private theorem run58_27 : Slice9R s58 58 58 27 0 1296 := (link9R u58_27_0 u58_27_1)
private theorem u58_28_0 : Slice9R s58 58 58 28 0 1296 := certify9R (by decide +kernel)
private theorem run58_28 : Slice9R s58 58 58 28 0 1296 := u58_28_0
private theorem u58_29_0 : Slice9R s58 58 58 29 0 1296 := certify9R (by decide +kernel)
private theorem run58_29 : Slice9R s58 58 58 29 0 1296 := u58_29_0
private theorem u58_30_0 : Slice9R s58 58 58 30 0 1296 := certify9R (by decide +kernel)
private theorem run58_30 : Slice9R s58 58 58 30 0 1296 := u58_30_0
private theorem u58_31_0 : Slice9R s58 58 58 31 0 1296 := certify9R (by decide +kernel)
private theorem run58_31 : Slice9R s58 58 58 31 0 1296 := u58_31_0
private theorem u58_32_0 : Slice9R s58 58 58 32 0 1296 := certify9R (by decide +kernel)
private theorem run58_32 : Slice9R s58 58 58 32 0 1296 := u58_32_0
theorem full58 : Full9R s58 58 58 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run58_7
  by_cases e8 : q = 8
  · subst q; exact run58_8
  by_cases e9 : q = 9
  · subst q; exact run58_9
  by_cases e10 : q = 10
  · subst q; exact run58_10
  by_cases e11 : q = 11
  · subst q; exact run58_11
  by_cases e12 : q = 12
  · subst q; exact run58_12
  by_cases e13 : q = 13
  · subst q; exact run58_13
  by_cases e14 : q = 14
  · subst q; exact run58_14
  by_cases e15 : q = 15
  · subst q; exact run58_15
  by_cases e16 : q = 16
  · subst q; exact run58_16
  by_cases e17 : q = 17
  · subst q; exact run58_17
  by_cases e18 : q = 18
  · subst q; exact run58_18
  by_cases e19 : q = 19
  · subst q; exact run58_19
  by_cases e20 : q = 20
  · subst q; exact run58_20
  by_cases e21 : q = 21
  · subst q; exact run58_21
  by_cases e22 : q = 22
  · subst q; exact run58_22
  by_cases e23 : q = 23
  · subst q; exact run58_23
  by_cases e24 : q = 24
  · subst q; exact run58_24
  by_cases e25 : q = 25
  · subst q; exact run58_25
  by_cases e26 : q = 26
  · subst q; exact run58_26
  by_cases e27 : q = 27
  · subst q; exact run58_27
  by_cases e28 : q = 28
  · subst q; exact run58_28
  by_cases e29 : q = 29
  · subst q; exact run58_29
  by_cases e30 : q = 30
  · subst q; exact run58_30
  by_cases e31 : q = 31
  · subst q; exact run58_31
  by_cases e32 : q = 32
  · subst q; exact run58_32
  omega
end E612.Odd.Keel.Low
