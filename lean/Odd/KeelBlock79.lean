import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s79 : Stream := keelInput% 79 79 ".lake/keel/79-79.bin"
theorem grid79 : grid 79 = true := by decide +kernel
theorem page79 : pages s79 79 79 = true := by decide +kernel
theorem cap79 : SharpR s79 79 79 := by unfold SharpR; decide +kernel
private theorem u79_7_0 : Slice9R s79 79 79 7 0 1296 := certify9R (by decide +kernel)
private theorem run79_7 : Slice9R s79 79 79 7 0 1296 := u79_7_0
private theorem u79_8_0 : Slice9R s79 79 79 8 0 1296 := certify9R (by decide +kernel)
private theorem run79_8 : Slice9R s79 79 79 8 0 1296 := u79_8_0
private theorem u79_9_0 : Slice9R s79 79 79 9 0 30 := certify9R (by decide +kernel)
private theorem u79_9_1 : Slice9R s79 79 79 9 30 63 := certify9R (by decide +kernel)
private theorem u79_9_2 : Slice9R s79 79 79 9 63 901 := certify9R (by decide +kernel)
private theorem u79_9_3 : Slice9R s79 79 79 9 901 1296 := certify9R (by decide +kernel)
private theorem run79_9 : Slice9R s79 79 79 9 0 1296 := (link9R (link9R u79_9_0 u79_9_1) (link9R u79_9_2 u79_9_3))
private theorem u79_10_0 : Slice9R s79 79 79 10 0 23 := certify9R (by decide +kernel)
private theorem u79_10_1 : Slice9R s79 79 79 10 23 26 := certify9R (by decide +kernel)
private theorem u79_10_2 : Slice9R s79 79 79 10 26 29 := certify9R (by decide +kernel)
private theorem u79_10_3 : Slice9R s79 79 79 10 29 57 := certify9R (by decide +kernel)
private theorem u79_10_4 : Slice9R s79 79 79 10 57 60 := certify9R (by decide +kernel)
private theorem u79_10_5 : Slice9R s79 79 79 10 60 90 := certify9R (by decide +kernel)
private theorem u79_10_6 : Slice9R s79 79 79 10 90 94 := certify9R (by decide +kernel)
private theorem u79_10_7 : Slice9R s79 79 79 10 94 126 := certify9R (by decide +kernel)
private theorem u79_10_8 : Slice9R s79 79 79 10 126 161 := certify9R (by decide +kernel)
private theorem u79_10_9 : Slice9R s79 79 79 10 161 720 := certify9R (by decide +kernel)
private theorem u79_10_10 : Slice9R s79 79 79 10 720 1008 := certify9R (by decide +kernel)
private theorem u79_10_11 : Slice9R s79 79 79 10 1008 1296 := certify9R (by decide +kernel)
private theorem run79_10 : Slice9R s79 79 79 10 0 1296 := (link9R (link9R (link9R u79_10_0 (link9R u79_10_1 u79_10_2)) (link9R u79_10_3 (link9R u79_10_4 u79_10_5))) (link9R (link9R u79_10_6 (link9R u79_10_7 u79_10_8)) (link9R u79_10_9 (link9R u79_10_10 u79_10_11))))
private theorem u79_11_0 : Slice9R s79 79 79 11 0 19 := certify9R (by decide +kernel)
private theorem u79_11_1 : Slice9R s79 79 79 11 19 22 := certify9R (by decide +kernel)
private theorem u79_11_2 : Slice9R s79 79 79 11 22 25 := certify9R (by decide +kernel)
private theorem u79_11_3 : Slice9R s79 79 79 11 25 52 := certify9R (by decide +kernel)
private theorem u79_11_4 : Slice9R s79 79 79 11 52 55 := certify9R (by decide +kernel)
private theorem u79_11_5 : Slice9R s79 79 79 11 55 58 := certify9R (by decide +kernel)
private theorem u79_11_6 : Slice9R s79 79 79 11 58 86 := certify9R (by decide +kernel)
private theorem u79_11_7 : Slice9R s79 79 79 11 86 89 := certify9R (by decide +kernel)
private theorem u79_11_8 : Slice9R s79 79 79 11 89 92 := certify9R (by decide +kernel)
private theorem u79_11_9 : Slice9R s79 79 79 11 92 122 := certify9R (by decide +kernel)
private theorem u79_11_10 : Slice9R s79 79 79 11 122 125 := certify9R (by decide +kernel)
private theorem u79_11_11 : Slice9R s79 79 79 11 125 157 := certify9R (by decide +kernel)
private theorem u79_11_12 : Slice9R s79 79 79 11 157 192 := certify9R (by decide +kernel)
private theorem u79_11_13 : Slice9R s79 79 79 11 192 579 := certify9R (by decide +kernel)
private theorem u79_11_14 : Slice9R s79 79 79 11 579 721 := certify9R (by decide +kernel)
private theorem u79_11_15 : Slice9R s79 79 79 11 721 1296 := certify9R (by decide +kernel)
private theorem run79_11 : Slice9R s79 79 79 11 0 1296 := (link9R (link9R (link9R (link9R u79_11_0 u79_11_1) (link9R u79_11_2 u79_11_3)) (link9R (link9R u79_11_4 u79_11_5) (link9R u79_11_6 u79_11_7))) (link9R (link9R (link9R u79_11_8 u79_11_9) (link9R u79_11_10 u79_11_11)) (link9R (link9R u79_11_12 u79_11_13) (link9R u79_11_14 u79_11_15))))
private theorem u79_12_0 : Slice9R s79 79 79 12 0 16 := certify9R (by decide +kernel)
private theorem u79_12_1 : Slice9R s79 79 79 12 16 18 := certify9R (by decide +kernel)
private theorem u79_12_2 : Slice9R s79 79 79 12 18 20 := certify9R (by decide +kernel)
private theorem u79_12_3 : Slice9R s79 79 79 12 20 22 := certify9R (by decide +kernel)
private theorem u79_12_4 : Slice9R s79 79 79 12 22 24 := certify9R (by decide +kernel)
private theorem u79_12_5 : Slice9R s79 79 79 12 24 50 := certify9R (by decide +kernel)
private theorem u79_12_6 : Slice9R s79 79 79 12 50 52 := certify9R (by decide +kernel)
private theorem u79_12_7 : Slice9R s79 79 79 12 52 54 := certify9R (by decide +kernel)
private theorem u79_12_8 : Slice9R s79 79 79 12 54 56 := certify9R (by decide +kernel)
private theorem u79_12_9 : Slice9R s79 79 79 12 56 84 := certify9R (by decide +kernel)
private theorem u79_12_10 : Slice9R s79 79 79 12 84 86 := certify9R (by decide +kernel)
private theorem u79_12_11 : Slice9R s79 79 79 12 86 88 := certify9R (by decide +kernel)
private theorem u79_12_12 : Slice9R s79 79 79 12 88 90 := certify9R (by decide +kernel)
private theorem u79_12_13 : Slice9R s79 79 79 12 90 121 := certify9R (by decide +kernel)
private theorem u79_12_14 : Slice9R s79 79 79 12 121 123 := certify9R (by decide +kernel)
private theorem u79_12_15 : Slice9R s79 79 79 12 123 154 := certify9R (by decide +kernel)
private theorem u79_12_16 : Slice9R s79 79 79 12 154 157 := certify9R (by decide +kernel)
private theorem u79_12_17 : Slice9R s79 79 79 12 157 294 := certify9R (by decide +kernel)
private theorem u79_12_18 : Slice9R s79 79 79 12 294 506 := certify9R (by decide +kernel)
private theorem u79_12_19 : Slice9R s79 79 79 12 506 614 := certify9R (by decide +kernel)
private theorem u79_12_20 : Slice9R s79 79 79 12 614 1296 := certify9R (by decide +kernel)
private theorem run79_12 : Slice9R s79 79 79 12 0 1296 := (link9R (link9R (link9R (link9R u79_12_0 u79_12_1) (link9R u79_12_2 (link9R u79_12_3 u79_12_4))) (link9R (link9R u79_12_5 u79_12_6) (link9R u79_12_7 (link9R u79_12_8 u79_12_9)))) (link9R (link9R (link9R u79_12_10 u79_12_11) (link9R u79_12_12 (link9R u79_12_13 u79_12_14))) (link9R (link9R u79_12_15 (link9R u79_12_16 u79_12_17)) (link9R u79_12_18 (link9R u79_12_19 u79_12_20)))))
private theorem u79_13_0 : Slice9R s79 79 79 13 0 15 := certify9R (by decide +kernel)
private theorem u79_13_1 : Slice9R s79 79 79 13 15 17 := certify9R (by decide +kernel)
private theorem u79_13_2 : Slice9R s79 79 79 13 17 19 := certify9R (by decide +kernel)
private theorem u79_13_3 : Slice9R s79 79 79 13 19 21 := certify9R (by decide +kernel)
private theorem u79_13_4 : Slice9R s79 79 79 13 21 48 := certify9R (by decide +kernel)
private theorem u79_13_5 : Slice9R s79 79 79 13 48 50 := certify9R (by decide +kernel)
private theorem u79_13_6 : Slice9R s79 79 79 13 50 52 := certify9R (by decide +kernel)
private theorem u79_13_7 : Slice9R s79 79 79 13 52 54 := certify9R (by decide +kernel)
private theorem u79_13_8 : Slice9R s79 79 79 13 54 83 := certify9R (by decide +kernel)
private theorem u79_13_9 : Slice9R s79 79 79 13 83 85 := certify9R (by decide +kernel)
private theorem u79_13_10 : Slice9R s79 79 79 13 85 87 := certify9R (by decide +kernel)
private theorem u79_13_11 : Slice9R s79 79 79 13 87 118 := certify9R (by decide +kernel)
private theorem u79_13_12 : Slice9R s79 79 79 13 118 120 := certify9R (by decide +kernel)
private theorem u79_13_13 : Slice9R s79 79 79 13 120 153 := certify9R (by decide +kernel)
private theorem u79_13_14 : Slice9R s79 79 79 13 153 155 := certify9R (by decide +kernel)
private theorem u79_13_15 : Slice9R s79 79 79 13 155 223 := certify9R (by decide +kernel)
private theorem u79_13_16 : Slice9R s79 79 79 13 223 363 := certify9R (by decide +kernel)
private theorem u79_13_17 : Slice9R s79 79 79 13 363 471 := certify9R (by decide +kernel)
private theorem u79_13_18 : Slice9R s79 79 79 13 471 684 := certify9R (by decide +kernel)
private theorem u79_13_19 : Slice9R s79 79 79 13 684 1296 := certify9R (by decide +kernel)
private theorem run79_13 : Slice9R s79 79 79 13 0 1296 := (link9R (link9R (link9R (link9R u79_13_0 u79_13_1) (link9R u79_13_2 (link9R u79_13_3 u79_13_4))) (link9R (link9R u79_13_5 u79_13_6) (link9R u79_13_7 (link9R u79_13_8 u79_13_9)))) (link9R (link9R (link9R u79_13_10 u79_13_11) (link9R u79_13_12 (link9R u79_13_13 u79_13_14))) (link9R (link9R u79_13_15 u79_13_16) (link9R u79_13_17 (link9R u79_13_18 u79_13_19)))))
private theorem u79_14_0 : Slice9R s79 79 79 14 0 12 := certify9R (by decide +kernel)
private theorem u79_14_1 : Slice9R s79 79 79 14 12 14 := certify9R (by decide +kernel)
private theorem u79_14_2 : Slice9R s79 79 79 14 14 16 := certify9R (by decide +kernel)
private theorem u79_14_3 : Slice9R s79 79 79 14 16 18 := certify9R (by decide +kernel)
private theorem u79_14_4 : Slice9R s79 79 79 14 18 20 := certify9R (by decide +kernel)
private theorem u79_14_5 : Slice9R s79 79 79 14 20 46 := certify9R (by decide +kernel)
private theorem u79_14_6 : Slice9R s79 79 79 14 46 48 := certify9R (by decide +kernel)
private theorem u79_14_7 : Slice9R s79 79 79 14 48 50 := certify9R (by decide +kernel)
private theorem u79_14_8 : Slice9R s79 79 79 14 50 52 := certify9R (by decide +kernel)
private theorem u79_14_9 : Slice9R s79 79 79 14 52 74 := certify9R (by decide +kernel)
private theorem u79_14_10 : Slice9R s79 79 79 14 74 82 := certify9R (by decide +kernel)
private theorem u79_14_11 : Slice9R s79 79 79 14 82 84 := certify9R (by decide +kernel)
private theorem u79_14_12 : Slice9R s79 79 79 14 84 86 := certify9R (by decide +kernel)
private theorem u79_14_13 : Slice9R s79 79 79 14 86 116 := certify9R (by decide +kernel)
private theorem u79_14_14 : Slice9R s79 79 79 14 116 118 := certify9R (by decide +kernel)
private theorem u79_14_15 : Slice9R s79 79 79 14 118 120 := certify9R (by decide +kernel)
private theorem u79_14_16 : Slice9R s79 79 79 14 120 151 := certify9R (by decide +kernel)
private theorem u79_14_17 : Slice9R s79 79 79 14 151 154 := certify9R (by decide +kernel)
private theorem u79_14_18 : Slice9R s79 79 79 14 154 187 := certify9R (by decide +kernel)
private theorem u79_14_19 : Slice9R s79 79 79 14 187 222 := certify9R (by decide +kernel)
private theorem u79_14_20 : Slice9R s79 79 79 14 222 292 := certify9R (by decide +kernel)
private theorem u79_14_21 : Slice9R s79 79 79 14 292 362 := certify9R (by decide +kernel)
private theorem u79_14_22 : Slice9R s79 79 79 14 362 434 := certify9R (by decide +kernel)
private theorem u79_14_23 : Slice9R s79 79 79 14 434 613 := certify9R (by decide +kernel)
private theorem u79_14_24 : Slice9R s79 79 79 14 613 1296 := certify9R (by decide +kernel)
private theorem run79_14 : Slice9R s79 79 79 14 0 1296 := (link9R (link9R (link9R (link9R u79_14_0 (link9R u79_14_1 u79_14_2)) (link9R u79_14_3 (link9R u79_14_4 u79_14_5))) (link9R (link9R u79_14_6 (link9R u79_14_7 u79_14_8)) (link9R u79_14_9 (link9R u79_14_10 u79_14_11)))) (link9R (link9R (link9R u79_14_12 (link9R u79_14_13 u79_14_14)) (link9R u79_14_15 (link9R u79_14_16 u79_14_17))) (link9R (link9R u79_14_18 (link9R u79_14_19 u79_14_20)) (link9R (link9R u79_14_21 u79_14_22) (link9R u79_14_23 u79_14_24)))))
private theorem u79_15_0 : Slice9R s79 79 79 15 0 10 := certify9R (by decide +kernel)
private theorem u79_15_1 : Slice9R s79 79 79 15 10 12 := certify9R (by decide +kernel)
private theorem u79_15_2 : Slice9R s79 79 79 15 12 14 := certify9R (by decide +kernel)
private theorem u79_15_3 : Slice9R s79 79 79 15 14 16 := certify9R (by decide +kernel)
private theorem u79_15_4 : Slice9R s79 79 79 15 16 18 := certify9R (by decide +kernel)
private theorem u79_15_5 : Slice9R s79 79 79 15 18 44 := certify9R (by decide +kernel)
private theorem u79_15_6 : Slice9R s79 79 79 15 44 46 := certify9R (by decide +kernel)
private theorem u79_15_7 : Slice9R s79 79 79 15 46 48 := certify9R (by decide +kernel)
private theorem u79_15_8 : Slice9R s79 79 79 15 48 50 := certify9R (by decide +kernel)
private theorem u79_15_9 : Slice9R s79 79 79 15 50 73 := certify9R (by decide +kernel)
private theorem u79_15_10 : Slice9R s79 79 79 15 73 81 := certify9R (by decide +kernel)
private theorem u79_15_11 : Slice9R s79 79 79 15 81 83 := certify9R (by decide +kernel)
private theorem u79_15_12 : Slice9R s79 79 79 15 83 85 := certify9R (by decide +kernel)
private theorem u79_15_13 : Slice9R s79 79 79 15 85 115 := certify9R (by decide +kernel)
private theorem u79_15_14 : Slice9R s79 79 79 15 115 117 := certify9R (by decide +kernel)
private theorem u79_15_15 : Slice9R s79 79 79 15 117 119 := certify9R (by decide +kernel)
private theorem u79_15_16 : Slice9R s79 79 79 15 119 150 := certify9R (by decide +kernel)
private theorem u79_15_17 : Slice9R s79 79 79 15 150 153 := certify9R (by decide +kernel)
private theorem u79_15_18 : Slice9R s79 79 79 15 153 186 := certify9R (by decide +kernel)
private theorem u79_15_19 : Slice9R s79 79 79 15 186 221 := certify9R (by decide +kernel)
private theorem u79_15_20 : Slice9R s79 79 79 15 221 289 := certify9R (by decide +kernel)
private theorem u79_15_21 : Slice9R s79 79 79 15 289 328 := certify9R (by decide +kernel)
private theorem u79_15_22 : Slice9R s79 79 79 15 328 432 := certify9R (by decide +kernel)
private theorem u79_15_23 : Slice9R s79 79 79 15 432 1296 := certify9R (by decide +kernel)
private theorem run79_15 : Slice9R s79 79 79 15 0 1296 := (link9R (link9R (link9R (link9R u79_15_0 (link9R u79_15_1 u79_15_2)) (link9R u79_15_3 (link9R u79_15_4 u79_15_5))) (link9R (link9R u79_15_6 (link9R u79_15_7 u79_15_8)) (link9R u79_15_9 (link9R u79_15_10 u79_15_11)))) (link9R (link9R (link9R u79_15_12 (link9R u79_15_13 u79_15_14)) (link9R u79_15_15 (link9R u79_15_16 u79_15_17))) (link9R (link9R u79_15_18 (link9R u79_15_19 u79_15_20)) (link9R u79_15_21 (link9R u79_15_22 u79_15_23)))))
private theorem u79_16_0 : Slice9R s79 79 79 16 0 9 := certify9R (by decide +kernel)
private theorem u79_16_1 : Slice9R s79 79 79 16 9 11 := certify9R (by decide +kernel)
private theorem u79_16_2 : Slice9R s79 79 79 16 11 13 := certify9R (by decide +kernel)
private theorem u79_16_3 : Slice9R s79 79 79 16 13 15 := certify9R (by decide +kernel)
private theorem u79_16_4 : Slice9R s79 79 79 16 15 37 := certify9R (by decide +kernel)
private theorem u79_16_5 : Slice9R s79 79 79 16 37 44 := certify9R (by decide +kernel)
private theorem u79_16_6 : Slice9R s79 79 79 16 44 46 := certify9R (by decide +kernel)
private theorem u79_16_7 : Slice9R s79 79 79 16 46 48 := certify9R (by decide +kernel)
private theorem u79_16_8 : Slice9R s79 79 79 16 48 72 := certify9R (by decide +kernel)
private theorem u79_16_9 : Slice9R s79 79 79 16 72 80 := certify9R (by decide +kernel)
private theorem u79_16_10 : Slice9R s79 79 79 16 80 82 := certify9R (by decide +kernel)
private theorem u79_16_11 : Slice9R s79 79 79 16 82 84 := certify9R (by decide +kernel)
private theorem u79_16_12 : Slice9R s79 79 79 16 84 114 := certify9R (by decide +kernel)
private theorem u79_16_13 : Slice9R s79 79 79 16 114 117 := certify9R (by decide +kernel)
private theorem u79_16_14 : Slice9R s79 79 79 16 117 147 := certify9R (by decide +kernel)
private theorem u79_16_15 : Slice9R s79 79 79 16 147 151 := certify9R (by decide +kernel)
private theorem u79_16_16 : Slice9R s79 79 79 16 151 184 := certify9R (by decide +kernel)
private theorem u79_16_17 : Slice9R s79 79 79 16 184 220 := certify9R (by decide +kernel)
private theorem u79_16_18 : Slice9R s79 79 79 16 220 256 := certify9R (by decide +kernel)
private theorem u79_16_19 : Slice9R s79 79 79 16 256 326 := certify9R (by decide +kernel)
private theorem u79_16_20 : Slice9R s79 79 79 16 326 433 := certify9R (by decide +kernel)
private theorem u79_16_21 : Slice9R s79 79 79 16 433 1296 := certify9R (by decide +kernel)
private theorem run79_16 : Slice9R s79 79 79 16 0 1296 := (link9R (link9R (link9R (link9R u79_16_0 u79_16_1) (link9R u79_16_2 (link9R u79_16_3 u79_16_4))) (link9R (link9R u79_16_5 (link9R u79_16_6 u79_16_7)) (link9R u79_16_8 (link9R u79_16_9 u79_16_10)))) (link9R (link9R (link9R u79_16_11 u79_16_12) (link9R u79_16_13 (link9R u79_16_14 u79_16_15))) (link9R (link9R u79_16_16 (link9R u79_16_17 u79_16_18)) (link9R u79_16_19 (link9R u79_16_20 u79_16_21)))))
private theorem u79_17_0 : Slice9R s79 79 79 17 0 8 := certify9R (by decide +kernel)
private theorem u79_17_1 : Slice9R s79 79 79 17 8 10 := certify9R (by decide +kernel)
private theorem u79_17_2 : Slice9R s79 79 79 17 10 12 := certify9R (by decide +kernel)
private theorem u79_17_3 : Slice9R s79 79 79 17 12 14 := certify9R (by decide +kernel)
private theorem u79_17_4 : Slice9R s79 79 79 17 14 42 := certify9R (by decide +kernel)
private theorem u79_17_5 : Slice9R s79 79 79 17 42 45 := certify9R (by decide +kernel)
private theorem u79_17_6 : Slice9R s79 79 79 17 45 47 := certify9R (by decide +kernel)
private theorem u79_17_7 : Slice9R s79 79 79 17 47 72 := certify9R (by decide +kernel)
private theorem u79_17_8 : Slice9R s79 79 79 17 72 79 := certify9R (by decide +kernel)
private theorem u79_17_9 : Slice9R s79 79 79 17 79 81 := certify9R (by decide +kernel)
private theorem u79_17_10 : Slice9R s79 79 79 17 81 83 := certify9R (by decide +kernel)
private theorem u79_17_11 : Slice9R s79 79 79 17 83 113 := certify9R (by decide +kernel)
private theorem u79_17_12 : Slice9R s79 79 79 17 113 116 := certify9R (by decide +kernel)
private theorem u79_17_13 : Slice9R s79 79 79 17 116 147 := certify9R (by decide +kernel)
private theorem u79_17_14 : Slice9R s79 79 79 17 147 151 := certify9R (by decide +kernel)
private theorem u79_17_15 : Slice9R s79 79 79 17 151 185 := certify9R (by decide +kernel)
private theorem u79_17_16 : Slice9R s79 79 79 17 185 254 := certify9R (by decide +kernel)
private theorem u79_17_17 : Slice9R s79 79 79 17 254 325 := certify9R (by decide +kernel)
private theorem u79_17_18 : Slice9R s79 79 79 17 325 433 := certify9R (by decide +kernel)
private theorem u79_17_19 : Slice9R s79 79 79 17 433 1296 := certify9R (by decide +kernel)
private theorem run79_17 : Slice9R s79 79 79 17 0 1296 := (link9R (link9R (link9R (link9R u79_17_0 u79_17_1) (link9R u79_17_2 (link9R u79_17_3 u79_17_4))) (link9R (link9R u79_17_5 u79_17_6) (link9R u79_17_7 (link9R u79_17_8 u79_17_9)))) (link9R (link9R (link9R u79_17_10 u79_17_11) (link9R u79_17_12 (link9R u79_17_13 u79_17_14))) (link9R (link9R u79_17_15 u79_17_16) (link9R u79_17_17 (link9R u79_17_18 u79_17_19)))))
private theorem u79_18_0 : Slice9R s79 79 79 18 0 8 := certify9R (by decide +kernel)
private theorem u79_18_1 : Slice9R s79 79 79 18 8 10 := certify9R (by decide +kernel)
private theorem u79_18_2 : Slice9R s79 79 79 18 10 12 := certify9R (by decide +kernel)
private theorem u79_18_3 : Slice9R s79 79 79 18 12 36 := certify9R (by decide +kernel)
private theorem u79_18_4 : Slice9R s79 79 79 18 36 43 := certify9R (by decide +kernel)
private theorem u79_18_5 : Slice9R s79 79 79 18 43 45 := certify9R (by decide +kernel)
private theorem u79_18_6 : Slice9R s79 79 79 18 45 47 := certify9R (by decide +kernel)
private theorem u79_18_7 : Slice9R s79 79 79 18 47 77 := certify9R (by decide +kernel)
private theorem u79_18_8 : Slice9R s79 79 79 18 77 80 := certify9R (by decide +kernel)
private theorem u79_18_9 : Slice9R s79 79 79 18 80 82 := certify9R (by decide +kernel)
private theorem u79_18_10 : Slice9R s79 79 79 18 82 113 := certify9R (by decide +kernel)
private theorem u79_18_11 : Slice9R s79 79 79 18 113 116 := certify9R (by decide +kernel)
private theorem u79_18_12 : Slice9R s79 79 79 18 116 149 := certify9R (by decide +kernel)
private theorem u79_18_13 : Slice9R s79 79 79 18 149 184 := certify9R (by decide +kernel)
private theorem u79_18_14 : Slice9R s79 79 79 18 184 254 := certify9R (by decide +kernel)
private theorem u79_18_15 : Slice9R s79 79 79 18 254 326 := certify9R (by decide +kernel)
private theorem u79_18_16 : Slice9R s79 79 79 18 326 1296 := certify9R (by decide +kernel)
private theorem run79_18 : Slice9R s79 79 79 18 0 1296 := (link9R (link9R (link9R (link9R u79_18_0 u79_18_1) (link9R u79_18_2 u79_18_3)) (link9R (link9R u79_18_4 u79_18_5) (link9R u79_18_6 u79_18_7))) (link9R (link9R (link9R u79_18_8 u79_18_9) (link9R u79_18_10 u79_18_11)) (link9R (link9R u79_18_12 u79_18_13) (link9R u79_18_14 (link9R u79_18_15 u79_18_16)))))
private theorem u79_19_0 : Slice9R s79 79 79 19 0 7 := certify9R (by decide +kernel)
private theorem u79_19_1 : Slice9R s79 79 79 19 7 9 := certify9R (by decide +kernel)
private theorem u79_19_2 : Slice9R s79 79 79 19 9 11 := certify9R (by decide +kernel)
private theorem u79_19_3 : Slice9R s79 79 79 19 11 36 := certify9R (by decide +kernel)
private theorem u79_19_4 : Slice9R s79 79 79 19 36 43 := certify9R (by decide +kernel)
private theorem u79_19_5 : Slice9R s79 79 79 19 43 45 := certify9R (by decide +kernel)
private theorem u79_19_6 : Slice9R s79 79 79 19 45 47 := certify9R (by decide +kernel)
private theorem u79_19_7 : Slice9R s79 79 79 19 47 77 := certify9R (by decide +kernel)
private theorem u79_19_8 : Slice9R s79 79 79 19 77 80 := certify9R (by decide +kernel)
private theorem u79_19_9 : Slice9R s79 79 79 19 80 110 := certify9R (by decide +kernel)
private theorem u79_19_10 : Slice9R s79 79 79 19 110 115 := certify9R (by decide +kernel)
private theorem u79_19_11 : Slice9R s79 79 79 19 115 149 := certify9R (by decide +kernel)
private theorem u79_19_12 : Slice9R s79 79 79 19 149 218 := certify9R (by decide +kernel)
private theorem u79_19_13 : Slice9R s79 79 79 19 218 290 := certify9R (by decide +kernel)
private theorem u79_19_14 : Slice9R s79 79 79 19 290 1296 := certify9R (by decide +kernel)
private theorem run79_19 : Slice9R s79 79 79 19 0 1296 := (link9R (link9R (link9R u79_19_0 (link9R u79_19_1 u79_19_2)) (link9R (link9R u79_19_3 u79_19_4) (link9R u79_19_5 u79_19_6))) (link9R (link9R (link9R u79_19_7 u79_19_8) (link9R u79_19_9 u79_19_10)) (link9R (link9R u79_19_11 u79_19_12) (link9R u79_19_13 u79_19_14))))
private theorem u79_20_0 : Slice9R s79 79 79 20 0 7 := certify9R (by decide +kernel)
private theorem u79_20_1 : Slice9R s79 79 79 20 7 9 := certify9R (by decide +kernel)
private theorem u79_20_2 : Slice9R s79 79 79 20 9 11 := certify9R (by decide +kernel)
private theorem u79_20_3 : Slice9R s79 79 79 20 11 41 := certify9R (by decide +kernel)
private theorem u79_20_4 : Slice9R s79 79 79 20 41 44 := certify9R (by decide +kernel)
private theorem u79_20_5 : Slice9R s79 79 79 20 44 46 := certify9R (by decide +kernel)
private theorem u79_20_6 : Slice9R s79 79 79 20 46 77 := certify9R (by decide +kernel)
private theorem u79_20_7 : Slice9R s79 79 79 20 77 80 := certify9R (by decide +kernel)
private theorem u79_20_8 : Slice9R s79 79 79 20 80 113 := certify9R (by decide +kernel)
private theorem u79_20_9 : Slice9R s79 79 79 20 113 148 := certify9R (by decide +kernel)
private theorem u79_20_10 : Slice9R s79 79 79 20 148 219 := certify9R (by decide +kernel)
private theorem u79_20_11 : Slice9R s79 79 79 20 219 396 := certify9R (by decide +kernel)
private theorem u79_20_12 : Slice9R s79 79 79 20 396 1296 := certify9R (by decide +kernel)
private theorem run79_20 : Slice9R s79 79 79 20 0 1296 := (link9R (link9R (link9R u79_20_0 (link9R u79_20_1 u79_20_2)) (link9R u79_20_3 (link9R u79_20_4 u79_20_5))) (link9R (link9R u79_20_6 (link9R u79_20_7 u79_20_8)) (link9R (link9R u79_20_9 u79_20_10) (link9R u79_20_11 u79_20_12))))
private theorem u79_21_0 : Slice9R s79 79 79 21 0 7 := certify9R (by decide +kernel)
private theorem u79_21_1 : Slice9R s79 79 79 21 7 9 := certify9R (by decide +kernel)
private theorem u79_21_2 : Slice9R s79 79 79 21 9 37 := certify9R (by decide +kernel)
private theorem u79_21_3 : Slice9R s79 79 79 21 37 43 := certify9R (by decide +kernel)
private theorem u79_21_4 : Slice9R s79 79 79 21 43 45 := certify9R (by decide +kernel)
private theorem u79_21_5 : Slice9R s79 79 79 21 45 76 := certify9R (by decide +kernel)
private theorem u79_21_6 : Slice9R s79 79 79 21 76 79 := certify9R (by decide +kernel)
private theorem u79_21_7 : Slice9R s79 79 79 21 79 113 := certify9R (by decide +kernel)
private theorem u79_21_8 : Slice9R s79 79 79 21 113 183 := certify9R (by decide +kernel)
private theorem u79_21_9 : Slice9R s79 79 79 21 183 360 := certify9R (by decide +kernel)
private theorem u79_21_10 : Slice9R s79 79 79 21 360 1296 := certify9R (by decide +kernel)
private theorem run79_21 : Slice9R s79 79 79 21 0 1296 := (link9R (link9R (link9R u79_21_0 u79_21_1) (link9R u79_21_2 (link9R u79_21_3 u79_21_4))) (link9R (link9R u79_21_5 (link9R u79_21_6 u79_21_7)) (link9R u79_21_8 (link9R u79_21_9 u79_21_10))))
private theorem u79_22_0 : Slice9R s79 79 79 22 0 6 := certify9R (by decide +kernel)
private theorem u79_22_1 : Slice9R s79 79 79 22 6 8 := certify9R (by decide +kernel)
private theorem u79_22_2 : Slice9R s79 79 79 22 8 37 := certify9R (by decide +kernel)
private theorem u79_22_3 : Slice9R s79 79 79 22 37 42 := certify9R (by decide +kernel)
private theorem u79_22_4 : Slice9R s79 79 79 22 42 44 := certify9R (by decide +kernel)
private theorem u79_22_5 : Slice9R s79 79 79 22 44 77 := certify9R (by decide +kernel)
private theorem u79_22_6 : Slice9R s79 79 79 22 77 112 := certify9R (by decide +kernel)
private theorem u79_22_7 : Slice9R s79 79 79 22 112 218 := certify9R (by decide +kernel)
private theorem u79_22_8 : Slice9R s79 79 79 22 218 1296 := certify9R (by decide +kernel)
private theorem run79_22 : Slice9R s79 79 79 22 0 1296 := (link9R (link9R (link9R u79_22_0 u79_22_1) (link9R u79_22_2 u79_22_3)) (link9R (link9R u79_22_4 u79_22_5) (link9R u79_22_6 (link9R u79_22_7 u79_22_8))))
private theorem u79_23_0 : Slice9R s79 79 79 23 0 6 := certify9R (by decide +kernel)
private theorem u79_23_1 : Slice9R s79 79 79 23 6 8 := certify9R (by decide +kernel)
private theorem u79_23_2 : Slice9R s79 79 79 23 8 37 := certify9R (by decide +kernel)
private theorem u79_23_3 : Slice9R s79 79 79 23 37 42 := certify9R (by decide +kernel)
private theorem u79_23_4 : Slice9R s79 79 79 23 42 75 := certify9R (by decide +kernel)
private theorem u79_23_5 : Slice9R s79 79 79 23 75 111 := certify9R (by decide +kernel)
private theorem u79_23_6 : Slice9R s79 79 79 23 111 324 := certify9R (by decide +kernel)
private theorem u79_23_7 : Slice9R s79 79 79 23 324 1296 := certify9R (by decide +kernel)
private theorem run79_23 : Slice9R s79 79 79 23 0 1296 := (link9R (link9R (link9R u79_23_0 u79_23_1) (link9R u79_23_2 u79_23_3)) (link9R (link9R u79_23_4 u79_23_5) (link9R u79_23_6 u79_23_7)))
private theorem u79_24_0 : Slice9R s79 79 79 24 0 6 := certify9R (by decide +kernel)
private theorem u79_24_1 : Slice9R s79 79 79 24 6 8 := certify9R (by decide +kernel)
private theorem u79_24_2 : Slice9R s79 79 79 24 8 40 := certify9R (by decide +kernel)
private theorem u79_24_3 : Slice9R s79 79 79 24 40 74 := certify9R (by decide +kernel)
private theorem u79_24_4 : Slice9R s79 79 79 24 74 180 := certify9R (by decide +kernel)
private theorem u79_24_5 : Slice9R s79 79 79 24 180 1296 := certify9R (by decide +kernel)
private theorem run79_24 : Slice9R s79 79 79 24 0 1296 := (link9R (link9R u79_24_0 (link9R u79_24_1 u79_24_2)) (link9R u79_24_3 (link9R u79_24_4 u79_24_5)))
private theorem u79_25_0 : Slice9R s79 79 79 25 0 6 := certify9R (by decide +kernel)
private theorem u79_25_1 : Slice9R s79 79 79 25 6 39 := certify9R (by decide +kernel)
private theorem u79_25_2 : Slice9R s79 79 79 25 39 75 := certify9R (by decide +kernel)
private theorem u79_25_3 : Slice9R s79 79 79 25 75 1296 := certify9R (by decide +kernel)
private theorem run79_25 : Slice9R s79 79 79 25 0 1296 := (link9R (link9R u79_25_0 u79_25_1) (link9R u79_25_2 u79_25_3))
private theorem u79_26_0 : Slice9R s79 79 79 26 0 6 := certify9R (by decide +kernel)
private theorem u79_26_1 : Slice9R s79 79 79 26 6 73 := certify9R (by decide +kernel)
private theorem u79_26_2 : Slice9R s79 79 79 26 73 1296 := certify9R (by decide +kernel)
private theorem run79_26 : Slice9R s79 79 79 26 0 1296 := (link9R u79_26_0 (link9R u79_26_1 u79_26_2))
private theorem u79_27_0 : Slice9R s79 79 79 27 0 38 := certify9R (by decide +kernel)
private theorem u79_27_1 : Slice9R s79 79 79 27 38 1296 := certify9R (by decide +kernel)
private theorem run79_27 : Slice9R s79 79 79 27 0 1296 := (link9R u79_27_0 u79_27_1)
private theorem u79_28_0 : Slice9R s79 79 79 28 0 144 := certify9R (by decide +kernel)
private theorem u79_28_1 : Slice9R s79 79 79 28 144 1296 := certify9R (by decide +kernel)
private theorem run79_28 : Slice9R s79 79 79 28 0 1296 := (link9R u79_28_0 u79_28_1)
private theorem u79_29_0 : Slice9R s79 79 79 29 0 1296 := certify9R (by decide +kernel)
private theorem run79_29 : Slice9R s79 79 79 29 0 1296 := u79_29_0
private theorem u79_30_0 : Slice9R s79 79 79 30 0 1296 := certify9R (by decide +kernel)
private theorem run79_30 : Slice9R s79 79 79 30 0 1296 := u79_30_0
private theorem u79_31_0 : Slice9R s79 79 79 31 0 1296 := certify9R (by decide +kernel)
private theorem run79_31 : Slice9R s79 79 79 31 0 1296 := u79_31_0
private theorem u79_32_0 : Slice9R s79 79 79 32 0 1296 := certify9R (by decide +kernel)
private theorem run79_32 : Slice9R s79 79 79 32 0 1296 := u79_32_0
theorem full79 : Full9R s79 79 79 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run79_7
  by_cases e8 : q = 8
  · subst q; exact run79_8
  by_cases e9 : q = 9
  · subst q; exact run79_9
  by_cases e10 : q = 10
  · subst q; exact run79_10
  by_cases e11 : q = 11
  · subst q; exact run79_11
  by_cases e12 : q = 12
  · subst q; exact run79_12
  by_cases e13 : q = 13
  · subst q; exact run79_13
  by_cases e14 : q = 14
  · subst q; exact run79_14
  by_cases e15 : q = 15
  · subst q; exact run79_15
  by_cases e16 : q = 16
  · subst q; exact run79_16
  by_cases e17 : q = 17
  · subst q; exact run79_17
  by_cases e18 : q = 18
  · subst q; exact run79_18
  by_cases e19 : q = 19
  · subst q; exact run79_19
  by_cases e20 : q = 20
  · subst q; exact run79_20
  by_cases e21 : q = 21
  · subst q; exact run79_21
  by_cases e22 : q = 22
  · subst q; exact run79_22
  by_cases e23 : q = 23
  · subst q; exact run79_23
  by_cases e24 : q = 24
  · subst q; exact run79_24
  by_cases e25 : q = 25
  · subst q; exact run79_25
  by_cases e26 : q = 26
  · subst q; exact run79_26
  by_cases e27 : q = 27
  · subst q; exact run79_27
  by_cases e28 : q = 28
  · subst q; exact run79_28
  by_cases e29 : q = 29
  · subst q; exact run79_29
  by_cases e30 : q = 30
  · subst q; exact run79_30
  by_cases e31 : q = 31
  · subst q; exact run79_31
  by_cases e32 : q = 32
  · subst q; exact run79_32
  omega
end E612.Odd.Keel.Low
