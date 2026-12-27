import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s74 : Stream := keelInput% 74 74 ".lake/keel/74-74.bin"
theorem grid74 : grid 74 = true := by decide +kernel
theorem page74 : pages s74 74 74 = true := by decide +kernel
theorem cap74 : SharpR s74 74 74 := by unfold SharpR; decide +kernel
private theorem u74_7_0 : Slice9R s74 74 74 7 0 1296 := certify9R (by decide +kernel)
private theorem run74_7 : Slice9R s74 74 74 7 0 1296 := u74_7_0
private theorem u74_8_0 : Slice9R s74 74 74 8 0 1296 := certify9R (by decide +kernel)
private theorem run74_8 : Slice9R s74 74 74 8 0 1296 := u74_8_0
private theorem u74_9_0 : Slice9R s74 74 74 9 0 31 := certify9R (by decide +kernel)
private theorem u74_9_1 : Slice9R s74 74 74 9 31 95 := certify9R (by decide +kernel)
private theorem u74_9_2 : Slice9R s74 74 74 9 95 1080 := certify9R (by decide +kernel)
private theorem u74_9_3 : Slice9R s74 74 74 9 1080 1296 := certify9R (by decide +kernel)
private theorem run74_9 : Slice9R s74 74 74 9 0 1296 := (link9R (link9R u74_9_0 u74_9_1) (link9R u74_9_2 u74_9_3))
private theorem u74_10_0 : Slice9R s74 74 74 10 0 23 := certify9R (by decide +kernel)
private theorem u74_10_1 : Slice9R s74 74 74 10 23 27 := certify9R (by decide +kernel)
private theorem u74_10_2 : Slice9R s74 74 74 10 27 55 := certify9R (by decide +kernel)
private theorem u74_10_3 : Slice9R s74 74 74 10 55 59 := certify9R (by decide +kernel)
private theorem u74_10_4 : Slice9R s74 74 74 10 59 89 := certify9R (by decide +kernel)
private theorem u74_10_5 : Slice9R s74 74 74 10 89 93 := certify9R (by decide +kernel)
private theorem u74_10_6 : Slice9R s74 74 74 10 93 125 := certify9R (by decide +kernel)
private theorem u74_10_7 : Slice9R s74 74 74 10 125 160 := certify9R (by decide +kernel)
private theorem u74_10_8 : Slice9R s74 74 74 10 160 687 := certify9R (by decide +kernel)
private theorem u74_10_9 : Slice9R s74 74 74 10 687 937 := certify9R (by decide +kernel)
private theorem u74_10_10 : Slice9R s74 74 74 10 937 1296 := certify9R (by decide +kernel)
private theorem run74_10 : Slice9R s74 74 74 10 0 1296 := (link9R (link9R (link9R u74_10_0 u74_10_1) (link9R u74_10_2 (link9R u74_10_3 u74_10_4))) (link9R (link9R u74_10_5 (link9R u74_10_6 u74_10_7)) (link9R u74_10_8 (link9R u74_10_9 u74_10_10))))
private theorem u74_11_0 : Slice9R s74 74 74 11 0 19 := certify9R (by decide +kernel)
private theorem u74_11_1 : Slice9R s74 74 74 11 19 22 := certify9R (by decide +kernel)
private theorem u74_11_2 : Slice9R s74 74 74 11 22 25 := certify9R (by decide +kernel)
private theorem u74_11_3 : Slice9R s74 74 74 11 25 52 := certify9R (by decide +kernel)
private theorem u74_11_4 : Slice9R s74 74 74 11 52 55 := certify9R (by decide +kernel)
private theorem u74_11_5 : Slice9R s74 74 74 11 55 58 := certify9R (by decide +kernel)
private theorem u74_11_6 : Slice9R s74 74 74 11 58 86 := certify9R (by decide +kernel)
private theorem u74_11_7 : Slice9R s74 74 74 11 86 89 := certify9R (by decide +kernel)
private theorem u74_11_8 : Slice9R s74 74 74 11 89 92 := certify9R (by decide +kernel)
private theorem u74_11_9 : Slice9R s74 74 74 11 92 122 := certify9R (by decide +kernel)
private theorem u74_11_10 : Slice9R s74 74 74 11 122 125 := certify9R (by decide +kernel)
private theorem u74_11_11 : Slice9R s74 74 74 11 125 158 := certify9R (by decide +kernel)
private theorem u74_11_12 : Slice9R s74 74 74 11 158 506 := certify9R (by decide +kernel)
private theorem u74_11_13 : Slice9R s74 74 74 11 506 650 := certify9R (by decide +kernel)
private theorem u74_11_14 : Slice9R s74 74 74 11 650 1296 := certify9R (by decide +kernel)
private theorem run74_11 : Slice9R s74 74 74 11 0 1296 := (link9R (link9R (link9R u74_11_0 (link9R u74_11_1 u74_11_2)) (link9R (link9R u74_11_3 u74_11_4) (link9R u74_11_5 u74_11_6))) (link9R (link9R (link9R u74_11_7 u74_11_8) (link9R u74_11_9 u74_11_10)) (link9R (link9R u74_11_11 u74_11_12) (link9R u74_11_13 u74_11_14))))
private theorem u74_12_0 : Slice9R s74 74 74 12 0 16 := certify9R (by decide +kernel)
private theorem u74_12_1 : Slice9R s74 74 74 12 16 18 := certify9R (by decide +kernel)
private theorem u74_12_2 : Slice9R s74 74 74 12 18 20 := certify9R (by decide +kernel)
private theorem u74_12_3 : Slice9R s74 74 74 12 20 22 := certify9R (by decide +kernel)
private theorem u74_12_4 : Slice9R s74 74 74 12 22 24 := certify9R (by decide +kernel)
private theorem u74_12_5 : Slice9R s74 74 74 12 24 50 := certify9R (by decide +kernel)
private theorem u74_12_6 : Slice9R s74 74 74 12 50 52 := certify9R (by decide +kernel)
private theorem u74_12_7 : Slice9R s74 74 74 12 52 54 := certify9R (by decide +kernel)
private theorem u74_12_8 : Slice9R s74 74 74 12 54 56 := certify9R (by decide +kernel)
private theorem u74_12_9 : Slice9R s74 74 74 12 56 84 := certify9R (by decide +kernel)
private theorem u74_12_10 : Slice9R s74 74 74 12 84 87 := certify9R (by decide +kernel)
private theorem u74_12_11 : Slice9R s74 74 74 12 87 89 := certify9R (by decide +kernel)
private theorem u74_12_12 : Slice9R s74 74 74 12 89 120 := certify9R (by decide +kernel)
private theorem u74_12_13 : Slice9R s74 74 74 12 120 123 := certify9R (by decide +kernel)
private theorem u74_12_14 : Slice9R s74 74 74 12 123 155 := certify9R (by decide +kernel)
private theorem u74_12_15 : Slice9R s74 74 74 12 155 189 := certify9R (by decide +kernel)
private theorem u74_12_16 : Slice9R s74 74 74 12 189 434 := certify9R (by decide +kernel)
private theorem u74_12_17 : Slice9R s74 74 74 12 434 543 := certify9R (by decide +kernel)
private theorem u74_12_18 : Slice9R s74 74 74 12 543 721 := certify9R (by decide +kernel)
private theorem u74_12_19 : Slice9R s74 74 74 12 721 1296 := certify9R (by decide +kernel)
private theorem run74_12 : Slice9R s74 74 74 12 0 1296 := (link9R (link9R (link9R (link9R u74_12_0 u74_12_1) (link9R u74_12_2 (link9R u74_12_3 u74_12_4))) (link9R (link9R u74_12_5 u74_12_6) (link9R u74_12_7 (link9R u74_12_8 u74_12_9)))) (link9R (link9R (link9R u74_12_10 u74_12_11) (link9R u74_12_12 (link9R u74_12_13 u74_12_14))) (link9R (link9R u74_12_15 u74_12_16) (link9R u74_12_17 (link9R u74_12_18 u74_12_19)))))
private theorem u74_13_0 : Slice9R s74 74 74 13 0 15 := certify9R (by decide +kernel)
private theorem u74_13_1 : Slice9R s74 74 74 13 15 17 := certify9R (by decide +kernel)
private theorem u74_13_2 : Slice9R s74 74 74 13 17 19 := certify9R (by decide +kernel)
private theorem u74_13_3 : Slice9R s74 74 74 13 19 21 := certify9R (by decide +kernel)
private theorem u74_13_4 : Slice9R s74 74 74 13 21 48 := certify9R (by decide +kernel)
private theorem u74_13_5 : Slice9R s74 74 74 13 48 50 := certify9R (by decide +kernel)
private theorem u74_13_6 : Slice9R s74 74 74 13 50 52 := certify9R (by decide +kernel)
private theorem u74_13_7 : Slice9R s74 74 74 13 52 54 := certify9R (by decide +kernel)
private theorem u74_13_8 : Slice9R s74 74 74 13 54 83 := certify9R (by decide +kernel)
private theorem u74_13_9 : Slice9R s74 74 74 13 83 85 := certify9R (by decide +kernel)
private theorem u74_13_10 : Slice9R s74 74 74 13 85 87 := certify9R (by decide +kernel)
private theorem u74_13_11 : Slice9R s74 74 74 13 87 118 := certify9R (by decide +kernel)
private theorem u74_13_12 : Slice9R s74 74 74 13 118 120 := certify9R (by decide +kernel)
private theorem u74_13_13 : Slice9R s74 74 74 13 120 153 := certify9R (by decide +kernel)
private theorem u74_13_14 : Slice9R s74 74 74 13 153 188 := certify9R (by decide +kernel)
private theorem u74_13_15 : Slice9R s74 74 74 13 188 293 := certify9R (by decide +kernel)
private theorem u74_13_16 : Slice9R s74 74 74 13 293 433 := certify9R (by decide +kernel)
private theorem u74_13_17 : Slice9R s74 74 74 13 433 577 := certify9R (by decide +kernel)
private theorem u74_13_18 : Slice9R s74 74 74 13 577 1296 := certify9R (by decide +kernel)
private theorem run74_13 : Slice9R s74 74 74 13 0 1296 := (link9R (link9R (link9R (link9R u74_13_0 u74_13_1) (link9R u74_13_2 u74_13_3)) (link9R (link9R u74_13_4 u74_13_5) (link9R u74_13_6 (link9R u74_13_7 u74_13_8)))) (link9R (link9R (link9R u74_13_9 u74_13_10) (link9R u74_13_11 (link9R u74_13_12 u74_13_13))) (link9R (link9R u74_13_14 u74_13_15) (link9R u74_13_16 (link9R u74_13_17 u74_13_18)))))
private theorem u74_14_0 : Slice9R s74 74 74 14 0 12 := certify9R (by decide +kernel)
private theorem u74_14_1 : Slice9R s74 74 74 14 12 14 := certify9R (by decide +kernel)
private theorem u74_14_2 : Slice9R s74 74 74 14 14 16 := certify9R (by decide +kernel)
private theorem u74_14_3 : Slice9R s74 74 74 14 16 18 := certify9R (by decide +kernel)
private theorem u74_14_4 : Slice9R s74 74 74 14 18 20 := certify9R (by decide +kernel)
private theorem u74_14_5 : Slice9R s74 74 74 14 20 46 := certify9R (by decide +kernel)
private theorem u74_14_6 : Slice9R s74 74 74 14 46 48 := certify9R (by decide +kernel)
private theorem u74_14_7 : Slice9R s74 74 74 14 48 50 := certify9R (by decide +kernel)
private theorem u74_14_8 : Slice9R s74 74 74 14 50 52 := certify9R (by decide +kernel)
private theorem u74_14_9 : Slice9R s74 74 74 14 52 77 := certify9R (by decide +kernel)
private theorem u74_14_10 : Slice9R s74 74 74 14 77 83 := certify9R (by decide +kernel)
private theorem u74_14_11 : Slice9R s74 74 74 14 83 85 := certify9R (by decide +kernel)
private theorem u74_14_12 : Slice9R s74 74 74 14 85 113 := certify9R (by decide +kernel)
private theorem u74_14_13 : Slice9R s74 74 74 14 113 118 := certify9R (by decide +kernel)
private theorem u74_14_14 : Slice9R s74 74 74 14 118 120 := certify9R (by decide +kernel)
private theorem u74_14_15 : Slice9R s74 74 74 14 120 152 := certify9R (by decide +kernel)
private theorem u74_14_16 : Slice9R s74 74 74 14 152 154 := certify9R (by decide +kernel)
private theorem u74_14_17 : Slice9R s74 74 74 14 154 187 := certify9R (by decide +kernel)
private theorem u74_14_18 : Slice9R s74 74 74 14 187 222 := certify9R (by decide +kernel)
private theorem u74_14_19 : Slice9R s74 74 74 14 222 292 := certify9R (by decide +kernel)
private theorem u74_14_20 : Slice9R s74 74 74 14 292 362 := certify9R (by decide +kernel)
private theorem u74_14_21 : Slice9R s74 74 74 14 362 435 := certify9R (by decide +kernel)
private theorem u74_14_22 : Slice9R s74 74 74 14 435 1296 := certify9R (by decide +kernel)
private theorem run74_14 : Slice9R s74 74 74 14 0 1296 := (link9R (link9R (link9R (link9R u74_14_0 u74_14_1) (link9R u74_14_2 (link9R u74_14_3 u74_14_4))) (link9R (link9R u74_14_5 (link9R u74_14_6 u74_14_7)) (link9R u74_14_8 (link9R u74_14_9 u74_14_10)))) (link9R (link9R (link9R u74_14_11 (link9R u74_14_12 u74_14_13)) (link9R u74_14_14 (link9R u74_14_15 u74_14_16))) (link9R (link9R u74_14_17 (link9R u74_14_18 u74_14_19)) (link9R u74_14_20 (link9R u74_14_21 u74_14_22)))))
private theorem u74_15_0 : Slice9R s74 74 74 15 0 10 := certify9R (by decide +kernel)
private theorem u74_15_1 : Slice9R s74 74 74 15 10 12 := certify9R (by decide +kernel)
private theorem u74_15_2 : Slice9R s74 74 74 15 12 14 := certify9R (by decide +kernel)
private theorem u74_15_3 : Slice9R s74 74 74 15 14 16 := certify9R (by decide +kernel)
private theorem u74_15_4 : Slice9R s74 74 74 15 16 18 := certify9R (by decide +kernel)
private theorem u74_15_5 : Slice9R s74 74 74 15 18 44 := certify9R (by decide +kernel)
private theorem u74_15_6 : Slice9R s74 74 74 15 44 47 := certify9R (by decide +kernel)
private theorem u74_15_7 : Slice9R s74 74 74 15 47 49 := certify9R (by decide +kernel)
private theorem u74_15_8 : Slice9R s74 74 74 15 49 51 := certify9R (by decide +kernel)
private theorem u74_15_9 : Slice9R s74 74 74 15 51 79 := certify9R (by decide +kernel)
private theorem u74_15_10 : Slice9R s74 74 74 15 79 82 := certify9R (by decide +kernel)
private theorem u74_15_11 : Slice9R s74 74 74 15 82 84 := certify9R (by decide +kernel)
private theorem u74_15_12 : Slice9R s74 74 74 15 84 111 := certify9R (by decide +kernel)
private theorem u74_15_13 : Slice9R s74 74 74 15 111 117 := certify9R (by decide +kernel)
private theorem u74_15_14 : Slice9R s74 74 74 15 117 119 := certify9R (by decide +kernel)
private theorem u74_15_15 : Slice9R s74 74 74 15 119 150 := certify9R (by decide +kernel)
private theorem u74_15_16 : Slice9R s74 74 74 15 150 153 := certify9R (by decide +kernel)
private theorem u74_15_17 : Slice9R s74 74 74 15 153 186 := certify9R (by decide +kernel)
private theorem u74_15_18 : Slice9R s74 74 74 15 186 221 := certify9R (by decide +kernel)
private theorem u74_15_19 : Slice9R s74 74 74 15 221 290 := certify9R (by decide +kernel)
private theorem u74_15_20 : Slice9R s74 74 74 15 290 361 := certify9R (by decide +kernel)
private theorem u74_15_21 : Slice9R s74 74 74 15 361 469 := certify9R (by decide +kernel)
private theorem u74_15_22 : Slice9R s74 74 74 15 469 1296 := certify9R (by decide +kernel)
private theorem run74_15 : Slice9R s74 74 74 15 0 1296 := (link9R (link9R (link9R (link9R u74_15_0 u74_15_1) (link9R u74_15_2 (link9R u74_15_3 u74_15_4))) (link9R (link9R u74_15_5 (link9R u74_15_6 u74_15_7)) (link9R u74_15_8 (link9R u74_15_9 u74_15_10)))) (link9R (link9R (link9R u74_15_11 (link9R u74_15_12 u74_15_13)) (link9R u74_15_14 (link9R u74_15_15 u74_15_16))) (link9R (link9R u74_15_17 (link9R u74_15_18 u74_15_19)) (link9R u74_15_20 (link9R u74_15_21 u74_15_22)))))
private theorem u74_16_0 : Slice9R s74 74 74 16 0 9 := certify9R (by decide +kernel)
private theorem u74_16_1 : Slice9R s74 74 74 16 9 11 := certify9R (by decide +kernel)
private theorem u74_16_2 : Slice9R s74 74 74 16 11 13 := certify9R (by decide +kernel)
private theorem u74_16_3 : Slice9R s74 74 74 16 13 15 := certify9R (by decide +kernel)
private theorem u74_16_4 : Slice9R s74 74 74 16 15 39 := certify9R (by decide +kernel)
private theorem u74_16_5 : Slice9R s74 74 74 16 39 45 := certify9R (by decide +kernel)
private theorem u74_16_6 : Slice9R s74 74 74 16 45 47 := certify9R (by decide +kernel)
private theorem u74_16_7 : Slice9R s74 74 74 16 47 49 := certify9R (by decide +kernel)
private theorem u74_16_8 : Slice9R s74 74 74 16 49 78 := certify9R (by decide +kernel)
private theorem u74_16_9 : Slice9R s74 74 74 16 78 81 := certify9R (by decide +kernel)
private theorem u74_16_10 : Slice9R s74 74 74 16 81 83 := certify9R (by decide +kernel)
private theorem u74_16_11 : Slice9R s74 74 74 16 83 110 := certify9R (by decide +kernel)
private theorem u74_16_12 : Slice9R s74 74 74 16 110 116 := certify9R (by decide +kernel)
private theorem u74_16_13 : Slice9R s74 74 74 16 116 118 := certify9R (by decide +kernel)
private theorem u74_16_14 : Slice9R s74 74 74 16 118 150 := certify9R (by decide +kernel)
private theorem u74_16_15 : Slice9R s74 74 74 16 150 182 := certify9R (by decide +kernel)
private theorem u74_16_16 : Slice9R s74 74 74 16 182 219 := certify9R (by decide +kernel)
private theorem u74_16_17 : Slice9R s74 74 74 16 219 256 := certify9R (by decide +kernel)
private theorem u74_16_18 : Slice9R s74 74 74 16 256 327 := certify9R (by decide +kernel)
private theorem u74_16_19 : Slice9R s74 74 74 16 327 434 := certify9R (by decide +kernel)
private theorem u74_16_20 : Slice9R s74 74 74 16 434 1296 := certify9R (by decide +kernel)
private theorem run74_16 : Slice9R s74 74 74 16 0 1296 := (link9R (link9R (link9R (link9R u74_16_0 u74_16_1) (link9R u74_16_2 (link9R u74_16_3 u74_16_4))) (link9R (link9R u74_16_5 u74_16_6) (link9R u74_16_7 (link9R u74_16_8 u74_16_9)))) (link9R (link9R (link9R u74_16_10 u74_16_11) (link9R u74_16_12 (link9R u74_16_13 u74_16_14))) (link9R (link9R u74_16_15 (link9R u74_16_16 u74_16_17)) (link9R u74_16_18 (link9R u74_16_19 u74_16_20)))))
private theorem u74_17_0 : Slice9R s74 74 74 17 0 8 := certify9R (by decide +kernel)
private theorem u74_17_1 : Slice9R s74 74 74 17 8 10 := certify9R (by decide +kernel)
private theorem u74_17_2 : Slice9R s74 74 74 17 10 12 := certify9R (by decide +kernel)
private theorem u74_17_3 : Slice9R s74 74 74 17 12 14 := certify9R (by decide +kernel)
private theorem u74_17_4 : Slice9R s74 74 74 17 14 42 := certify9R (by decide +kernel)
private theorem u74_17_5 : Slice9R s74 74 74 17 42 45 := certify9R (by decide +kernel)
private theorem u74_17_6 : Slice9R s74 74 74 17 45 47 := certify9R (by decide +kernel)
private theorem u74_17_7 : Slice9R s74 74 74 17 47 74 := certify9R (by decide +kernel)
private theorem u74_17_8 : Slice9R s74 74 74 17 74 80 := certify9R (by decide +kernel)
private theorem u74_17_9 : Slice9R s74 74 74 17 80 82 := certify9R (by decide +kernel)
private theorem u74_17_10 : Slice9R s74 74 74 17 82 110 := certify9R (by decide +kernel)
private theorem u74_17_11 : Slice9R s74 74 74 17 110 115 := certify9R (by decide +kernel)
private theorem u74_17_12 : Slice9R s74 74 74 17 115 117 := certify9R (by decide +kernel)
private theorem u74_17_13 : Slice9R s74 74 74 17 117 149 := certify9R (by decide +kernel)
private theorem u74_17_14 : Slice9R s74 74 74 17 149 183 := certify9R (by decide +kernel)
private theorem u74_17_15 : Slice9R s74 74 74 17 183 220 := certify9R (by decide +kernel)
private theorem u74_17_16 : Slice9R s74 74 74 17 220 291 := certify9R (by decide +kernel)
private theorem u74_17_17 : Slice9R s74 74 74 17 291 398 := certify9R (by decide +kernel)
private theorem u74_17_18 : Slice9R s74 74 74 17 398 1296 := certify9R (by decide +kernel)
private theorem run74_17 : Slice9R s74 74 74 17 0 1296 := (link9R (link9R (link9R (link9R u74_17_0 u74_17_1) (link9R u74_17_2 u74_17_3)) (link9R (link9R u74_17_4 u74_17_5) (link9R u74_17_6 (link9R u74_17_7 u74_17_8)))) (link9R (link9R (link9R u74_17_9 u74_17_10) (link9R u74_17_11 (link9R u74_17_12 u74_17_13))) (link9R (link9R u74_17_14 u74_17_15) (link9R u74_17_16 (link9R u74_17_17 u74_17_18)))))
private theorem u74_18_0 : Slice9R s74 74 74 18 0 8 := certify9R (by decide +kernel)
private theorem u74_18_1 : Slice9R s74 74 74 18 8 10 := certify9R (by decide +kernel)
private theorem u74_18_2 : Slice9R s74 74 74 18 10 12 := certify9R (by decide +kernel)
private theorem u74_18_3 : Slice9R s74 74 74 18 12 38 := certify9R (by decide +kernel)
private theorem u74_18_4 : Slice9R s74 74 74 18 38 44 := certify9R (by decide +kernel)
private theorem u74_18_5 : Slice9R s74 74 74 18 44 46 := certify9R (by decide +kernel)
private theorem u74_18_6 : Slice9R s74 74 74 18 46 48 := certify9R (by decide +kernel)
private theorem u74_18_7 : Slice9R s74 74 74 18 48 77 := certify9R (by decide +kernel)
private theorem u74_18_8 : Slice9R s74 74 74 18 77 80 := certify9R (by decide +kernel)
private theorem u74_18_9 : Slice9R s74 74 74 18 80 82 := certify9R (by decide +kernel)
private theorem u74_18_10 : Slice9R s74 74 74 18 82 113 := certify9R (by decide +kernel)
private theorem u74_18_11 : Slice9R s74 74 74 18 113 116 := certify9R (by decide +kernel)
private theorem u74_18_12 : Slice9R s74 74 74 18 116 149 := certify9R (by decide +kernel)
private theorem u74_18_13 : Slice9R s74 74 74 18 149 184 := certify9R (by decide +kernel)
private theorem u74_18_14 : Slice9R s74 74 74 18 184 255 := certify9R (by decide +kernel)
private theorem u74_18_15 : Slice9R s74 74 74 18 255 362 := certify9R (by decide +kernel)
private theorem u74_18_16 : Slice9R s74 74 74 18 362 1296 := certify9R (by decide +kernel)
private theorem run74_18 : Slice9R s74 74 74 18 0 1296 := (link9R (link9R (link9R (link9R u74_18_0 u74_18_1) (link9R u74_18_2 u74_18_3)) (link9R (link9R u74_18_4 u74_18_5) (link9R u74_18_6 u74_18_7))) (link9R (link9R (link9R u74_18_8 u74_18_9) (link9R u74_18_10 u74_18_11)) (link9R (link9R u74_18_12 u74_18_13) (link9R u74_18_14 (link9R u74_18_15 u74_18_16)))))
private theorem u74_19_0 : Slice9R s74 74 74 19 0 7 := certify9R (by decide +kernel)
private theorem u74_19_1 : Slice9R s74 74 74 19 7 9 := certify9R (by decide +kernel)
private theorem u74_19_2 : Slice9R s74 74 74 19 9 11 := certify9R (by decide +kernel)
private theorem u74_19_3 : Slice9R s74 74 74 19 11 38 := certify9R (by decide +kernel)
private theorem u74_19_4 : Slice9R s74 74 74 19 38 43 := certify9R (by decide +kernel)
private theorem u74_19_5 : Slice9R s74 74 74 19 43 45 := certify9R (by decide +kernel)
private theorem u74_19_6 : Slice9R s74 74 74 19 45 47 := certify9R (by decide +kernel)
private theorem u74_19_7 : Slice9R s74 74 74 19 47 77 := certify9R (by decide +kernel)
private theorem u74_19_8 : Slice9R s74 74 74 19 77 80 := certify9R (by decide +kernel)
private theorem u74_19_9 : Slice9R s74 74 74 19 80 111 := certify9R (by decide +kernel)
private theorem u74_19_10 : Slice9R s74 74 74 19 111 115 := certify9R (by decide +kernel)
private theorem u74_19_11 : Slice9R s74 74 74 19 115 149 := certify9R (by decide +kernel)
private theorem u74_19_12 : Slice9R s74 74 74 19 149 218 := certify9R (by decide +kernel)
private theorem u74_19_13 : Slice9R s74 74 74 19 218 325 := certify9R (by decide +kernel)
private theorem u74_19_14 : Slice9R s74 74 74 19 325 1296 := certify9R (by decide +kernel)
private theorem run74_19 : Slice9R s74 74 74 19 0 1296 := (link9R (link9R (link9R u74_19_0 (link9R u74_19_1 u74_19_2)) (link9R (link9R u74_19_3 u74_19_4) (link9R u74_19_5 u74_19_6))) (link9R (link9R (link9R u74_19_7 u74_19_8) (link9R u74_19_9 u74_19_10)) (link9R (link9R u74_19_11 u74_19_12) (link9R u74_19_13 u74_19_14))))
private theorem u74_20_0 : Slice9R s74 74 74 20 0 7 := certify9R (by decide +kernel)
private theorem u74_20_1 : Slice9R s74 74 74 20 7 9 := certify9R (by decide +kernel)
private theorem u74_20_2 : Slice9R s74 74 74 20 9 11 := certify9R (by decide +kernel)
private theorem u74_20_3 : Slice9R s74 74 74 20 11 41 := certify9R (by decide +kernel)
private theorem u74_20_4 : Slice9R s74 74 74 20 41 44 := certify9R (by decide +kernel)
private theorem u74_20_5 : Slice9R s74 74 74 20 44 46 := certify9R (by decide +kernel)
private theorem u74_20_6 : Slice9R s74 74 74 20 46 77 := certify9R (by decide +kernel)
private theorem u74_20_7 : Slice9R s74 74 74 20 77 80 := certify9R (by decide +kernel)
private theorem u74_20_8 : Slice9R s74 74 74 20 80 113 := certify9R (by decide +kernel)
private theorem u74_20_9 : Slice9R s74 74 74 20 113 148 := certify9R (by decide +kernel)
private theorem u74_20_10 : Slice9R s74 74 74 20 148 252 := certify9R (by decide +kernel)
private theorem u74_20_11 : Slice9R s74 74 74 20 252 1296 := certify9R (by decide +kernel)
private theorem run74_20 : Slice9R s74 74 74 20 0 1296 := (link9R (link9R (link9R u74_20_0 (link9R u74_20_1 u74_20_2)) (link9R u74_20_3 (link9R u74_20_4 u74_20_5))) (link9R (link9R u74_20_6 (link9R u74_20_7 u74_20_8)) (link9R u74_20_9 (link9R u74_20_10 u74_20_11))))
private theorem u74_21_0 : Slice9R s74 74 74 21 0 7 := certify9R (by decide +kernel)
private theorem u74_21_1 : Slice9R s74 74 74 21 7 9 := certify9R (by decide +kernel)
private theorem u74_21_2 : Slice9R s74 74 74 21 9 38 := certify9R (by decide +kernel)
private theorem u74_21_3 : Slice9R s74 74 74 21 38 43 := certify9R (by decide +kernel)
private theorem u74_21_4 : Slice9R s74 74 74 21 43 45 := certify9R (by decide +kernel)
private theorem u74_21_5 : Slice9R s74 74 74 21 45 77 := certify9R (by decide +kernel)
private theorem u74_21_6 : Slice9R s74 74 74 21 77 110 := certify9R (by decide +kernel)
private theorem u74_21_7 : Slice9R s74 74 74 21 110 147 := certify9R (by decide +kernel)
private theorem u74_21_8 : Slice9R s74 74 74 21 147 254 := certify9R (by decide +kernel)
private theorem u74_21_9 : Slice9R s74 74 74 21 254 1296 := certify9R (by decide +kernel)
private theorem run74_21 : Slice9R s74 74 74 21 0 1296 := (link9R (link9R (link9R u74_21_0 u74_21_1) (link9R u74_21_2 (link9R u74_21_3 u74_21_4))) (link9R (link9R u74_21_5 u74_21_6) (link9R u74_21_7 (link9R u74_21_8 u74_21_9))))
private theorem u74_22_0 : Slice9R s74 74 74 22 0 7 := certify9R (by decide +kernel)
private theorem u74_22_1 : Slice9R s74 74 74 22 7 9 := certify9R (by decide +kernel)
private theorem u74_22_2 : Slice9R s74 74 74 22 9 38 := certify9R (by decide +kernel)
private theorem u74_22_3 : Slice9R s74 74 74 22 38 43 := certify9R (by decide +kernel)
private theorem u74_22_4 : Slice9R s74 74 74 22 43 75 := certify9R (by decide +kernel)
private theorem u74_22_5 : Slice9R s74 74 74 22 75 110 := certify9R (by decide +kernel)
private theorem u74_22_6 : Slice9R s74 74 74 22 110 182 := certify9R (by decide +kernel)
private theorem u74_22_7 : Slice9R s74 74 74 22 182 1296 := certify9R (by decide +kernel)
private theorem run74_22 : Slice9R s74 74 74 22 0 1296 := (link9R (link9R (link9R u74_22_0 u74_22_1) (link9R u74_22_2 u74_22_3)) (link9R (link9R u74_22_4 u74_22_5) (link9R u74_22_6 u74_22_7)))
private theorem u74_23_0 : Slice9R s74 74 74 23 0 7 := certify9R (by decide +kernel)
private theorem u74_23_1 : Slice9R s74 74 74 23 7 9 := certify9R (by decide +kernel)
private theorem u74_23_2 : Slice9R s74 74 74 23 9 41 := certify9R (by decide +kernel)
private theorem u74_23_3 : Slice9R s74 74 74 23 41 73 := certify9R (by decide +kernel)
private theorem u74_23_4 : Slice9R s74 74 74 23 73 111 := certify9R (by decide +kernel)
private theorem u74_23_5 : Slice9R s74 74 74 23 111 1296 := certify9R (by decide +kernel)
private theorem run74_23 : Slice9R s74 74 74 23 0 1296 := (link9R (link9R u74_23_0 (link9R u74_23_1 u74_23_2)) (link9R u74_23_3 (link9R u74_23_4 u74_23_5)))
private theorem u74_24_0 : Slice9R s74 74 74 24 0 6 := certify9R (by decide +kernel)
private theorem u74_24_1 : Slice9R s74 74 74 24 6 8 := certify9R (by decide +kernel)
private theorem u74_24_2 : Slice9R s74 74 74 24 8 41 := certify9R (by decide +kernel)
private theorem u74_24_3 : Slice9R s74 74 74 24 41 76 := certify9R (by decide +kernel)
private theorem u74_24_4 : Slice9R s74 74 74 24 76 1296 := certify9R (by decide +kernel)
private theorem run74_24 : Slice9R s74 74 74 24 0 1296 := (link9R (link9R u74_24_0 u74_24_1) (link9R u74_24_2 (link9R u74_24_3 u74_24_4)))
private theorem u74_25_0 : Slice9R s74 74 74 25 0 6 := certify9R (by decide +kernel)
private theorem u74_25_1 : Slice9R s74 74 74 25 6 39 := certify9R (by decide +kernel)
private theorem u74_25_2 : Slice9R s74 74 74 25 39 108 := certify9R (by decide +kernel)
private theorem u74_25_3 : Slice9R s74 74 74 25 108 1296 := certify9R (by decide +kernel)
private theorem run74_25 : Slice9R s74 74 74 25 0 1296 := (link9R (link9R u74_25_0 u74_25_1) (link9R u74_25_2 u74_25_3))
private theorem u74_26_0 : Slice9R s74 74 74 26 0 6 := certify9R (by decide +kernel)
private theorem u74_26_1 : Slice9R s74 74 74 26 6 74 := certify9R (by decide +kernel)
private theorem u74_26_2 : Slice9R s74 74 74 26 74 1296 := certify9R (by decide +kernel)
private theorem run74_26 : Slice9R s74 74 74 26 0 1296 := (link9R u74_26_0 (link9R u74_26_1 u74_26_2))
private theorem u74_27_0 : Slice9R s74 74 74 27 0 38 := certify9R (by decide +kernel)
private theorem u74_27_1 : Slice9R s74 74 74 27 38 1296 := certify9R (by decide +kernel)
private theorem run74_27 : Slice9R s74 74 74 27 0 1296 := (link9R u74_27_0 u74_27_1)
private theorem u74_28_0 : Slice9R s74 74 74 28 0 1296 := certify9R (by decide +kernel)
private theorem run74_28 : Slice9R s74 74 74 28 0 1296 := u74_28_0
private theorem u74_29_0 : Slice9R s74 74 74 29 0 1296 := certify9R (by decide +kernel)
private theorem run74_29 : Slice9R s74 74 74 29 0 1296 := u74_29_0
private theorem u74_30_0 : Slice9R s74 74 74 30 0 1296 := certify9R (by decide +kernel)
private theorem run74_30 : Slice9R s74 74 74 30 0 1296 := u74_30_0
private theorem u74_31_0 : Slice9R s74 74 74 31 0 1296 := certify9R (by decide +kernel)
private theorem run74_31 : Slice9R s74 74 74 31 0 1296 := u74_31_0
private theorem u74_32_0 : Slice9R s74 74 74 32 0 1296 := certify9R (by decide +kernel)
private theorem run74_32 : Slice9R s74 74 74 32 0 1296 := u74_32_0
theorem full74 : Full9R s74 74 74 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run74_7
  by_cases e8 : q = 8
  · subst q; exact run74_8
  by_cases e9 : q = 9
  · subst q; exact run74_9
  by_cases e10 : q = 10
  · subst q; exact run74_10
  by_cases e11 : q = 11
  · subst q; exact run74_11
  by_cases e12 : q = 12
  · subst q; exact run74_12
  by_cases e13 : q = 13
  · subst q; exact run74_13
  by_cases e14 : q = 14
  · subst q; exact run74_14
  by_cases e15 : q = 15
  · subst q; exact run74_15
  by_cases e16 : q = 16
  · subst q; exact run74_16
  by_cases e17 : q = 17
  · subst q; exact run74_17
  by_cases e18 : q = 18
  · subst q; exact run74_18
  by_cases e19 : q = 19
  · subst q; exact run74_19
  by_cases e20 : q = 20
  · subst q; exact run74_20
  by_cases e21 : q = 21
  · subst q; exact run74_21
  by_cases e22 : q = 22
  · subst q; exact run74_22
  by_cases e23 : q = 23
  · subst q; exact run74_23
  by_cases e24 : q = 24
  · subst q; exact run74_24
  by_cases e25 : q = 25
  · subst q; exact run74_25
  by_cases e26 : q = 26
  · subst q; exact run74_26
  by_cases e27 : q = 27
  · subst q; exact run74_27
  by_cases e28 : q = 28
  · subst q; exact run74_28
  by_cases e29 : q = 29
  · subst q; exact run74_29
  by_cases e30 : q = 30
  · subst q; exact run74_30
  by_cases e31 : q = 31
  · subst q; exact run74_31
  by_cases e32 : q = 32
  · subst q; exact run74_32
  omega
end E612.Odd.Keel.Low
