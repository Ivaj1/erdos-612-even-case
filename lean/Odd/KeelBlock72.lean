import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s72 : Stream := keelInput% 72 72 ".lake/keel/72-72.bin"
theorem grid72 : grid 72 = true := by decide +kernel
theorem page72 : pages s72 72 72 = true := by decide +kernel
theorem cap72 : SharpR s72 72 72 := by unfold SharpR; decide +kernel
private theorem u72_7_0 : Slice9R s72 72 72 7 0 1296 := certify9R (by decide +kernel)
private theorem run72_7 : Slice9R s72 72 72 7 0 1296 := u72_7_0
private theorem u72_8_0 : Slice9R s72 72 72 8 0 1296 := certify9R (by decide +kernel)
private theorem run72_8 : Slice9R s72 72 72 8 0 1296 := u72_8_0
private theorem u72_9_0 : Slice9R s72 72 72 9 0 31 := certify9R (by decide +kernel)
private theorem u72_9_1 : Slice9R s72 72 72 9 31 95 := certify9R (by decide +kernel)
private theorem u72_9_2 : Slice9R s72 72 72 9 95 1080 := certify9R (by decide +kernel)
private theorem u72_9_3 : Slice9R s72 72 72 9 1080 1296 := certify9R (by decide +kernel)
private theorem run72_9 : Slice9R s72 72 72 9 0 1296 := (link9R (link9R u72_9_0 u72_9_1) (link9R u72_9_2 u72_9_3))
private theorem u72_10_0 : Slice9R s72 72 72 10 0 23 := certify9R (by decide +kernel)
private theorem u72_10_1 : Slice9R s72 72 72 10 23 27 := certify9R (by decide +kernel)
private theorem u72_10_2 : Slice9R s72 72 72 10 27 55 := certify9R (by decide +kernel)
private theorem u72_10_3 : Slice9R s72 72 72 10 55 59 := certify9R (by decide +kernel)
private theorem u72_10_4 : Slice9R s72 72 72 10 59 89 := certify9R (by decide +kernel)
private theorem u72_10_5 : Slice9R s72 72 72 10 89 93 := certify9R (by decide +kernel)
private theorem u72_10_6 : Slice9R s72 72 72 10 93 126 := certify9R (by decide +kernel)
private theorem u72_10_7 : Slice9R s72 72 72 10 126 161 := certify9R (by decide +kernel)
private theorem u72_10_8 : Slice9R s72 72 72 10 161 721 := certify9R (by decide +kernel)
private theorem u72_10_9 : Slice9R s72 72 72 10 721 1044 := certify9R (by decide +kernel)
private theorem u72_10_10 : Slice9R s72 72 72 10 1044 1296 := certify9R (by decide +kernel)
private theorem run72_10 : Slice9R s72 72 72 10 0 1296 := (link9R (link9R (link9R u72_10_0 u72_10_1) (link9R u72_10_2 (link9R u72_10_3 u72_10_4))) (link9R (link9R u72_10_5 (link9R u72_10_6 u72_10_7)) (link9R u72_10_8 (link9R u72_10_9 u72_10_10))))
private theorem u72_11_0 : Slice9R s72 72 72 11 0 19 := certify9R (by decide +kernel)
private theorem u72_11_1 : Slice9R s72 72 72 11 19 22 := certify9R (by decide +kernel)
private theorem u72_11_2 : Slice9R s72 72 72 11 22 25 := certify9R (by decide +kernel)
private theorem u72_11_3 : Slice9R s72 72 72 11 25 52 := certify9R (by decide +kernel)
private theorem u72_11_4 : Slice9R s72 72 72 11 52 55 := certify9R (by decide +kernel)
private theorem u72_11_5 : Slice9R s72 72 72 11 55 58 := certify9R (by decide +kernel)
private theorem u72_11_6 : Slice9R s72 72 72 11 58 86 := certify9R (by decide +kernel)
private theorem u72_11_7 : Slice9R s72 72 72 11 86 89 := certify9R (by decide +kernel)
private theorem u72_11_8 : Slice9R s72 72 72 11 89 92 := certify9R (by decide +kernel)
private theorem u72_11_9 : Slice9R s72 72 72 11 92 122 := certify9R (by decide +kernel)
private theorem u72_11_10 : Slice9R s72 72 72 11 122 125 := certify9R (by decide +kernel)
private theorem u72_11_11 : Slice9R s72 72 72 11 125 158 := certify9R (by decide +kernel)
private theorem u72_11_12 : Slice9R s72 72 72 11 158 507 := certify9R (by decide +kernel)
private theorem u72_11_13 : Slice9R s72 72 72 11 507 651 := certify9R (by decide +kernel)
private theorem u72_11_14 : Slice9R s72 72 72 11 651 1296 := certify9R (by decide +kernel)
private theorem run72_11 : Slice9R s72 72 72 11 0 1296 := (link9R (link9R (link9R u72_11_0 (link9R u72_11_1 u72_11_2)) (link9R (link9R u72_11_3 u72_11_4) (link9R u72_11_5 u72_11_6))) (link9R (link9R (link9R u72_11_7 u72_11_8) (link9R u72_11_9 u72_11_10)) (link9R (link9R u72_11_11 u72_11_12) (link9R u72_11_13 u72_11_14))))
private theorem u72_12_0 : Slice9R s72 72 72 12 0 16 := certify9R (by decide +kernel)
private theorem u72_12_1 : Slice9R s72 72 72 12 16 18 := certify9R (by decide +kernel)
private theorem u72_12_2 : Slice9R s72 72 72 12 18 20 := certify9R (by decide +kernel)
private theorem u72_12_3 : Slice9R s72 72 72 12 20 22 := certify9R (by decide +kernel)
private theorem u72_12_4 : Slice9R s72 72 72 12 22 24 := certify9R (by decide +kernel)
private theorem u72_12_5 : Slice9R s72 72 72 12 24 50 := certify9R (by decide +kernel)
private theorem u72_12_6 : Slice9R s72 72 72 12 50 52 := certify9R (by decide +kernel)
private theorem u72_12_7 : Slice9R s72 72 72 12 52 54 := certify9R (by decide +kernel)
private theorem u72_12_8 : Slice9R s72 72 72 12 54 56 := certify9R (by decide +kernel)
private theorem u72_12_9 : Slice9R s72 72 72 12 56 84 := certify9R (by decide +kernel)
private theorem u72_12_10 : Slice9R s72 72 72 12 84 87 := certify9R (by decide +kernel)
private theorem u72_12_11 : Slice9R s72 72 72 12 87 89 := certify9R (by decide +kernel)
private theorem u72_12_12 : Slice9R s72 72 72 12 89 120 := certify9R (by decide +kernel)
private theorem u72_12_13 : Slice9R s72 72 72 12 120 123 := certify9R (by decide +kernel)
private theorem u72_12_14 : Slice9R s72 72 72 12 123 155 := certify9R (by decide +kernel)
private theorem u72_12_15 : Slice9R s72 72 72 12 155 189 := certify9R (by decide +kernel)
private theorem u72_12_16 : Slice9R s72 72 72 12 189 435 := certify9R (by decide +kernel)
private theorem u72_12_17 : Slice9R s72 72 72 12 435 577 := certify9R (by decide +kernel)
private theorem u72_12_18 : Slice9R s72 72 72 12 577 757 := certify9R (by decide +kernel)
private theorem u72_12_19 : Slice9R s72 72 72 12 757 1296 := certify9R (by decide +kernel)
private theorem run72_12 : Slice9R s72 72 72 12 0 1296 := (link9R (link9R (link9R (link9R u72_12_0 u72_12_1) (link9R u72_12_2 (link9R u72_12_3 u72_12_4))) (link9R (link9R u72_12_5 u72_12_6) (link9R u72_12_7 (link9R u72_12_8 u72_12_9)))) (link9R (link9R (link9R u72_12_10 u72_12_11) (link9R u72_12_12 (link9R u72_12_13 u72_12_14))) (link9R (link9R u72_12_15 u72_12_16) (link9R u72_12_17 (link9R u72_12_18 u72_12_19)))))
private theorem u72_13_0 : Slice9R s72 72 72 13 0 15 := certify9R (by decide +kernel)
private theorem u72_13_1 : Slice9R s72 72 72 13 15 17 := certify9R (by decide +kernel)
private theorem u72_13_2 : Slice9R s72 72 72 13 17 19 := certify9R (by decide +kernel)
private theorem u72_13_3 : Slice9R s72 72 72 13 19 21 := certify9R (by decide +kernel)
private theorem u72_13_4 : Slice9R s72 72 72 13 21 48 := certify9R (by decide +kernel)
private theorem u72_13_5 : Slice9R s72 72 72 13 48 50 := certify9R (by decide +kernel)
private theorem u72_13_6 : Slice9R s72 72 72 13 50 52 := certify9R (by decide +kernel)
private theorem u72_13_7 : Slice9R s72 72 72 13 52 54 := certify9R (by decide +kernel)
private theorem u72_13_8 : Slice9R s72 72 72 13 54 83 := certify9R (by decide +kernel)
private theorem u72_13_9 : Slice9R s72 72 72 13 83 85 := certify9R (by decide +kernel)
private theorem u72_13_10 : Slice9R s72 72 72 13 85 87 := certify9R (by decide +kernel)
private theorem u72_13_11 : Slice9R s72 72 72 13 87 118 := certify9R (by decide +kernel)
private theorem u72_13_12 : Slice9R s72 72 72 13 118 120 := certify9R (by decide +kernel)
private theorem u72_13_13 : Slice9R s72 72 72 13 120 153 := certify9R (by decide +kernel)
private theorem u72_13_14 : Slice9R s72 72 72 13 153 188 := certify9R (by decide +kernel)
private theorem u72_13_15 : Slice9R s72 72 72 13 188 293 := certify9R (by decide +kernel)
private theorem u72_13_16 : Slice9R s72 72 72 13 293 434 := certify9R (by decide +kernel)
private theorem u72_13_17 : Slice9R s72 72 72 13 434 578 := certify9R (by decide +kernel)
private theorem u72_13_18 : Slice9R s72 72 72 13 578 1296 := certify9R (by decide +kernel)
private theorem run72_13 : Slice9R s72 72 72 13 0 1296 := (link9R (link9R (link9R (link9R u72_13_0 u72_13_1) (link9R u72_13_2 u72_13_3)) (link9R (link9R u72_13_4 u72_13_5) (link9R u72_13_6 (link9R u72_13_7 u72_13_8)))) (link9R (link9R (link9R u72_13_9 u72_13_10) (link9R u72_13_11 (link9R u72_13_12 u72_13_13))) (link9R (link9R u72_13_14 u72_13_15) (link9R u72_13_16 (link9R u72_13_17 u72_13_18)))))
private theorem u72_14_0 : Slice9R s72 72 72 14 0 12 := certify9R (by decide +kernel)
private theorem u72_14_1 : Slice9R s72 72 72 14 12 14 := certify9R (by decide +kernel)
private theorem u72_14_2 : Slice9R s72 72 72 14 14 16 := certify9R (by decide +kernel)
private theorem u72_14_3 : Slice9R s72 72 72 14 16 18 := certify9R (by decide +kernel)
private theorem u72_14_4 : Slice9R s72 72 72 14 18 20 := certify9R (by decide +kernel)
private theorem u72_14_5 : Slice9R s72 72 72 14 20 46 := certify9R (by decide +kernel)
private theorem u72_14_6 : Slice9R s72 72 72 14 46 48 := certify9R (by decide +kernel)
private theorem u72_14_7 : Slice9R s72 72 72 14 48 50 := certify9R (by decide +kernel)
private theorem u72_14_8 : Slice9R s72 72 72 14 50 52 := certify9R (by decide +kernel)
private theorem u72_14_9 : Slice9R s72 72 72 14 52 78 := certify9R (by decide +kernel)
private theorem u72_14_10 : Slice9R s72 72 72 14 78 83 := certify9R (by decide +kernel)
private theorem u72_14_11 : Slice9R s72 72 72 14 83 85 := certify9R (by decide +kernel)
private theorem u72_14_12 : Slice9R s72 72 72 14 85 114 := certify9R (by decide +kernel)
private theorem u72_14_13 : Slice9R s72 72 72 14 114 118 := certify9R (by decide +kernel)
private theorem u72_14_14 : Slice9R s72 72 72 14 118 120 := certify9R (by decide +kernel)
private theorem u72_14_15 : Slice9R s72 72 72 14 120 152 := certify9R (by decide +kernel)
private theorem u72_14_16 : Slice9R s72 72 72 14 152 154 := certify9R (by decide +kernel)
private theorem u72_14_17 : Slice9R s72 72 72 14 154 187 := certify9R (by decide +kernel)
private theorem u72_14_18 : Slice9R s72 72 72 14 187 222 := certify9R (by decide +kernel)
private theorem u72_14_19 : Slice9R s72 72 72 14 222 292 := certify9R (by decide +kernel)
private theorem u72_14_20 : Slice9R s72 72 72 14 292 363 := certify9R (by decide +kernel)
private theorem u72_14_21 : Slice9R s72 72 72 14 363 468 := certify9R (by decide +kernel)
private theorem u72_14_22 : Slice9R s72 72 72 14 468 1296 := certify9R (by decide +kernel)
private theorem run72_14 : Slice9R s72 72 72 14 0 1296 := (link9R (link9R (link9R (link9R u72_14_0 u72_14_1) (link9R u72_14_2 (link9R u72_14_3 u72_14_4))) (link9R (link9R u72_14_5 (link9R u72_14_6 u72_14_7)) (link9R u72_14_8 (link9R u72_14_9 u72_14_10)))) (link9R (link9R (link9R u72_14_11 (link9R u72_14_12 u72_14_13)) (link9R u72_14_14 (link9R u72_14_15 u72_14_16))) (link9R (link9R u72_14_17 (link9R u72_14_18 u72_14_19)) (link9R u72_14_20 (link9R u72_14_21 u72_14_22)))))
private theorem u72_15_0 : Slice9R s72 72 72 15 0 10 := certify9R (by decide +kernel)
private theorem u72_15_1 : Slice9R s72 72 72 15 10 12 := certify9R (by decide +kernel)
private theorem u72_15_2 : Slice9R s72 72 72 15 12 14 := certify9R (by decide +kernel)
private theorem u72_15_3 : Slice9R s72 72 72 15 14 16 := certify9R (by decide +kernel)
private theorem u72_15_4 : Slice9R s72 72 72 15 16 18 := certify9R (by decide +kernel)
private theorem u72_15_5 : Slice9R s72 72 72 15 18 44 := certify9R (by decide +kernel)
private theorem u72_15_6 : Slice9R s72 72 72 15 44 47 := certify9R (by decide +kernel)
private theorem u72_15_7 : Slice9R s72 72 72 15 47 49 := certify9R (by decide +kernel)
private theorem u72_15_8 : Slice9R s72 72 72 15 49 51 := certify9R (by decide +kernel)
private theorem u72_15_9 : Slice9R s72 72 72 15 51 79 := certify9R (by decide +kernel)
private theorem u72_15_10 : Slice9R s72 72 72 15 79 82 := certify9R (by decide +kernel)
private theorem u72_15_11 : Slice9R s72 72 72 15 82 84 := certify9R (by decide +kernel)
private theorem u72_15_12 : Slice9R s72 72 72 15 84 111 := certify9R (by decide +kernel)
private theorem u72_15_13 : Slice9R s72 72 72 15 111 117 := certify9R (by decide +kernel)
private theorem u72_15_14 : Slice9R s72 72 72 15 117 119 := certify9R (by decide +kernel)
private theorem u72_15_15 : Slice9R s72 72 72 15 119 150 := certify9R (by decide +kernel)
private theorem u72_15_16 : Slice9R s72 72 72 15 150 153 := certify9R (by decide +kernel)
private theorem u72_15_17 : Slice9R s72 72 72 15 153 186 := certify9R (by decide +kernel)
private theorem u72_15_18 : Slice9R s72 72 72 15 186 221 := certify9R (by decide +kernel)
private theorem u72_15_19 : Slice9R s72 72 72 15 221 290 := certify9R (by decide +kernel)
private theorem u72_15_20 : Slice9R s72 72 72 15 290 361 := certify9R (by decide +kernel)
private theorem u72_15_21 : Slice9R s72 72 72 15 361 469 := certify9R (by decide +kernel)
private theorem u72_15_22 : Slice9R s72 72 72 15 469 1296 := certify9R (by decide +kernel)
private theorem run72_15 : Slice9R s72 72 72 15 0 1296 := (link9R (link9R (link9R (link9R u72_15_0 u72_15_1) (link9R u72_15_2 (link9R u72_15_3 u72_15_4))) (link9R (link9R u72_15_5 (link9R u72_15_6 u72_15_7)) (link9R u72_15_8 (link9R u72_15_9 u72_15_10)))) (link9R (link9R (link9R u72_15_11 (link9R u72_15_12 u72_15_13)) (link9R u72_15_14 (link9R u72_15_15 u72_15_16))) (link9R (link9R u72_15_17 (link9R u72_15_18 u72_15_19)) (link9R u72_15_20 (link9R u72_15_21 u72_15_22)))))
private theorem u72_16_0 : Slice9R s72 72 72 16 0 9 := certify9R (by decide +kernel)
private theorem u72_16_1 : Slice9R s72 72 72 16 9 11 := certify9R (by decide +kernel)
private theorem u72_16_2 : Slice9R s72 72 72 16 11 13 := certify9R (by decide +kernel)
private theorem u72_16_3 : Slice9R s72 72 72 16 13 15 := certify9R (by decide +kernel)
private theorem u72_16_4 : Slice9R s72 72 72 16 15 39 := certify9R (by decide +kernel)
private theorem u72_16_5 : Slice9R s72 72 72 16 39 45 := certify9R (by decide +kernel)
private theorem u72_16_6 : Slice9R s72 72 72 16 45 47 := certify9R (by decide +kernel)
private theorem u72_16_7 : Slice9R s72 72 72 16 47 49 := certify9R (by decide +kernel)
private theorem u72_16_8 : Slice9R s72 72 72 16 49 79 := certify9R (by decide +kernel)
private theorem u72_16_9 : Slice9R s72 72 72 16 79 82 := certify9R (by decide +kernel)
private theorem u72_16_10 : Slice9R s72 72 72 16 82 84 := certify9R (by decide +kernel)
private theorem u72_16_11 : Slice9R s72 72 72 16 84 114 := certify9R (by decide +kernel)
private theorem u72_16_12 : Slice9R s72 72 72 16 114 117 := certify9R (by decide +kernel)
private theorem u72_16_13 : Slice9R s72 72 72 16 117 148 := certify9R (by decide +kernel)
private theorem u72_16_14 : Slice9R s72 72 72 16 148 152 := certify9R (by decide +kernel)
private theorem u72_16_15 : Slice9R s72 72 72 16 152 186 := certify9R (by decide +kernel)
private theorem u72_16_16 : Slice9R s72 72 72 16 186 253 := certify9R (by decide +kernel)
private theorem u72_16_17 : Slice9R s72 72 72 16 253 292 := certify9R (by decide +kernel)
private theorem u72_16_18 : Slice9R s72 72 72 16 292 397 := certify9R (by decide +kernel)
private theorem u72_16_19 : Slice9R s72 72 72 16 397 1296 := certify9R (by decide +kernel)
private theorem run72_16 : Slice9R s72 72 72 16 0 1296 := (link9R (link9R (link9R (link9R u72_16_0 u72_16_1) (link9R u72_16_2 (link9R u72_16_3 u72_16_4))) (link9R (link9R u72_16_5 u72_16_6) (link9R u72_16_7 (link9R u72_16_8 u72_16_9)))) (link9R (link9R (link9R u72_16_10 u72_16_11) (link9R u72_16_12 (link9R u72_16_13 u72_16_14))) (link9R (link9R u72_16_15 u72_16_16) (link9R u72_16_17 (link9R u72_16_18 u72_16_19)))))
private theorem u72_17_0 : Slice9R s72 72 72 17 0 8 := certify9R (by decide +kernel)
private theorem u72_17_1 : Slice9R s72 72 72 17 8 10 := certify9R (by decide +kernel)
private theorem u72_17_2 : Slice9R s72 72 72 17 10 12 := certify9R (by decide +kernel)
private theorem u72_17_3 : Slice9R s72 72 72 17 12 14 := certify9R (by decide +kernel)
private theorem u72_17_4 : Slice9R s72 72 72 17 14 42 := certify9R (by decide +kernel)
private theorem u72_17_5 : Slice9R s72 72 72 17 42 45 := certify9R (by decide +kernel)
private theorem u72_17_6 : Slice9R s72 72 72 17 45 47 := certify9R (by decide +kernel)
private theorem u72_17_7 : Slice9R s72 72 72 17 47 75 := certify9R (by decide +kernel)
private theorem u72_17_8 : Slice9R s72 72 72 17 75 80 := certify9R (by decide +kernel)
private theorem u72_17_9 : Slice9R s72 72 72 17 80 82 := certify9R (by decide +kernel)
private theorem u72_17_10 : Slice9R s72 72 72 17 82 111 := certify9R (by decide +kernel)
private theorem u72_17_11 : Slice9R s72 72 72 17 111 116 := certify9R (by decide +kernel)
private theorem u72_17_12 : Slice9R s72 72 72 17 116 148 := certify9R (by decide +kernel)
private theorem u72_17_13 : Slice9R s72 72 72 17 148 181 := certify9R (by decide +kernel)
private theorem u72_17_14 : Slice9R s72 72 72 17 181 220 := certify9R (by decide +kernel)
private theorem u72_17_15 : Slice9R s72 72 72 17 220 291 := certify9R (by decide +kernel)
private theorem u72_17_16 : Slice9R s72 72 72 17 291 398 := certify9R (by decide +kernel)
private theorem u72_17_17 : Slice9R s72 72 72 17 398 1296 := certify9R (by decide +kernel)
private theorem run72_17 : Slice9R s72 72 72 17 0 1296 := (link9R (link9R (link9R (link9R u72_17_0 u72_17_1) (link9R u72_17_2 u72_17_3)) (link9R (link9R u72_17_4 u72_17_5) (link9R u72_17_6 (link9R u72_17_7 u72_17_8)))) (link9R (link9R (link9R u72_17_9 u72_17_10) (link9R u72_17_11 u72_17_12)) (link9R (link9R u72_17_13 u72_17_14) (link9R u72_17_15 (link9R u72_17_16 u72_17_17)))))
private theorem u72_18_0 : Slice9R s72 72 72 18 0 8 := certify9R (by decide +kernel)
private theorem u72_18_1 : Slice9R s72 72 72 18 8 10 := certify9R (by decide +kernel)
private theorem u72_18_2 : Slice9R s72 72 72 18 10 12 := certify9R (by decide +kernel)
private theorem u72_18_3 : Slice9R s72 72 72 18 12 38 := certify9R (by decide +kernel)
private theorem u72_18_4 : Slice9R s72 72 72 18 38 44 := certify9R (by decide +kernel)
private theorem u72_18_5 : Slice9R s72 72 72 18 44 46 := certify9R (by decide +kernel)
private theorem u72_18_6 : Slice9R s72 72 72 18 46 48 := certify9R (by decide +kernel)
private theorem u72_18_7 : Slice9R s72 72 72 18 48 78 := certify9R (by decide +kernel)
private theorem u72_18_8 : Slice9R s72 72 72 18 78 81 := certify9R (by decide +kernel)
private theorem u72_18_9 : Slice9R s72 72 72 18 81 111 := certify9R (by decide +kernel)
private theorem u72_18_10 : Slice9R s72 72 72 18 111 115 := certify9R (by decide +kernel)
private theorem u72_18_11 : Slice9R s72 72 72 18 115 148 := certify9R (by decide +kernel)
private theorem u72_18_12 : Slice9R s72 72 72 18 148 183 := certify9R (by decide +kernel)
private theorem u72_18_13 : Slice9R s72 72 72 18 183 254 := certify9R (by decide +kernel)
private theorem u72_18_14 : Slice9R s72 72 72 18 254 361 := certify9R (by decide +kernel)
private theorem u72_18_15 : Slice9R s72 72 72 18 361 1296 := certify9R (by decide +kernel)
private theorem run72_18 : Slice9R s72 72 72 18 0 1296 := (link9R (link9R (link9R (link9R u72_18_0 u72_18_1) (link9R u72_18_2 u72_18_3)) (link9R (link9R u72_18_4 u72_18_5) (link9R u72_18_6 u72_18_7))) (link9R (link9R (link9R u72_18_8 u72_18_9) (link9R u72_18_10 u72_18_11)) (link9R (link9R u72_18_12 u72_18_13) (link9R u72_18_14 u72_18_15))))
private theorem u72_19_0 : Slice9R s72 72 72 19 0 8 := certify9R (by decide +kernel)
private theorem u72_19_1 : Slice9R s72 72 72 19 8 10 := certify9R (by decide +kernel)
private theorem u72_19_2 : Slice9R s72 72 72 19 10 12 := certify9R (by decide +kernel)
private theorem u72_19_3 : Slice9R s72 72 72 19 12 42 := certify9R (by decide +kernel)
private theorem u72_19_4 : Slice9R s72 72 72 19 42 45 := certify9R (by decide +kernel)
private theorem u72_19_5 : Slice9R s72 72 72 19 45 47 := certify9R (by decide +kernel)
private theorem u72_19_6 : Slice9R s72 72 72 19 47 77 := certify9R (by decide +kernel)
private theorem u72_19_7 : Slice9R s72 72 72 19 77 80 := certify9R (by decide +kernel)
private theorem u72_19_8 : Slice9R s72 72 72 19 80 111 := certify9R (by decide +kernel)
private theorem u72_19_9 : Slice9R s72 72 72 19 111 115 := certify9R (by decide +kernel)
private theorem u72_19_10 : Slice9R s72 72 72 19 115 149 := certify9R (by decide +kernel)
private theorem u72_19_11 : Slice9R s72 72 72 19 149 219 := certify9R (by decide +kernel)
private theorem u72_19_12 : Slice9R s72 72 72 19 219 326 := certify9R (by decide +kernel)
private theorem u72_19_13 : Slice9R s72 72 72 19 326 1296 := certify9R (by decide +kernel)
private theorem run72_19 : Slice9R s72 72 72 19 0 1296 := (link9R (link9R (link9R u72_19_0 (link9R u72_19_1 u72_19_2)) (link9R (link9R u72_19_3 u72_19_4) (link9R u72_19_5 u72_19_6))) (link9R (link9R u72_19_7 (link9R u72_19_8 u72_19_9)) (link9R (link9R u72_19_10 u72_19_11) (link9R u72_19_12 u72_19_13))))
private theorem u72_20_0 : Slice9R s72 72 72 20 0 7 := certify9R (by decide +kernel)
private theorem u72_20_1 : Slice9R s72 72 72 20 7 9 := certify9R (by decide +kernel)
private theorem u72_20_2 : Slice9R s72 72 72 20 9 11 := certify9R (by decide +kernel)
private theorem u72_20_3 : Slice9R s72 72 72 20 11 41 := certify9R (by decide +kernel)
private theorem u72_20_4 : Slice9R s72 72 72 20 41 44 := certify9R (by decide +kernel)
private theorem u72_20_5 : Slice9R s72 72 72 20 44 46 := certify9R (by decide +kernel)
private theorem u72_20_6 : Slice9R s72 72 72 20 46 77 := certify9R (by decide +kernel)
private theorem u72_20_7 : Slice9R s72 72 72 20 77 80 := certify9R (by decide +kernel)
private theorem u72_20_8 : Slice9R s72 72 72 20 80 113 := certify9R (by decide +kernel)
private theorem u72_20_9 : Slice9R s72 72 72 20 113 148 := certify9R (by decide +kernel)
private theorem u72_20_10 : Slice9R s72 72 72 20 148 253 := certify9R (by decide +kernel)
private theorem u72_20_11 : Slice9R s72 72 72 20 253 1296 := certify9R (by decide +kernel)
private theorem run72_20 : Slice9R s72 72 72 20 0 1296 := (link9R (link9R (link9R u72_20_0 (link9R u72_20_1 u72_20_2)) (link9R u72_20_3 (link9R u72_20_4 u72_20_5))) (link9R (link9R u72_20_6 (link9R u72_20_7 u72_20_8)) (link9R u72_20_9 (link9R u72_20_10 u72_20_11))))
private theorem u72_21_0 : Slice9R s72 72 72 21 0 7 := certify9R (by decide +kernel)
private theorem u72_21_1 : Slice9R s72 72 72 21 7 9 := certify9R (by decide +kernel)
private theorem u72_21_2 : Slice9R s72 72 72 21 9 38 := certify9R (by decide +kernel)
private theorem u72_21_3 : Slice9R s72 72 72 21 38 43 := certify9R (by decide +kernel)
private theorem u72_21_4 : Slice9R s72 72 72 21 43 45 := certify9R (by decide +kernel)
private theorem u72_21_5 : Slice9R s72 72 72 21 45 77 := certify9R (by decide +kernel)
private theorem u72_21_6 : Slice9R s72 72 72 21 77 110 := certify9R (by decide +kernel)
private theorem u72_21_7 : Slice9R s72 72 72 21 110 147 := certify9R (by decide +kernel)
private theorem u72_21_8 : Slice9R s72 72 72 21 147 254 := certify9R (by decide +kernel)
private theorem u72_21_9 : Slice9R s72 72 72 21 254 1296 := certify9R (by decide +kernel)
private theorem run72_21 : Slice9R s72 72 72 21 0 1296 := (link9R (link9R (link9R u72_21_0 u72_21_1) (link9R u72_21_2 (link9R u72_21_3 u72_21_4))) (link9R (link9R u72_21_5 u72_21_6) (link9R u72_21_7 (link9R u72_21_8 u72_21_9))))
private theorem u72_22_0 : Slice9R s72 72 72 22 0 7 := certify9R (by decide +kernel)
private theorem u72_22_1 : Slice9R s72 72 72 22 7 9 := certify9R (by decide +kernel)
private theorem u72_22_2 : Slice9R s72 72 72 22 9 38 := certify9R (by decide +kernel)
private theorem u72_22_3 : Slice9R s72 72 72 22 38 43 := certify9R (by decide +kernel)
private theorem u72_22_4 : Slice9R s72 72 72 22 43 75 := certify9R (by decide +kernel)
private theorem u72_22_5 : Slice9R s72 72 72 22 75 110 := certify9R (by decide +kernel)
private theorem u72_22_6 : Slice9R s72 72 72 22 110 182 := certify9R (by decide +kernel)
private theorem u72_22_7 : Slice9R s72 72 72 22 182 1296 := certify9R (by decide +kernel)
private theorem run72_22 : Slice9R s72 72 72 22 0 1296 := (link9R (link9R (link9R u72_22_0 u72_22_1) (link9R u72_22_2 u72_22_3)) (link9R (link9R u72_22_4 u72_22_5) (link9R u72_22_6 u72_22_7)))
private theorem u72_23_0 : Slice9R s72 72 72 23 0 7 := certify9R (by decide +kernel)
private theorem u72_23_1 : Slice9R s72 72 72 23 7 9 := certify9R (by decide +kernel)
private theorem u72_23_2 : Slice9R s72 72 72 23 9 41 := certify9R (by decide +kernel)
private theorem u72_23_3 : Slice9R s72 72 72 23 41 74 := certify9R (by decide +kernel)
private theorem u72_23_4 : Slice9R s72 72 72 23 74 111 := certify9R (by decide +kernel)
private theorem u72_23_5 : Slice9R s72 72 72 23 111 1296 := certify9R (by decide +kernel)
private theorem run72_23 : Slice9R s72 72 72 23 0 1296 := (link9R (link9R u72_23_0 (link9R u72_23_1 u72_23_2)) (link9R u72_23_3 (link9R u72_23_4 u72_23_5)))
private theorem u72_24_0 : Slice9R s72 72 72 24 0 7 := certify9R (by decide +kernel)
private theorem u72_24_1 : Slice9R s72 72 72 24 7 39 := certify9R (by decide +kernel)
private theorem u72_24_2 : Slice9R s72 72 72 24 39 74 := certify9R (by decide +kernel)
private theorem u72_24_3 : Slice9R s72 72 72 24 74 216 := certify9R (by decide +kernel)
private theorem u72_24_4 : Slice9R s72 72 72 24 216 1296 := certify9R (by decide +kernel)
private theorem run72_24 : Slice9R s72 72 72 24 0 1296 := (link9R (link9R u72_24_0 u72_24_1) (link9R u72_24_2 (link9R u72_24_3 u72_24_4)))
private theorem u72_25_0 : Slice9R s72 72 72 25 0 6 := certify9R (by decide +kernel)
private theorem u72_25_1 : Slice9R s72 72 72 25 6 40 := certify9R (by decide +kernel)
private theorem u72_25_2 : Slice9R s72 72 72 25 40 110 := certify9R (by decide +kernel)
private theorem u72_25_3 : Slice9R s72 72 72 25 110 1296 := certify9R (by decide +kernel)
private theorem run72_25 : Slice9R s72 72 72 25 0 1296 := (link9R (link9R u72_25_0 u72_25_1) (link9R u72_25_2 u72_25_3))
private theorem u72_26_0 : Slice9R s72 72 72 26 0 6 := certify9R (by decide +kernel)
private theorem u72_26_1 : Slice9R s72 72 72 26 6 74 := certify9R (by decide +kernel)
private theorem u72_26_2 : Slice9R s72 72 72 26 74 1296 := certify9R (by decide +kernel)
private theorem run72_26 : Slice9R s72 72 72 26 0 1296 := (link9R u72_26_0 (link9R u72_26_1 u72_26_2))
private theorem u72_27_0 : Slice9R s72 72 72 27 0 39 := certify9R (by decide +kernel)
private theorem u72_27_1 : Slice9R s72 72 72 27 39 1296 := certify9R (by decide +kernel)
private theorem run72_27 : Slice9R s72 72 72 27 0 1296 := (link9R u72_27_0 u72_27_1)
private theorem u72_28_0 : Slice9R s72 72 72 28 0 1296 := certify9R (by decide +kernel)
private theorem run72_28 : Slice9R s72 72 72 28 0 1296 := u72_28_0
private theorem u72_29_0 : Slice9R s72 72 72 29 0 1296 := certify9R (by decide +kernel)
private theorem run72_29 : Slice9R s72 72 72 29 0 1296 := u72_29_0
private theorem u72_30_0 : Slice9R s72 72 72 30 0 1296 := certify9R (by decide +kernel)
private theorem run72_30 : Slice9R s72 72 72 30 0 1296 := u72_30_0
private theorem u72_31_0 : Slice9R s72 72 72 31 0 1296 := certify9R (by decide +kernel)
private theorem run72_31 : Slice9R s72 72 72 31 0 1296 := u72_31_0
private theorem u72_32_0 : Slice9R s72 72 72 32 0 1296 := certify9R (by decide +kernel)
private theorem run72_32 : Slice9R s72 72 72 32 0 1296 := u72_32_0
theorem full72 : Full9R s72 72 72 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run72_7
  by_cases e8 : q = 8
  · subst q; exact run72_8
  by_cases e9 : q = 9
  · subst q; exact run72_9
  by_cases e10 : q = 10
  · subst q; exact run72_10
  by_cases e11 : q = 11
  · subst q; exact run72_11
  by_cases e12 : q = 12
  · subst q; exact run72_12
  by_cases e13 : q = 13
  · subst q; exact run72_13
  by_cases e14 : q = 14
  · subst q; exact run72_14
  by_cases e15 : q = 15
  · subst q; exact run72_15
  by_cases e16 : q = 16
  · subst q; exact run72_16
  by_cases e17 : q = 17
  · subst q; exact run72_17
  by_cases e18 : q = 18
  · subst q; exact run72_18
  by_cases e19 : q = 19
  · subst q; exact run72_19
  by_cases e20 : q = 20
  · subst q; exact run72_20
  by_cases e21 : q = 21
  · subst q; exact run72_21
  by_cases e22 : q = 22
  · subst q; exact run72_22
  by_cases e23 : q = 23
  · subst q; exact run72_23
  by_cases e24 : q = 24
  · subst q; exact run72_24
  by_cases e25 : q = 25
  · subst q; exact run72_25
  by_cases e26 : q = 26
  · subst q; exact run72_26
  by_cases e27 : q = 27
  · subst q; exact run72_27
  by_cases e28 : q = 28
  · subst q; exact run72_28
  by_cases e29 : q = 29
  · subst q; exact run72_29
  by_cases e30 : q = 30
  · subst q; exact run72_30
  by_cases e31 : q = 31
  · subst q; exact run72_31
  by_cases e32 : q = 32
  · subst q; exact run72_32
  omega
end E612.Odd.Keel.Low
