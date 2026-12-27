import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s71 : Stream := keelInput% 71 71 ".lake/keel/71-71.bin"
theorem grid71 : grid 71 = true := by decide +kernel
theorem page71 : pages s71 71 71 = true := by decide +kernel
theorem cap71 : SharpR s71 71 71 := by unfold SharpR; decide +kernel
private theorem u71_7_0 : Slice9R s71 71 71 7 0 1296 := certify9R (by decide +kernel)
private theorem run71_7 : Slice9R s71 71 71 7 0 1296 := u71_7_0
private theorem u71_8_0 : Slice9R s71 71 71 8 0 1296 := certify9R (by decide +kernel)
private theorem run71_8 : Slice9R s71 71 71 8 0 1296 := u71_8_0
private theorem u71_9_0 : Slice9R s71 71 71 9 0 31 := certify9R (by decide +kernel)
private theorem u71_9_1 : Slice9R s71 71 71 9 31 95 := certify9R (by decide +kernel)
private theorem u71_9_2 : Slice9R s71 71 71 9 95 1080 := certify9R (by decide +kernel)
private theorem u71_9_3 : Slice9R s71 71 71 9 1080 1296 := certify9R (by decide +kernel)
private theorem run71_9 : Slice9R s71 71 71 9 0 1296 := (link9R (link9R u71_9_0 u71_9_1) (link9R u71_9_2 u71_9_3))
private theorem u71_10_0 : Slice9R s71 71 71 10 0 23 := certify9R (by decide +kernel)
private theorem u71_10_1 : Slice9R s71 71 71 10 23 27 := certify9R (by decide +kernel)
private theorem u71_10_2 : Slice9R s71 71 71 10 27 55 := certify9R (by decide +kernel)
private theorem u71_10_3 : Slice9R s71 71 71 10 55 59 := certify9R (by decide +kernel)
private theorem u71_10_4 : Slice9R s71 71 71 10 59 89 := certify9R (by decide +kernel)
private theorem u71_10_5 : Slice9R s71 71 71 10 89 93 := certify9R (by decide +kernel)
private theorem u71_10_6 : Slice9R s71 71 71 10 93 126 := certify9R (by decide +kernel)
private theorem u71_10_7 : Slice9R s71 71 71 10 126 161 := certify9R (by decide +kernel)
private theorem u71_10_8 : Slice9R s71 71 71 10 161 721 := certify9R (by decide +kernel)
private theorem u71_10_9 : Slice9R s71 71 71 10 721 1044 := certify9R (by decide +kernel)
private theorem u71_10_10 : Slice9R s71 71 71 10 1044 1296 := certify9R (by decide +kernel)
private theorem run71_10 : Slice9R s71 71 71 10 0 1296 := (link9R (link9R (link9R u71_10_0 u71_10_1) (link9R u71_10_2 (link9R u71_10_3 u71_10_4))) (link9R (link9R u71_10_5 (link9R u71_10_6 u71_10_7)) (link9R u71_10_8 (link9R u71_10_9 u71_10_10))))
private theorem u71_11_0 : Slice9R s71 71 71 11 0 19 := certify9R (by decide +kernel)
private theorem u71_11_1 : Slice9R s71 71 71 11 19 22 := certify9R (by decide +kernel)
private theorem u71_11_2 : Slice9R s71 71 71 11 22 25 := certify9R (by decide +kernel)
private theorem u71_11_3 : Slice9R s71 71 71 11 25 52 := certify9R (by decide +kernel)
private theorem u71_11_4 : Slice9R s71 71 71 11 52 55 := certify9R (by decide +kernel)
private theorem u71_11_5 : Slice9R s71 71 71 11 55 58 := certify9R (by decide +kernel)
private theorem u71_11_6 : Slice9R s71 71 71 11 58 86 := certify9R (by decide +kernel)
private theorem u71_11_7 : Slice9R s71 71 71 11 86 89 := certify9R (by decide +kernel)
private theorem u71_11_8 : Slice9R s71 71 71 11 89 92 := certify9R (by decide +kernel)
private theorem u71_11_9 : Slice9R s71 71 71 11 92 122 := certify9R (by decide +kernel)
private theorem u71_11_10 : Slice9R s71 71 71 11 122 125 := certify9R (by decide +kernel)
private theorem u71_11_11 : Slice9R s71 71 71 11 125 158 := certify9R (by decide +kernel)
private theorem u71_11_12 : Slice9R s71 71 71 11 158 508 := certify9R (by decide +kernel)
private theorem u71_11_13 : Slice9R s71 71 71 11 508 651 := certify9R (by decide +kernel)
private theorem u71_11_14 : Slice9R s71 71 71 11 651 1296 := certify9R (by decide +kernel)
private theorem run71_11 : Slice9R s71 71 71 11 0 1296 := (link9R (link9R (link9R u71_11_0 (link9R u71_11_1 u71_11_2)) (link9R (link9R u71_11_3 u71_11_4) (link9R u71_11_5 u71_11_6))) (link9R (link9R (link9R u71_11_7 u71_11_8) (link9R u71_11_9 u71_11_10)) (link9R (link9R u71_11_11 u71_11_12) (link9R u71_11_13 u71_11_14))))
private theorem u71_12_0 : Slice9R s71 71 71 12 0 16 := certify9R (by decide +kernel)
private theorem u71_12_1 : Slice9R s71 71 71 12 16 18 := certify9R (by decide +kernel)
private theorem u71_12_2 : Slice9R s71 71 71 12 18 20 := certify9R (by decide +kernel)
private theorem u71_12_3 : Slice9R s71 71 71 12 20 22 := certify9R (by decide +kernel)
private theorem u71_12_4 : Slice9R s71 71 71 12 22 24 := certify9R (by decide +kernel)
private theorem u71_12_5 : Slice9R s71 71 71 12 24 51 := certify9R (by decide +kernel)
private theorem u71_12_6 : Slice9R s71 71 71 12 51 53 := certify9R (by decide +kernel)
private theorem u71_12_7 : Slice9R s71 71 71 12 53 55 := certify9R (by decide +kernel)
private theorem u71_12_8 : Slice9R s71 71 71 12 55 57 := certify9R (by decide +kernel)
private theorem u71_12_9 : Slice9R s71 71 71 12 57 86 := certify9R (by decide +kernel)
private theorem u71_12_10 : Slice9R s71 71 71 12 86 88 := certify9R (by decide +kernel)
private theorem u71_12_11 : Slice9R s71 71 71 12 88 90 := certify9R (by decide +kernel)
private theorem u71_12_12 : Slice9R s71 71 71 12 90 121 := certify9R (by decide +kernel)
private theorem u71_12_13 : Slice9R s71 71 71 12 121 124 := certify9R (by decide +kernel)
private theorem u71_12_14 : Slice9R s71 71 71 12 124 156 := certify9R (by decide +kernel)
private theorem u71_12_15 : Slice9R s71 71 71 12 156 190 := certify9R (by decide +kernel)
private theorem u71_12_16 : Slice9R s71 71 71 12 190 471 := certify9R (by decide +kernel)
private theorem u71_12_17 : Slice9R s71 71 71 12 471 579 := certify9R (by decide +kernel)
private theorem u71_12_18 : Slice9R s71 71 71 12 579 1296 := certify9R (by decide +kernel)
private theorem run71_12 : Slice9R s71 71 71 12 0 1296 := (link9R (link9R (link9R (link9R u71_12_0 u71_12_1) (link9R u71_12_2 u71_12_3)) (link9R (link9R u71_12_4 u71_12_5) (link9R u71_12_6 (link9R u71_12_7 u71_12_8)))) (link9R (link9R (link9R u71_12_9 u71_12_10) (link9R u71_12_11 (link9R u71_12_12 u71_12_13))) (link9R (link9R u71_12_14 u71_12_15) (link9R u71_12_16 (link9R u71_12_17 u71_12_18)))))
private theorem u71_13_0 : Slice9R s71 71 71 13 0 15 := certify9R (by decide +kernel)
private theorem u71_13_1 : Slice9R s71 71 71 13 15 17 := certify9R (by decide +kernel)
private theorem u71_13_2 : Slice9R s71 71 71 13 17 19 := certify9R (by decide +kernel)
private theorem u71_13_3 : Slice9R s71 71 71 13 19 21 := certify9R (by decide +kernel)
private theorem u71_13_4 : Slice9R s71 71 71 13 21 48 := certify9R (by decide +kernel)
private theorem u71_13_5 : Slice9R s71 71 71 13 48 50 := certify9R (by decide +kernel)
private theorem u71_13_6 : Slice9R s71 71 71 13 50 52 := certify9R (by decide +kernel)
private theorem u71_13_7 : Slice9R s71 71 71 13 52 54 := certify9R (by decide +kernel)
private theorem u71_13_8 : Slice9R s71 71 71 13 54 83 := certify9R (by decide +kernel)
private theorem u71_13_9 : Slice9R s71 71 71 13 83 85 := certify9R (by decide +kernel)
private theorem u71_13_10 : Slice9R s71 71 71 13 85 87 := certify9R (by decide +kernel)
private theorem u71_13_11 : Slice9R s71 71 71 13 87 118 := certify9R (by decide +kernel)
private theorem u71_13_12 : Slice9R s71 71 71 13 118 120 := certify9R (by decide +kernel)
private theorem u71_13_13 : Slice9R s71 71 71 13 120 153 := certify9R (by decide +kernel)
private theorem u71_13_14 : Slice9R s71 71 71 13 153 188 := certify9R (by decide +kernel)
private theorem u71_13_15 : Slice9R s71 71 71 13 188 293 := certify9R (by decide +kernel)
private theorem u71_13_16 : Slice9R s71 71 71 13 293 434 := certify9R (by decide +kernel)
private theorem u71_13_17 : Slice9R s71 71 71 13 434 578 := certify9R (by decide +kernel)
private theorem u71_13_18 : Slice9R s71 71 71 13 578 1296 := certify9R (by decide +kernel)
private theorem run71_13 : Slice9R s71 71 71 13 0 1296 := (link9R (link9R (link9R (link9R u71_13_0 u71_13_1) (link9R u71_13_2 u71_13_3)) (link9R (link9R u71_13_4 u71_13_5) (link9R u71_13_6 (link9R u71_13_7 u71_13_8)))) (link9R (link9R (link9R u71_13_9 u71_13_10) (link9R u71_13_11 (link9R u71_13_12 u71_13_13))) (link9R (link9R u71_13_14 u71_13_15) (link9R u71_13_16 (link9R u71_13_17 u71_13_18)))))
private theorem u71_14_0 : Slice9R s71 71 71 14 0 12 := certify9R (by decide +kernel)
private theorem u71_14_1 : Slice9R s71 71 71 14 12 14 := certify9R (by decide +kernel)
private theorem u71_14_2 : Slice9R s71 71 71 14 14 16 := certify9R (by decide +kernel)
private theorem u71_14_3 : Slice9R s71 71 71 14 16 18 := certify9R (by decide +kernel)
private theorem u71_14_4 : Slice9R s71 71 71 14 18 20 := certify9R (by decide +kernel)
private theorem u71_14_5 : Slice9R s71 71 71 14 20 46 := certify9R (by decide +kernel)
private theorem u71_14_6 : Slice9R s71 71 71 14 46 48 := certify9R (by decide +kernel)
private theorem u71_14_7 : Slice9R s71 71 71 14 48 50 := certify9R (by decide +kernel)
private theorem u71_14_8 : Slice9R s71 71 71 14 50 52 := certify9R (by decide +kernel)
private theorem u71_14_9 : Slice9R s71 71 71 14 52 78 := certify9R (by decide +kernel)
private theorem u71_14_10 : Slice9R s71 71 71 14 78 83 := certify9R (by decide +kernel)
private theorem u71_14_11 : Slice9R s71 71 71 14 83 85 := certify9R (by decide +kernel)
private theorem u71_14_12 : Slice9R s71 71 71 14 85 114 := certify9R (by decide +kernel)
private theorem u71_14_13 : Slice9R s71 71 71 14 114 118 := certify9R (by decide +kernel)
private theorem u71_14_14 : Slice9R s71 71 71 14 118 120 := certify9R (by decide +kernel)
private theorem u71_14_15 : Slice9R s71 71 71 14 120 152 := certify9R (by decide +kernel)
private theorem u71_14_16 : Slice9R s71 71 71 14 152 154 := certify9R (by decide +kernel)
private theorem u71_14_17 : Slice9R s71 71 71 14 154 187 := certify9R (by decide +kernel)
private theorem u71_14_18 : Slice9R s71 71 71 14 187 222 := certify9R (by decide +kernel)
private theorem u71_14_19 : Slice9R s71 71 71 14 222 292 := certify9R (by decide +kernel)
private theorem u71_14_20 : Slice9R s71 71 71 14 292 363 := certify9R (by decide +kernel)
private theorem u71_14_21 : Slice9R s71 71 71 14 363 468 := certify9R (by decide +kernel)
private theorem u71_14_22 : Slice9R s71 71 71 14 468 1296 := certify9R (by decide +kernel)
private theorem run71_14 : Slice9R s71 71 71 14 0 1296 := (link9R (link9R (link9R (link9R u71_14_0 u71_14_1) (link9R u71_14_2 (link9R u71_14_3 u71_14_4))) (link9R (link9R u71_14_5 (link9R u71_14_6 u71_14_7)) (link9R u71_14_8 (link9R u71_14_9 u71_14_10)))) (link9R (link9R (link9R u71_14_11 (link9R u71_14_12 u71_14_13)) (link9R u71_14_14 (link9R u71_14_15 u71_14_16))) (link9R (link9R u71_14_17 (link9R u71_14_18 u71_14_19)) (link9R u71_14_20 (link9R u71_14_21 u71_14_22)))))
private theorem u71_15_0 : Slice9R s71 71 71 15 0 10 := certify9R (by decide +kernel)
private theorem u71_15_1 : Slice9R s71 71 71 15 10 12 := certify9R (by decide +kernel)
private theorem u71_15_2 : Slice9R s71 71 71 15 12 14 := certify9R (by decide +kernel)
private theorem u71_15_3 : Slice9R s71 71 71 15 14 16 := certify9R (by decide +kernel)
private theorem u71_15_4 : Slice9R s71 71 71 15 16 18 := certify9R (by decide +kernel)
private theorem u71_15_5 : Slice9R s71 71 71 15 18 44 := certify9R (by decide +kernel)
private theorem u71_15_6 : Slice9R s71 71 71 15 44 47 := certify9R (by decide +kernel)
private theorem u71_15_7 : Slice9R s71 71 71 15 47 49 := certify9R (by decide +kernel)
private theorem u71_15_8 : Slice9R s71 71 71 15 49 51 := certify9R (by decide +kernel)
private theorem u71_15_9 : Slice9R s71 71 71 15 51 80 := certify9R (by decide +kernel)
private theorem u71_15_10 : Slice9R s71 71 71 15 80 82 := certify9R (by decide +kernel)
private theorem u71_15_11 : Slice9R s71 71 71 15 82 84 := certify9R (by decide +kernel)
private theorem u71_15_12 : Slice9R s71 71 71 15 84 112 := certify9R (by decide +kernel)
private theorem u71_15_13 : Slice9R s71 71 71 15 112 117 := certify9R (by decide +kernel)
private theorem u71_15_14 : Slice9R s71 71 71 15 117 119 := certify9R (by decide +kernel)
private theorem u71_15_15 : Slice9R s71 71 71 15 119 151 := certify9R (by decide +kernel)
private theorem u71_15_16 : Slice9R s71 71 71 15 151 182 := certify9R (by decide +kernel)
private theorem u71_15_17 : Slice9R s71 71 71 15 182 218 := certify9R (by decide +kernel)
private theorem u71_15_18 : Slice9R s71 71 71 15 218 257 := certify9R (by decide +kernel)
private theorem u71_15_19 : Slice9R s71 71 71 15 257 327 := certify9R (by decide +kernel)
private theorem u71_15_20 : Slice9R s71 71 71 15 327 399 := certify9R (by decide +kernel)
private theorem u71_15_21 : Slice9R s71 71 71 15 399 1296 := certify9R (by decide +kernel)
private theorem run71_15 : Slice9R s71 71 71 15 0 1296 := (link9R (link9R (link9R (link9R u71_15_0 u71_15_1) (link9R u71_15_2 (link9R u71_15_3 u71_15_4))) (link9R (link9R u71_15_5 (link9R u71_15_6 u71_15_7)) (link9R u71_15_8 (link9R u71_15_9 u71_15_10)))) (link9R (link9R (link9R u71_15_11 u71_15_12) (link9R u71_15_13 (link9R u71_15_14 u71_15_15))) (link9R (link9R u71_15_16 (link9R u71_15_17 u71_15_18)) (link9R u71_15_19 (link9R u71_15_20 u71_15_21)))))
private theorem u71_16_0 : Slice9R s71 71 71 16 0 9 := certify9R (by decide +kernel)
private theorem u71_16_1 : Slice9R s71 71 71 16 9 11 := certify9R (by decide +kernel)
private theorem u71_16_2 : Slice9R s71 71 71 16 11 13 := certify9R (by decide +kernel)
private theorem u71_16_3 : Slice9R s71 71 71 16 13 15 := certify9R (by decide +kernel)
private theorem u71_16_4 : Slice9R s71 71 71 16 15 39 := certify9R (by decide +kernel)
private theorem u71_16_5 : Slice9R s71 71 71 16 39 45 := certify9R (by decide +kernel)
private theorem u71_16_6 : Slice9R s71 71 71 16 45 47 := certify9R (by decide +kernel)
private theorem u71_16_7 : Slice9R s71 71 71 16 47 49 := certify9R (by decide +kernel)
private theorem u71_16_8 : Slice9R s71 71 71 16 49 79 := certify9R (by decide +kernel)
private theorem u71_16_9 : Slice9R s71 71 71 16 79 82 := certify9R (by decide +kernel)
private theorem u71_16_10 : Slice9R s71 71 71 16 82 84 := certify9R (by decide +kernel)
private theorem u71_16_11 : Slice9R s71 71 71 16 84 114 := certify9R (by decide +kernel)
private theorem u71_16_12 : Slice9R s71 71 71 16 114 117 := certify9R (by decide +kernel)
private theorem u71_16_13 : Slice9R s71 71 71 16 117 148 := certify9R (by decide +kernel)
private theorem u71_16_14 : Slice9R s71 71 71 16 148 152 := certify9R (by decide +kernel)
private theorem u71_16_15 : Slice9R s71 71 71 16 152 186 := certify9R (by decide +kernel)
private theorem u71_16_16 : Slice9R s71 71 71 16 186 254 := certify9R (by decide +kernel)
private theorem u71_16_17 : Slice9R s71 71 71 16 254 325 := certify9R (by decide +kernel)
private theorem u71_16_18 : Slice9R s71 71 71 16 325 433 := certify9R (by decide +kernel)
private theorem u71_16_19 : Slice9R s71 71 71 16 433 1296 := certify9R (by decide +kernel)
private theorem run71_16 : Slice9R s71 71 71 16 0 1296 := (link9R (link9R (link9R (link9R u71_16_0 u71_16_1) (link9R u71_16_2 (link9R u71_16_3 u71_16_4))) (link9R (link9R u71_16_5 u71_16_6) (link9R u71_16_7 (link9R u71_16_8 u71_16_9)))) (link9R (link9R (link9R u71_16_10 u71_16_11) (link9R u71_16_12 (link9R u71_16_13 u71_16_14))) (link9R (link9R u71_16_15 u71_16_16) (link9R u71_16_17 (link9R u71_16_18 u71_16_19)))))
private theorem u71_17_0 : Slice9R s71 71 71 17 0 8 := certify9R (by decide +kernel)
private theorem u71_17_1 : Slice9R s71 71 71 17 8 10 := certify9R (by decide +kernel)
private theorem u71_17_2 : Slice9R s71 71 71 17 10 12 := certify9R (by decide +kernel)
private theorem u71_17_3 : Slice9R s71 71 71 17 12 14 := certify9R (by decide +kernel)
private theorem u71_17_4 : Slice9R s71 71 71 17 14 42 := certify9R (by decide +kernel)
private theorem u71_17_5 : Slice9R s71 71 71 17 42 45 := certify9R (by decide +kernel)
private theorem u71_17_6 : Slice9R s71 71 71 17 45 47 := certify9R (by decide +kernel)
private theorem u71_17_7 : Slice9R s71 71 71 17 47 75 := certify9R (by decide +kernel)
private theorem u71_17_8 : Slice9R s71 71 71 17 75 80 := certify9R (by decide +kernel)
private theorem u71_17_9 : Slice9R s71 71 71 17 80 82 := certify9R (by decide +kernel)
private theorem u71_17_10 : Slice9R s71 71 71 17 82 111 := certify9R (by decide +kernel)
private theorem u71_17_11 : Slice9R s71 71 71 17 111 116 := certify9R (by decide +kernel)
private theorem u71_17_12 : Slice9R s71 71 71 17 116 148 := certify9R (by decide +kernel)
private theorem u71_17_13 : Slice9R s71 71 71 17 148 181 := certify9R (by decide +kernel)
private theorem u71_17_14 : Slice9R s71 71 71 17 181 220 := certify9R (by decide +kernel)
private theorem u71_17_15 : Slice9R s71 71 71 17 220 291 := certify9R (by decide +kernel)
private theorem u71_17_16 : Slice9R s71 71 71 17 291 432 := certify9R (by decide +kernel)
private theorem u71_17_17 : Slice9R s71 71 71 17 432 1296 := certify9R (by decide +kernel)
private theorem run71_17 : Slice9R s71 71 71 17 0 1296 := (link9R (link9R (link9R (link9R u71_17_0 u71_17_1) (link9R u71_17_2 u71_17_3)) (link9R (link9R u71_17_4 u71_17_5) (link9R u71_17_6 (link9R u71_17_7 u71_17_8)))) (link9R (link9R (link9R u71_17_9 u71_17_10) (link9R u71_17_11 u71_17_12)) (link9R (link9R u71_17_13 u71_17_14) (link9R u71_17_15 (link9R u71_17_16 u71_17_17)))))
private theorem u71_18_0 : Slice9R s71 71 71 18 0 8 := certify9R (by decide +kernel)
private theorem u71_18_1 : Slice9R s71 71 71 18 8 10 := certify9R (by decide +kernel)
private theorem u71_18_2 : Slice9R s71 71 71 18 10 12 := certify9R (by decide +kernel)
private theorem u71_18_3 : Slice9R s71 71 71 18 12 39 := certify9R (by decide +kernel)
private theorem u71_18_4 : Slice9R s71 71 71 18 39 44 := certify9R (by decide +kernel)
private theorem u71_18_5 : Slice9R s71 71 71 18 44 46 := certify9R (by decide +kernel)
private theorem u71_18_6 : Slice9R s71 71 71 18 46 48 := certify9R (by decide +kernel)
private theorem u71_18_7 : Slice9R s71 71 71 18 48 78 := certify9R (by decide +kernel)
private theorem u71_18_8 : Slice9R s71 71 71 18 78 81 := certify9R (by decide +kernel)
private theorem u71_18_9 : Slice9R s71 71 71 18 81 111 := certify9R (by decide +kernel)
private theorem u71_18_10 : Slice9R s71 71 71 18 111 115 := certify9R (by decide +kernel)
private theorem u71_18_11 : Slice9R s71 71 71 18 115 148 := certify9R (by decide +kernel)
private theorem u71_18_12 : Slice9R s71 71 71 18 148 184 := certify9R (by decide +kernel)
private theorem u71_18_13 : Slice9R s71 71 71 18 184 255 := certify9R (by decide +kernel)
private theorem u71_18_14 : Slice9R s71 71 71 18 255 362 := certify9R (by decide +kernel)
private theorem u71_18_15 : Slice9R s71 71 71 18 362 1296 := certify9R (by decide +kernel)
private theorem run71_18 : Slice9R s71 71 71 18 0 1296 := (link9R (link9R (link9R (link9R u71_18_0 u71_18_1) (link9R u71_18_2 u71_18_3)) (link9R (link9R u71_18_4 u71_18_5) (link9R u71_18_6 u71_18_7))) (link9R (link9R (link9R u71_18_8 u71_18_9) (link9R u71_18_10 u71_18_11)) (link9R (link9R u71_18_12 u71_18_13) (link9R u71_18_14 u71_18_15))))
private theorem u71_19_0 : Slice9R s71 71 71 19 0 8 := certify9R (by decide +kernel)
private theorem u71_19_1 : Slice9R s71 71 71 19 8 10 := certify9R (by decide +kernel)
private theorem u71_19_2 : Slice9R s71 71 71 19 10 12 := certify9R (by decide +kernel)
private theorem u71_19_3 : Slice9R s71 71 71 19 12 42 := certify9R (by decide +kernel)
private theorem u71_19_4 : Slice9R s71 71 71 19 42 45 := certify9R (by decide +kernel)
private theorem u71_19_5 : Slice9R s71 71 71 19 45 47 := certify9R (by decide +kernel)
private theorem u71_19_6 : Slice9R s71 71 71 19 47 77 := certify9R (by decide +kernel)
private theorem u71_19_7 : Slice9R s71 71 71 19 77 80 := certify9R (by decide +kernel)
private theorem u71_19_8 : Slice9R s71 71 71 19 80 111 := certify9R (by decide +kernel)
private theorem u71_19_9 : Slice9R s71 71 71 19 111 115 := certify9R (by decide +kernel)
private theorem u71_19_10 : Slice9R s71 71 71 19 115 149 := certify9R (by decide +kernel)
private theorem u71_19_11 : Slice9R s71 71 71 19 149 219 := certify9R (by decide +kernel)
private theorem u71_19_12 : Slice9R s71 71 71 19 219 326 := certify9R (by decide +kernel)
private theorem u71_19_13 : Slice9R s71 71 71 19 326 1296 := certify9R (by decide +kernel)
private theorem run71_19 : Slice9R s71 71 71 19 0 1296 := (link9R (link9R (link9R u71_19_0 (link9R u71_19_1 u71_19_2)) (link9R (link9R u71_19_3 u71_19_4) (link9R u71_19_5 u71_19_6))) (link9R (link9R u71_19_7 (link9R u71_19_8 u71_19_9)) (link9R (link9R u71_19_10 u71_19_11) (link9R u71_19_12 u71_19_13))))
private theorem u71_20_0 : Slice9R s71 71 71 20 0 7 := certify9R (by decide +kernel)
private theorem u71_20_1 : Slice9R s71 71 71 20 7 9 := certify9R (by decide +kernel)
private theorem u71_20_2 : Slice9R s71 71 71 20 9 11 := certify9R (by decide +kernel)
private theorem u71_20_3 : Slice9R s71 71 71 20 11 41 := certify9R (by decide +kernel)
private theorem u71_20_4 : Slice9R s71 71 71 20 41 44 := certify9R (by decide +kernel)
private theorem u71_20_5 : Slice9R s71 71 71 20 44 46 := certify9R (by decide +kernel)
private theorem u71_20_6 : Slice9R s71 71 71 20 46 77 := certify9R (by decide +kernel)
private theorem u71_20_7 : Slice9R s71 71 71 20 77 80 := certify9R (by decide +kernel)
private theorem u71_20_8 : Slice9R s71 71 71 20 80 113 := certify9R (by decide +kernel)
private theorem u71_20_9 : Slice9R s71 71 71 20 113 148 := certify9R (by decide +kernel)
private theorem u71_20_10 : Slice9R s71 71 71 20 148 253 := certify9R (by decide +kernel)
private theorem u71_20_11 : Slice9R s71 71 71 20 253 1296 := certify9R (by decide +kernel)
private theorem run71_20 : Slice9R s71 71 71 20 0 1296 := (link9R (link9R (link9R u71_20_0 (link9R u71_20_1 u71_20_2)) (link9R u71_20_3 (link9R u71_20_4 u71_20_5))) (link9R (link9R u71_20_6 (link9R u71_20_7 u71_20_8)) (link9R u71_20_9 (link9R u71_20_10 u71_20_11))))
private theorem u71_21_0 : Slice9R s71 71 71 21 0 7 := certify9R (by decide +kernel)
private theorem u71_21_1 : Slice9R s71 71 71 21 7 9 := certify9R (by decide +kernel)
private theorem u71_21_2 : Slice9R s71 71 71 21 9 38 := certify9R (by decide +kernel)
private theorem u71_21_3 : Slice9R s71 71 71 21 38 43 := certify9R (by decide +kernel)
private theorem u71_21_4 : Slice9R s71 71 71 21 43 45 := certify9R (by decide +kernel)
private theorem u71_21_5 : Slice9R s71 71 71 21 45 77 := certify9R (by decide +kernel)
private theorem u71_21_6 : Slice9R s71 71 71 21 77 110 := certify9R (by decide +kernel)
private theorem u71_21_7 : Slice9R s71 71 71 21 110 147 := certify9R (by decide +kernel)
private theorem u71_21_8 : Slice9R s71 71 71 21 147 288 := certify9R (by decide +kernel)
private theorem u71_21_9 : Slice9R s71 71 71 21 288 1296 := certify9R (by decide +kernel)
private theorem run71_21 : Slice9R s71 71 71 21 0 1296 := (link9R (link9R (link9R u71_21_0 u71_21_1) (link9R u71_21_2 (link9R u71_21_3 u71_21_4))) (link9R (link9R u71_21_5 u71_21_6) (link9R u71_21_7 (link9R u71_21_8 u71_21_9))))
private theorem u71_22_0 : Slice9R s71 71 71 22 0 7 := certify9R (by decide +kernel)
private theorem u71_22_1 : Slice9R s71 71 71 22 7 9 := certify9R (by decide +kernel)
private theorem u71_22_2 : Slice9R s71 71 71 22 9 38 := certify9R (by decide +kernel)
private theorem u71_22_3 : Slice9R s71 71 71 22 38 43 := certify9R (by decide +kernel)
private theorem u71_22_4 : Slice9R s71 71 71 22 43 75 := certify9R (by decide +kernel)
private theorem u71_22_5 : Slice9R s71 71 71 22 75 110 := certify9R (by decide +kernel)
private theorem u71_22_6 : Slice9R s71 71 71 22 110 182 := certify9R (by decide +kernel)
private theorem u71_22_7 : Slice9R s71 71 71 22 182 1296 := certify9R (by decide +kernel)
private theorem run71_22 : Slice9R s71 71 71 22 0 1296 := (link9R (link9R (link9R u71_22_0 u71_22_1) (link9R u71_22_2 u71_22_3)) (link9R (link9R u71_22_4 u71_22_5) (link9R u71_22_6 u71_22_7)))
private theorem u71_23_0 : Slice9R s71 71 71 23 0 7 := certify9R (by decide +kernel)
private theorem u71_23_1 : Slice9R s71 71 71 23 7 9 := certify9R (by decide +kernel)
private theorem u71_23_2 : Slice9R s71 71 71 23 9 41 := certify9R (by decide +kernel)
private theorem u71_23_3 : Slice9R s71 71 71 23 41 74 := certify9R (by decide +kernel)
private theorem u71_23_4 : Slice9R s71 71 71 23 74 111 := certify9R (by decide +kernel)
private theorem u71_23_5 : Slice9R s71 71 71 23 111 1296 := certify9R (by decide +kernel)
private theorem run71_23 : Slice9R s71 71 71 23 0 1296 := (link9R (link9R u71_23_0 (link9R u71_23_1 u71_23_2)) (link9R u71_23_3 (link9R u71_23_4 u71_23_5)))
private theorem u71_24_0 : Slice9R s71 71 71 24 0 7 := certify9R (by decide +kernel)
private theorem u71_24_1 : Slice9R s71 71 71 24 7 39 := certify9R (by decide +kernel)
private theorem u71_24_2 : Slice9R s71 71 71 24 39 74 := certify9R (by decide +kernel)
private theorem u71_24_3 : Slice9R s71 71 71 24 74 216 := certify9R (by decide +kernel)
private theorem u71_24_4 : Slice9R s71 71 71 24 216 1296 := certify9R (by decide +kernel)
private theorem run71_24 : Slice9R s71 71 71 24 0 1296 := (link9R (link9R u71_24_0 u71_24_1) (link9R u71_24_2 (link9R u71_24_3 u71_24_4)))
private theorem u71_25_0 : Slice9R s71 71 71 25 0 6 := certify9R (by decide +kernel)
private theorem u71_25_1 : Slice9R s71 71 71 25 6 40 := certify9R (by decide +kernel)
private theorem u71_25_2 : Slice9R s71 71 71 25 40 144 := certify9R (by decide +kernel)
private theorem u71_25_3 : Slice9R s71 71 71 25 144 1296 := certify9R (by decide +kernel)
private theorem run71_25 : Slice9R s71 71 71 25 0 1296 := (link9R (link9R u71_25_0 u71_25_1) (link9R u71_25_2 u71_25_3))
private theorem u71_26_0 : Slice9R s71 71 71 26 0 6 := certify9R (by decide +kernel)
private theorem u71_26_1 : Slice9R s71 71 71 26 6 74 := certify9R (by decide +kernel)
private theorem u71_26_2 : Slice9R s71 71 71 26 74 1296 := certify9R (by decide +kernel)
private theorem run71_26 : Slice9R s71 71 71 26 0 1296 := (link9R u71_26_0 (link9R u71_26_1 u71_26_2))
private theorem u71_27_0 : Slice9R s71 71 71 27 0 39 := certify9R (by decide +kernel)
private theorem u71_27_1 : Slice9R s71 71 71 27 39 1296 := certify9R (by decide +kernel)
private theorem run71_27 : Slice9R s71 71 71 27 0 1296 := (link9R u71_27_0 u71_27_1)
private theorem u71_28_0 : Slice9R s71 71 71 28 0 1296 := certify9R (by decide +kernel)
private theorem run71_28 : Slice9R s71 71 71 28 0 1296 := u71_28_0
private theorem u71_29_0 : Slice9R s71 71 71 29 0 1296 := certify9R (by decide +kernel)
private theorem run71_29 : Slice9R s71 71 71 29 0 1296 := u71_29_0
private theorem u71_30_0 : Slice9R s71 71 71 30 0 1296 := certify9R (by decide +kernel)
private theorem run71_30 : Slice9R s71 71 71 30 0 1296 := u71_30_0
private theorem u71_31_0 : Slice9R s71 71 71 31 0 1296 := certify9R (by decide +kernel)
private theorem run71_31 : Slice9R s71 71 71 31 0 1296 := u71_31_0
private theorem u71_32_0 : Slice9R s71 71 71 32 0 1296 := certify9R (by decide +kernel)
private theorem run71_32 : Slice9R s71 71 71 32 0 1296 := u71_32_0
theorem full71 : Full9R s71 71 71 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run71_7
  by_cases e8 : q = 8
  · subst q; exact run71_8
  by_cases e9 : q = 9
  · subst q; exact run71_9
  by_cases e10 : q = 10
  · subst q; exact run71_10
  by_cases e11 : q = 11
  · subst q; exact run71_11
  by_cases e12 : q = 12
  · subst q; exact run71_12
  by_cases e13 : q = 13
  · subst q; exact run71_13
  by_cases e14 : q = 14
  · subst q; exact run71_14
  by_cases e15 : q = 15
  · subst q; exact run71_15
  by_cases e16 : q = 16
  · subst q; exact run71_16
  by_cases e17 : q = 17
  · subst q; exact run71_17
  by_cases e18 : q = 18
  · subst q; exact run71_18
  by_cases e19 : q = 19
  · subst q; exact run71_19
  by_cases e20 : q = 20
  · subst q; exact run71_20
  by_cases e21 : q = 21
  · subst q; exact run71_21
  by_cases e22 : q = 22
  · subst q; exact run71_22
  by_cases e23 : q = 23
  · subst q; exact run71_23
  by_cases e24 : q = 24
  · subst q; exact run71_24
  by_cases e25 : q = 25
  · subst q; exact run71_25
  by_cases e26 : q = 26
  · subst q; exact run71_26
  by_cases e27 : q = 27
  · subst q; exact run71_27
  by_cases e28 : q = 28
  · subst q; exact run71_28
  by_cases e29 : q = 29
  · subst q; exact run71_29
  by_cases e30 : q = 30
  · subst q; exact run71_30
  by_cases e31 : q = 31
  · subst q; exact run71_31
  by_cases e32 : q = 32
  · subst q; exact run71_32
  omega
end E612.Odd.Keel.Low
