import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s59 : Stream := keelInput% 59 59 ".lake/keel/59-59.bin"
theorem grid59 : grid 59 = true := by decide +kernel
theorem page59 : pages s59 59 59 = true := by decide +kernel
theorem cap59 : SharpR s59 59 59 := by unfold SharpR; decide +kernel
private theorem u59_7_0 : Slice9R s59 59 59 7 0 1296 := certify9R (by decide +kernel)
private theorem run59_7 : Slice9R s59 59 59 7 0 1296 := u59_7_0
private theorem u59_8_0 : Slice9R s59 59 59 8 0 1296 := certify9R (by decide +kernel)
private theorem run59_8 : Slice9R s59 59 59 8 0 1296 := u59_8_0
private theorem u59_9_0 : Slice9R s59 59 59 9 0 60 := certify9R (by decide +kernel)
private theorem u59_9_1 : Slice9R s59 59 59 9 60 865 := certify9R (by decide +kernel)
private theorem u59_9_2 : Slice9R s59 59 59 9 865 1296 := certify9R (by decide +kernel)
private theorem run59_9 : Slice9R s59 59 59 9 0 1296 := (link9R u59_9_0 (link9R u59_9_1 u59_9_2))
private theorem u59_10_0 : Slice9R s59 59 59 10 0 24 := certify9R (by decide +kernel)
private theorem u59_10_1 : Slice9R s59 59 59 10 24 29 := certify9R (by decide +kernel)
private theorem u59_10_2 : Slice9R s59 59 59 10 29 58 := certify9R (by decide +kernel)
private theorem u59_10_3 : Slice9R s59 59 59 10 58 89 := certify9R (by decide +kernel)
private theorem u59_10_4 : Slice9R s59 59 59 10 89 94 := certify9R (by decide +kernel)
private theorem u59_10_5 : Slice9R s59 59 59 10 94 128 := certify9R (by decide +kernel)
private theorem u59_10_6 : Slice9R s59 59 59 10 128 685 := certify9R (by decide +kernel)
private theorem u59_10_7 : Slice9R s59 59 59 10 685 1008 := certify9R (by decide +kernel)
private theorem u59_10_8 : Slice9R s59 59 59 10 1008 1296 := certify9R (by decide +kernel)
private theorem run59_10 : Slice9R s59 59 59 10 0 1296 := (link9R (link9R (link9R u59_10_0 u59_10_1) (link9R u59_10_2 u59_10_3)) (link9R (link9R u59_10_4 u59_10_5) (link9R u59_10_6 (link9R u59_10_7 u59_10_8))))
private theorem u59_11_0 : Slice9R s59 59 59 11 0 20 := certify9R (by decide +kernel)
private theorem u59_11_1 : Slice9R s59 59 59 11 20 24 := certify9R (by decide +kernel)
private theorem u59_11_2 : Slice9R s59 59 59 11 24 51 := certify9R (by decide +kernel)
private theorem u59_11_3 : Slice9R s59 59 59 11 51 55 := certify9R (by decide +kernel)
private theorem u59_11_4 : Slice9R s59 59 59 11 55 59 := certify9R (by decide +kernel)
private theorem u59_11_5 : Slice9R s59 59 59 11 59 88 := certify9R (by decide +kernel)
private theorem u59_11_6 : Slice9R s59 59 59 11 88 92 := certify9R (by decide +kernel)
private theorem u59_11_7 : Slice9R s59 59 59 11 92 123 := certify9R (by decide +kernel)
private theorem u59_11_8 : Slice9R s59 59 59 11 123 156 := certify9R (by decide +kernel)
private theorem u59_11_9 : Slice9R s59 59 59 11 156 437 := certify9R (by decide +kernel)
private theorem u59_11_10 : Slice9R s59 59 59 11 437 648 := certify9R (by decide +kernel)
private theorem u59_11_11 : Slice9R s59 59 59 11 648 936 := certify9R (by decide +kernel)
private theorem u59_11_12 : Slice9R s59 59 59 11 936 1296 := certify9R (by decide +kernel)
private theorem run59_11 : Slice9R s59 59 59 11 0 1296 := (link9R (link9R (link9R u59_11_0 (link9R u59_11_1 u59_11_2)) (link9R u59_11_3 (link9R u59_11_4 u59_11_5))) (link9R (link9R u59_11_6 (link9R u59_11_7 u59_11_8)) (link9R (link9R u59_11_9 u59_11_10) (link9R u59_11_11 u59_11_12))))
private theorem u59_12_0 : Slice9R s59 59 59 12 0 17 := certify9R (by decide +kernel)
private theorem u59_12_1 : Slice9R s59 59 59 12 17 20 := certify9R (by decide +kernel)
private theorem u59_12_2 : Slice9R s59 59 59 12 20 23 := certify9R (by decide +kernel)
private theorem u59_12_3 : Slice9R s59 59 59 12 23 50 := certify9R (by decide +kernel)
private theorem u59_12_4 : Slice9R s59 59 59 12 50 53 := certify9R (by decide +kernel)
private theorem u59_12_5 : Slice9R s59 59 59 12 53 56 := certify9R (by decide +kernel)
private theorem u59_12_6 : Slice9R s59 59 59 12 56 85 := certify9R (by decide +kernel)
private theorem u59_12_7 : Slice9R s59 59 59 12 85 88 := certify9R (by decide +kernel)
private theorem u59_12_8 : Slice9R s59 59 59 12 88 91 := certify9R (by decide +kernel)
private theorem u59_12_9 : Slice9R s59 59 59 12 91 122 := certify9R (by decide +kernel)
private theorem u59_12_10 : Slice9R s59 59 59 12 122 154 := certify9R (by decide +kernel)
private theorem u59_12_11 : Slice9R s59 59 59 12 154 189 := certify9R (by decide +kernel)
private theorem u59_12_12 : Slice9R s59 59 59 12 189 471 := certify9R (by decide +kernel)
private theorem u59_12_13 : Slice9R s59 59 59 12 471 614 := certify9R (by decide +kernel)
private theorem u59_12_14 : Slice9R s59 59 59 12 614 1296 := certify9R (by decide +kernel)
private theorem run59_12 : Slice9R s59 59 59 12 0 1296 := (link9R (link9R (link9R u59_12_0 (link9R u59_12_1 u59_12_2)) (link9R (link9R u59_12_3 u59_12_4) (link9R u59_12_5 u59_12_6))) (link9R (link9R (link9R u59_12_7 u59_12_8) (link9R u59_12_9 u59_12_10)) (link9R (link9R u59_12_11 u59_12_12) (link9R u59_12_13 u59_12_14))))
private theorem u59_13_0 : Slice9R s59 59 59 13 0 15 := certify9R (by decide +kernel)
private theorem u59_13_1 : Slice9R s59 59 59 13 15 17 := certify9R (by decide +kernel)
private theorem u59_13_2 : Slice9R s59 59 59 13 17 19 := certify9R (by decide +kernel)
private theorem u59_13_3 : Slice9R s59 59 59 13 19 21 := certify9R (by decide +kernel)
private theorem u59_13_4 : Slice9R s59 59 59 13 21 48 := certify9R (by decide +kernel)
private theorem u59_13_5 : Slice9R s59 59 59 13 48 50 := certify9R (by decide +kernel)
private theorem u59_13_6 : Slice9R s59 59 59 13 50 52 := certify9R (by decide +kernel)
private theorem u59_13_7 : Slice9R s59 59 59 13 52 54 := certify9R (by decide +kernel)
private theorem u59_13_8 : Slice9R s59 59 59 13 54 84 := certify9R (by decide +kernel)
private theorem u59_13_9 : Slice9R s59 59 59 13 84 86 := certify9R (by decide +kernel)
private theorem u59_13_10 : Slice9R s59 59 59 13 86 88 := certify9R (by decide +kernel)
private theorem u59_13_11 : Slice9R s59 59 59 13 88 120 := certify9R (by decide +kernel)
private theorem u59_13_12 : Slice9R s59 59 59 13 120 154 := certify9R (by decide +kernel)
private theorem u59_13_13 : Slice9R s59 59 59 13 154 223 := certify9R (by decide +kernel)
private theorem u59_13_14 : Slice9R s59 59 59 13 223 399 := certify9R (by decide +kernel)
private theorem u59_13_15 : Slice9R s59 59 59 13 399 578 := certify9R (by decide +kernel)
private theorem u59_13_16 : Slice9R s59 59 59 13 578 1296 := certify9R (by decide +kernel)
private theorem run59_13 : Slice9R s59 59 59 13 0 1296 := (link9R (link9R (link9R (link9R u59_13_0 u59_13_1) (link9R u59_13_2 u59_13_3)) (link9R (link9R u59_13_4 u59_13_5) (link9R u59_13_6 u59_13_7))) (link9R (link9R (link9R u59_13_8 u59_13_9) (link9R u59_13_10 u59_13_11)) (link9R (link9R u59_13_12 u59_13_13) (link9R u59_13_14 (link9R u59_13_15 u59_13_16)))))
private theorem u59_14_0 : Slice9R s59 59 59 14 0 13 := certify9R (by decide +kernel)
private theorem u59_14_1 : Slice9R s59 59 59 14 13 15 := certify9R (by decide +kernel)
private theorem u59_14_2 : Slice9R s59 59 59 14 15 17 := certify9R (by decide +kernel)
private theorem u59_14_3 : Slice9R s59 59 59 14 17 19 := certify9R (by decide +kernel)
private theorem u59_14_4 : Slice9R s59 59 59 14 19 45 := certify9R (by decide +kernel)
private theorem u59_14_5 : Slice9R s59 59 59 14 45 48 := certify9R (by decide +kernel)
private theorem u59_14_6 : Slice9R s59 59 59 14 48 50 := certify9R (by decide +kernel)
private theorem u59_14_7 : Slice9R s59 59 59 14 50 52 := certify9R (by decide +kernel)
private theorem u59_14_8 : Slice9R s59 59 59 14 52 81 := certify9R (by decide +kernel)
private theorem u59_14_9 : Slice9R s59 59 59 14 81 84 := certify9R (by decide +kernel)
private theorem u59_14_10 : Slice9R s59 59 59 14 84 86 := certify9R (by decide +kernel)
private theorem u59_14_11 : Slice9R s59 59 59 14 86 117 := certify9R (by decide +kernel)
private theorem u59_14_12 : Slice9R s59 59 59 14 117 120 := certify9R (by decide +kernel)
private theorem u59_14_13 : Slice9R s59 59 59 14 120 153 := certify9R (by decide +kernel)
private theorem u59_14_14 : Slice9R s59 59 59 14 153 187 := certify9R (by decide +kernel)
private theorem u59_14_15 : Slice9R s59 59 59 14 187 254 := certify9R (by decide +kernel)
private theorem u59_14_16 : Slice9R s59 59 59 14 254 327 := certify9R (by decide +kernel)
private theorem u59_14_17 : Slice9R s59 59 59 14 327 433 := certify9R (by decide +kernel)
private theorem u59_14_18 : Slice9R s59 59 59 14 433 613 := certify9R (by decide +kernel)
private theorem u59_14_19 : Slice9R s59 59 59 14 613 1296 := certify9R (by decide +kernel)
private theorem run59_14 : Slice9R s59 59 59 14 0 1296 := (link9R (link9R (link9R (link9R u59_14_0 u59_14_1) (link9R u59_14_2 (link9R u59_14_3 u59_14_4))) (link9R (link9R u59_14_5 u59_14_6) (link9R u59_14_7 (link9R u59_14_8 u59_14_9)))) (link9R (link9R (link9R u59_14_10 u59_14_11) (link9R u59_14_12 (link9R u59_14_13 u59_14_14))) (link9R (link9R u59_14_15 u59_14_16) (link9R u59_14_17 (link9R u59_14_18 u59_14_19)))))
private theorem u59_15_0 : Slice9R s59 59 59 15 0 11 := certify9R (by decide +kernel)
private theorem u59_15_1 : Slice9R s59 59 59 15 11 13 := certify9R (by decide +kernel)
private theorem u59_15_2 : Slice9R s59 59 59 15 13 15 := certify9R (by decide +kernel)
private theorem u59_15_3 : Slice9R s59 59 59 15 15 17 := certify9R (by decide +kernel)
private theorem u59_15_4 : Slice9R s59 59 59 15 17 43 := certify9R (by decide +kernel)
private theorem u59_15_5 : Slice9R s59 59 59 15 43 47 := certify9R (by decide +kernel)
private theorem u59_15_6 : Slice9R s59 59 59 15 47 49 := certify9R (by decide +kernel)
private theorem u59_15_7 : Slice9R s59 59 59 15 49 51 := certify9R (by decide +kernel)
private theorem u59_15_8 : Slice9R s59 59 59 15 51 80 := certify9R (by decide +kernel)
private theorem u59_15_9 : Slice9R s59 59 59 15 80 83 := certify9R (by decide +kernel)
private theorem u59_15_10 : Slice9R s59 59 59 15 83 85 := certify9R (by decide +kernel)
private theorem u59_15_11 : Slice9R s59 59 59 15 85 116 := certify9R (by decide +kernel)
private theorem u59_15_12 : Slice9R s59 59 59 15 116 119 := certify9R (by decide +kernel)
private theorem u59_15_13 : Slice9R s59 59 59 15 119 151 := certify9R (by decide +kernel)
private theorem u59_15_14 : Slice9R s59 59 59 15 151 184 := certify9R (by decide +kernel)
private theorem u59_15_15 : Slice9R s59 59 59 15 184 221 := certify9R (by decide +kernel)
private theorem u59_15_16 : Slice9R s59 59 59 15 221 292 := certify9R (by decide +kernel)
private theorem u59_15_17 : Slice9R s59 59 59 15 292 398 := certify9R (by decide +kernel)
private theorem u59_15_18 : Slice9R s59 59 59 15 398 1296 := certify9R (by decide +kernel)
private theorem run59_15 : Slice9R s59 59 59 15 0 1296 := (link9R (link9R (link9R (link9R u59_15_0 u59_15_1) (link9R u59_15_2 u59_15_3)) (link9R (link9R u59_15_4 u59_15_5) (link9R u59_15_6 (link9R u59_15_7 u59_15_8)))) (link9R (link9R (link9R u59_15_9 u59_15_10) (link9R u59_15_11 (link9R u59_15_12 u59_15_13))) (link9R (link9R u59_15_14 u59_15_15) (link9R u59_15_16 (link9R u59_15_17 u59_15_18)))))
private theorem u59_16_0 : Slice9R s59 59 59 16 0 10 := certify9R (by decide +kernel)
private theorem u59_16_1 : Slice9R s59 59 59 16 10 12 := certify9R (by decide +kernel)
private theorem u59_16_2 : Slice9R s59 59 59 16 12 14 := certify9R (by decide +kernel)
private theorem u59_16_3 : Slice9R s59 59 59 16 14 16 := certify9R (by decide +kernel)
private theorem u59_16_4 : Slice9R s59 59 59 16 16 44 := certify9R (by decide +kernel)
private theorem u59_16_5 : Slice9R s59 59 59 16 44 47 := certify9R (by decide +kernel)
private theorem u59_16_6 : Slice9R s59 59 59 16 47 49 := certify9R (by decide +kernel)
private theorem u59_16_7 : Slice9R s59 59 59 16 49 79 := certify9R (by decide +kernel)
private theorem u59_16_8 : Slice9R s59 59 59 16 79 82 := certify9R (by decide +kernel)
private theorem u59_16_9 : Slice9R s59 59 59 16 82 84 := certify9R (by decide +kernel)
private theorem u59_16_10 : Slice9R s59 59 59 16 84 115 := certify9R (by decide +kernel)
private theorem u59_16_11 : Slice9R s59 59 59 16 115 118 := certify9R (by decide +kernel)
private theorem u59_16_12 : Slice9R s59 59 59 16 118 151 := certify9R (by decide +kernel)
private theorem u59_16_13 : Slice9R s59 59 59 16 151 185 := certify9R (by decide +kernel)
private theorem u59_16_14 : Slice9R s59 59 59 16 185 253 := certify9R (by decide +kernel)
private theorem u59_16_15 : Slice9R s59 59 59 16 253 326 := certify9R (by decide +kernel)
private theorem u59_16_16 : Slice9R s59 59 59 16 326 469 := certify9R (by decide +kernel)
private theorem u59_16_17 : Slice9R s59 59 59 16 469 1296 := certify9R (by decide +kernel)
private theorem run59_16 : Slice9R s59 59 59 16 0 1296 := (link9R (link9R (link9R (link9R u59_16_0 u59_16_1) (link9R u59_16_2 u59_16_3)) (link9R (link9R u59_16_4 u59_16_5) (link9R u59_16_6 (link9R u59_16_7 u59_16_8)))) (link9R (link9R (link9R u59_16_9 u59_16_10) (link9R u59_16_11 u59_16_12)) (link9R (link9R u59_16_13 u59_16_14) (link9R u59_16_15 (link9R u59_16_16 u59_16_17)))))
private theorem u59_17_0 : Slice9R s59 59 59 17 0 9 := certify9R (by decide +kernel)
private theorem u59_17_1 : Slice9R s59 59 59 17 9 11 := certify9R (by decide +kernel)
private theorem u59_17_2 : Slice9R s59 59 59 17 11 13 := certify9R (by decide +kernel)
private theorem u59_17_3 : Slice9R s59 59 59 17 13 41 := certify9R (by decide +kernel)
private theorem u59_17_4 : Slice9R s59 59 59 17 41 45 := certify9R (by decide +kernel)
private theorem u59_17_5 : Slice9R s59 59 59 17 45 47 := certify9R (by decide +kernel)
private theorem u59_17_6 : Slice9R s59 59 59 17 47 77 := certify9R (by decide +kernel)
private theorem u59_17_7 : Slice9R s59 59 59 17 77 81 := certify9R (by decide +kernel)
private theorem u59_17_8 : Slice9R s59 59 59 17 81 83 := certify9R (by decide +kernel)
private theorem u59_17_9 : Slice9R s59 59 59 17 83 115 := certify9R (by decide +kernel)
private theorem u59_17_10 : Slice9R s59 59 59 17 115 147 := certify9R (by decide +kernel)
private theorem u59_17_11 : Slice9R s59 59 59 17 147 183 := certify9R (by decide +kernel)
private theorem u59_17_12 : Slice9R s59 59 59 17 183 254 := certify9R (by decide +kernel)
private theorem u59_17_13 : Slice9R s59 59 59 17 254 360 := certify9R (by decide +kernel)
private theorem u59_17_14 : Slice9R s59 59 59 17 360 1296 := certify9R (by decide +kernel)
private theorem run59_17 : Slice9R s59 59 59 17 0 1296 := (link9R (link9R (link9R u59_17_0 (link9R u59_17_1 u59_17_2)) (link9R (link9R u59_17_3 u59_17_4) (link9R u59_17_5 u59_17_6))) (link9R (link9R (link9R u59_17_7 u59_17_8) (link9R u59_17_9 u59_17_10)) (link9R (link9R u59_17_11 u59_17_12) (link9R u59_17_13 u59_17_14))))
private theorem u59_18_0 : Slice9R s59 59 59 18 0 9 := certify9R (by decide +kernel)
private theorem u59_18_1 : Slice9R s59 59 59 18 9 11 := certify9R (by decide +kernel)
private theorem u59_18_2 : Slice9R s59 59 59 18 11 13 := certify9R (by decide +kernel)
private theorem u59_18_3 : Slice9R s59 59 59 18 13 43 := certify9R (by decide +kernel)
private theorem u59_18_4 : Slice9R s59 59 59 18 43 46 := certify9R (by decide +kernel)
private theorem u59_18_5 : Slice9R s59 59 59 18 46 48 := certify9R (by decide +kernel)
private theorem u59_18_6 : Slice9R s59 59 59 18 48 78 := certify9R (by decide +kernel)
private theorem u59_18_7 : Slice9R s59 59 59 18 78 81 := certify9R (by decide +kernel)
private theorem u59_18_8 : Slice9R s59 59 59 18 81 112 := certify9R (by decide +kernel)
private theorem u59_18_9 : Slice9R s59 59 59 18 112 116 := certify9R (by decide +kernel)
private theorem u59_18_10 : Slice9R s59 59 59 18 116 150 := certify9R (by decide +kernel)
private theorem u59_18_11 : Slice9R s59 59 59 18 150 220 := certify9R (by decide +kernel)
private theorem u59_18_12 : Slice9R s59 59 59 18 220 360 := certify9R (by decide +kernel)
private theorem u59_18_13 : Slice9R s59 59 59 18 360 1296 := certify9R (by decide +kernel)
private theorem run59_18 : Slice9R s59 59 59 18 0 1296 := (link9R (link9R (link9R u59_18_0 (link9R u59_18_1 u59_18_2)) (link9R (link9R u59_18_3 u59_18_4) (link9R u59_18_5 u59_18_6))) (link9R (link9R u59_18_7 (link9R u59_18_8 u59_18_9)) (link9R (link9R u59_18_10 u59_18_11) (link9R u59_18_12 u59_18_13))))
private theorem u59_19_0 : Slice9R s59 59 59 19 0 8 := certify9R (by decide +kernel)
private theorem u59_19_1 : Slice9R s59 59 59 19 8 11 := certify9R (by decide +kernel)
private theorem u59_19_2 : Slice9R s59 59 59 19 11 40 := certify9R (by decide +kernel)
private theorem u59_19_3 : Slice9R s59 59 59 19 40 44 := certify9R (by decide +kernel)
private theorem u59_19_4 : Slice9R s59 59 59 19 44 46 := certify9R (by decide +kernel)
private theorem u59_19_5 : Slice9R s59 59 59 19 46 76 := certify9R (by decide +kernel)
private theorem u59_19_6 : Slice9R s59 59 59 19 76 80 := certify9R (by decide +kernel)
private theorem u59_19_7 : Slice9R s59 59 59 19 80 112 := certify9R (by decide +kernel)
private theorem u59_19_8 : Slice9R s59 59 59 19 112 147 := certify9R (by decide +kernel)
private theorem u59_19_9 : Slice9R s59 59 59 19 147 218 := certify9R (by decide +kernel)
private theorem u59_19_10 : Slice9R s59 59 59 19 218 361 := certify9R (by decide +kernel)
private theorem u59_19_11 : Slice9R s59 59 59 19 361 1296 := certify9R (by decide +kernel)
private theorem run59_19 : Slice9R s59 59 59 19 0 1296 := (link9R (link9R (link9R u59_19_0 (link9R u59_19_1 u59_19_2)) (link9R u59_19_3 (link9R u59_19_4 u59_19_5))) (link9R (link9R u59_19_6 (link9R u59_19_7 u59_19_8)) (link9R u59_19_9 (link9R u59_19_10 u59_19_11))))
private theorem u59_20_0 : Slice9R s59 59 59 20 0 8 := certify9R (by decide +kernel)
private theorem u59_20_1 : Slice9R s59 59 59 20 8 10 := certify9R (by decide +kernel)
private theorem u59_20_2 : Slice9R s59 59 59 20 10 40 := certify9R (by decide +kernel)
private theorem u59_20_3 : Slice9R s59 59 59 20 40 44 := certify9R (by decide +kernel)
private theorem u59_20_4 : Slice9R s59 59 59 20 44 46 := certify9R (by decide +kernel)
private theorem u59_20_5 : Slice9R s59 59 59 20 46 78 := certify9R (by decide +kernel)
private theorem u59_20_6 : Slice9R s59 59 59 20 78 111 := certify9R (by decide +kernel)
private theorem u59_20_7 : Slice9R s59 59 59 20 111 148 := certify9R (by decide +kernel)
private theorem u59_20_8 : Slice9R s59 59 59 20 148 289 := certify9R (by decide +kernel)
private theorem u59_20_9 : Slice9R s59 59 59 20 289 1296 := certify9R (by decide +kernel)
private theorem run59_20 : Slice9R s59 59 59 20 0 1296 := (link9R (link9R (link9R u59_20_0 u59_20_1) (link9R u59_20_2 (link9R u59_20_3 u59_20_4))) (link9R (link9R u59_20_5 u59_20_6) (link9R u59_20_7 (link9R u59_20_8 u59_20_9))))
private theorem u59_21_0 : Slice9R s59 59 59 21 0 8 := certify9R (by decide +kernel)
private theorem u59_21_1 : Slice9R s59 59 59 21 8 10 := certify9R (by decide +kernel)
private theorem u59_21_2 : Slice9R s59 59 59 21 10 40 := certify9R (by decide +kernel)
private theorem u59_21_3 : Slice9R s59 59 59 21 40 44 := certify9R (by decide +kernel)
private theorem u59_21_4 : Slice9R s59 59 59 21 44 76 := certify9R (by decide +kernel)
private theorem u59_21_5 : Slice9R s59 59 59 21 76 110 := certify9R (by decide +kernel)
private theorem u59_21_6 : Slice9R s59 59 59 21 110 182 := certify9R (by decide +kernel)
private theorem u59_21_7 : Slice9R s59 59 59 21 182 1296 := certify9R (by decide +kernel)
private theorem run59_21 : Slice9R s59 59 59 21 0 1296 := (link9R (link9R (link9R u59_21_0 u59_21_1) (link9R u59_21_2 u59_21_3)) (link9R (link9R u59_21_4 u59_21_5) (link9R u59_21_6 u59_21_7)))
private theorem u59_22_0 : Slice9R s59 59 59 22 0 8 := certify9R (by decide +kernel)
private theorem u59_22_1 : Slice9R s59 59 59 22 8 10 := certify9R (by decide +kernel)
private theorem u59_22_2 : Slice9R s59 59 59 22 10 42 := certify9R (by decide +kernel)
private theorem u59_22_3 : Slice9R s59 59 59 22 42 75 := certify9R (by decide +kernel)
private theorem u59_22_4 : Slice9R s59 59 59 22 75 112 := certify9R (by decide +kernel)
private theorem u59_22_5 : Slice9R s59 59 59 22 112 289 := certify9R (by decide +kernel)
private theorem u59_22_6 : Slice9R s59 59 59 22 289 1296 := certify9R (by decide +kernel)
private theorem run59_22 : Slice9R s59 59 59 22 0 1296 := (link9R (link9R u59_22_0 (link9R u59_22_1 u59_22_2)) (link9R (link9R u59_22_3 u59_22_4) (link9R u59_22_5 u59_22_6)))
private theorem u59_23_0 : Slice9R s59 59 59 23 0 7 := certify9R (by decide +kernel)
private theorem u59_23_1 : Slice9R s59 59 59 23 7 37 := certify9R (by decide +kernel)
private theorem u59_23_2 : Slice9R s59 59 59 23 37 43 := certify9R (by decide +kernel)
private theorem u59_23_3 : Slice9R s59 59 59 23 43 110 := certify9R (by decide +kernel)
private theorem u59_23_4 : Slice9R s59 59 59 23 110 1296 := certify9R (by decide +kernel)
private theorem run59_23 : Slice9R s59 59 59 23 0 1296 := (link9R (link9R u59_23_0 u59_23_1) (link9R u59_23_2 (link9R u59_23_3 u59_23_4)))
private theorem u59_24_0 : Slice9R s59 59 59 24 0 7 := certify9R (by decide +kernel)
private theorem u59_24_1 : Slice9R s59 59 59 24 7 40 := certify9R (by decide +kernel)
private theorem u59_24_2 : Slice9R s59 59 59 24 40 76 := certify9R (by decide +kernel)
private theorem u59_24_3 : Slice9R s59 59 59 24 76 1296 := certify9R (by decide +kernel)
private theorem run59_24 : Slice9R s59 59 59 24 0 1296 := (link9R (link9R u59_24_0 u59_24_1) (link9R u59_24_2 u59_24_3))
private theorem u59_25_0 : Slice9R s59 59 59 25 0 7 := certify9R (by decide +kernel)
private theorem u59_25_1 : Slice9R s59 59 59 25 7 74 := certify9R (by decide +kernel)
private theorem u59_25_2 : Slice9R s59 59 59 25 74 1296 := certify9R (by decide +kernel)
private theorem run59_25 : Slice9R s59 59 59 25 0 1296 := (link9R u59_25_0 (link9R u59_25_1 u59_25_2))
private theorem u59_26_0 : Slice9R s59 59 59 26 0 38 := certify9R (by decide +kernel)
private theorem u59_26_1 : Slice9R s59 59 59 26 38 1296 := certify9R (by decide +kernel)
private theorem run59_26 : Slice9R s59 59 59 26 0 1296 := (link9R u59_26_0 u59_26_1)
private theorem u59_27_0 : Slice9R s59 59 59 27 0 108 := certify9R (by decide +kernel)
private theorem u59_27_1 : Slice9R s59 59 59 27 108 1296 := certify9R (by decide +kernel)
private theorem run59_27 : Slice9R s59 59 59 27 0 1296 := (link9R u59_27_0 u59_27_1)
private theorem u59_28_0 : Slice9R s59 59 59 28 0 1296 := certify9R (by decide +kernel)
private theorem run59_28 : Slice9R s59 59 59 28 0 1296 := u59_28_0
private theorem u59_29_0 : Slice9R s59 59 59 29 0 1296 := certify9R (by decide +kernel)
private theorem run59_29 : Slice9R s59 59 59 29 0 1296 := u59_29_0
private theorem u59_30_0 : Slice9R s59 59 59 30 0 1296 := certify9R (by decide +kernel)
private theorem run59_30 : Slice9R s59 59 59 30 0 1296 := u59_30_0
private theorem u59_31_0 : Slice9R s59 59 59 31 0 1296 := certify9R (by decide +kernel)
private theorem run59_31 : Slice9R s59 59 59 31 0 1296 := u59_31_0
private theorem u59_32_0 : Slice9R s59 59 59 32 0 1296 := certify9R (by decide +kernel)
private theorem run59_32 : Slice9R s59 59 59 32 0 1296 := u59_32_0
theorem full59 : Full9R s59 59 59 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run59_7
  by_cases e8 : q = 8
  · subst q; exact run59_8
  by_cases e9 : q = 9
  · subst q; exact run59_9
  by_cases e10 : q = 10
  · subst q; exact run59_10
  by_cases e11 : q = 11
  · subst q; exact run59_11
  by_cases e12 : q = 12
  · subst q; exact run59_12
  by_cases e13 : q = 13
  · subst q; exact run59_13
  by_cases e14 : q = 14
  · subst q; exact run59_14
  by_cases e15 : q = 15
  · subst q; exact run59_15
  by_cases e16 : q = 16
  · subst q; exact run59_16
  by_cases e17 : q = 17
  · subst q; exact run59_17
  by_cases e18 : q = 18
  · subst q; exact run59_18
  by_cases e19 : q = 19
  · subst q; exact run59_19
  by_cases e20 : q = 20
  · subst q; exact run59_20
  by_cases e21 : q = 21
  · subst q; exact run59_21
  by_cases e22 : q = 22
  · subst q; exact run59_22
  by_cases e23 : q = 23
  · subst q; exact run59_23
  by_cases e24 : q = 24
  · subst q; exact run59_24
  by_cases e25 : q = 25
  · subst q; exact run59_25
  by_cases e26 : q = 26
  · subst q; exact run59_26
  by_cases e27 : q = 27
  · subst q; exact run59_27
  by_cases e28 : q = 28
  · subst q; exact run59_28
  by_cases e29 : q = 29
  · subst q; exact run59_29
  by_cases e30 : q = 30
  · subst q; exact run59_30
  by_cases e31 : q = 31
  · subst q; exact run59_31
  by_cases e32 : q = 32
  · subst q; exact run59_32
  omega
end E612.Odd.Keel.Low
