import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s61 : Stream := keelInput% 61 61 ".lake/keel/61-61.bin"
theorem grid61 : grid 61 = true := by decide +kernel
theorem page61 : pages s61 61 61 = true := by decide +kernel
theorem cap61 : SharpR s61 61 61 := by unfold SharpR; decide +kernel
private theorem u61_7_0 : Slice9R s61 61 61 7 0 1296 := certify9R (by decide +kernel)
private theorem run61_7 : Slice9R s61 61 61 7 0 1296 := u61_7_0
private theorem u61_8_0 : Slice9R s61 61 61 8 0 1296 := certify9R (by decide +kernel)
private theorem run61_8 : Slice9R s61 61 61 8 0 1296 := u61_8_0
private theorem u61_9_0 : Slice9R s61 61 61 9 0 60 := certify9R (by decide +kernel)
private theorem u61_9_1 : Slice9R s61 61 61 9 60 130 := certify9R (by decide +kernel)
private theorem u61_9_2 : Slice9R s61 61 61 9 130 1296 := certify9R (by decide +kernel)
private theorem run61_9 : Slice9R s61 61 61 9 0 1296 := (link9R u61_9_0 (link9R u61_9_1 u61_9_2))
private theorem u61_10_0 : Slice9R s61 61 61 10 0 24 := certify9R (by decide +kernel)
private theorem u61_10_1 : Slice9R s61 61 61 10 24 29 := certify9R (by decide +kernel)
private theorem u61_10_2 : Slice9R s61 61 61 10 29 58 := certify9R (by decide +kernel)
private theorem u61_10_3 : Slice9R s61 61 61 10 58 89 := certify9R (by decide +kernel)
private theorem u61_10_4 : Slice9R s61 61 61 10 89 94 := certify9R (by decide +kernel)
private theorem u61_10_5 : Slice9R s61 61 61 10 94 128 := certify9R (by decide +kernel)
private theorem u61_10_6 : Slice9R s61 61 61 10 128 685 := certify9R (by decide +kernel)
private theorem u61_10_7 : Slice9R s61 61 61 10 685 937 := certify9R (by decide +kernel)
private theorem u61_10_8 : Slice9R s61 61 61 10 937 1296 := certify9R (by decide +kernel)
private theorem run61_10 : Slice9R s61 61 61 10 0 1296 := (link9R (link9R (link9R u61_10_0 u61_10_1) (link9R u61_10_2 u61_10_3)) (link9R (link9R u61_10_4 u61_10_5) (link9R u61_10_6 (link9R u61_10_7 u61_10_8))))
private theorem u61_11_0 : Slice9R s61 61 61 11 0 20 := certify9R (by decide +kernel)
private theorem u61_11_1 : Slice9R s61 61 61 11 20 24 := certify9R (by decide +kernel)
private theorem u61_11_2 : Slice9R s61 61 61 11 24 51 := certify9R (by decide +kernel)
private theorem u61_11_3 : Slice9R s61 61 61 11 51 55 := certify9R (by decide +kernel)
private theorem u61_11_4 : Slice9R s61 61 61 11 55 59 := certify9R (by decide +kernel)
private theorem u61_11_5 : Slice9R s61 61 61 11 59 88 := certify9R (by decide +kernel)
private theorem u61_11_6 : Slice9R s61 61 61 11 88 92 := certify9R (by decide +kernel)
private theorem u61_11_7 : Slice9R s61 61 61 11 92 123 := certify9R (by decide +kernel)
private theorem u61_11_8 : Slice9R s61 61 61 11 123 156 := certify9R (by decide +kernel)
private theorem u61_11_9 : Slice9R s61 61 61 11 156 401 := certify9R (by decide +kernel)
private theorem u61_11_10 : Slice9R s61 61 61 11 401 615 := certify9R (by decide +kernel)
private theorem u61_11_11 : Slice9R s61 61 61 11 615 865 := certify9R (by decide +kernel)
private theorem u61_11_12 : Slice9R s61 61 61 11 865 1296 := certify9R (by decide +kernel)
private theorem run61_11 : Slice9R s61 61 61 11 0 1296 := (link9R (link9R (link9R u61_11_0 (link9R u61_11_1 u61_11_2)) (link9R u61_11_3 (link9R u61_11_4 u61_11_5))) (link9R (link9R u61_11_6 (link9R u61_11_7 u61_11_8)) (link9R (link9R u61_11_9 u61_11_10) (link9R u61_11_11 u61_11_12))))
private theorem u61_12_0 : Slice9R s61 61 61 12 0 17 := certify9R (by decide +kernel)
private theorem u61_12_1 : Slice9R s61 61 61 12 17 20 := certify9R (by decide +kernel)
private theorem u61_12_2 : Slice9R s61 61 61 12 20 23 := certify9R (by decide +kernel)
private theorem u61_12_3 : Slice9R s61 61 61 12 23 50 := certify9R (by decide +kernel)
private theorem u61_12_4 : Slice9R s61 61 61 12 50 53 := certify9R (by decide +kernel)
private theorem u61_12_5 : Slice9R s61 61 61 12 53 56 := certify9R (by decide +kernel)
private theorem u61_12_6 : Slice9R s61 61 61 12 56 85 := certify9R (by decide +kernel)
private theorem u61_12_7 : Slice9R s61 61 61 12 85 88 := certify9R (by decide +kernel)
private theorem u61_12_8 : Slice9R s61 61 61 12 88 119 := certify9R (by decide +kernel)
private theorem u61_12_9 : Slice9R s61 61 61 12 119 122 := certify9R (by decide +kernel)
private theorem u61_12_10 : Slice9R s61 61 61 12 122 154 := certify9R (by decide +kernel)
private theorem u61_12_11 : Slice9R s61 61 61 12 154 189 := certify9R (by decide +kernel)
private theorem u61_12_12 : Slice9R s61 61 61 12 189 470 := certify9R (by decide +kernel)
private theorem u61_12_13 : Slice9R s61 61 61 12 470 614 := certify9R (by decide +kernel)
private theorem u61_12_14 : Slice9R s61 61 61 12 614 1296 := certify9R (by decide +kernel)
private theorem run61_12 : Slice9R s61 61 61 12 0 1296 := (link9R (link9R (link9R u61_12_0 (link9R u61_12_1 u61_12_2)) (link9R (link9R u61_12_3 u61_12_4) (link9R u61_12_5 u61_12_6))) (link9R (link9R (link9R u61_12_7 u61_12_8) (link9R u61_12_9 u61_12_10)) (link9R (link9R u61_12_11 u61_12_12) (link9R u61_12_13 u61_12_14))))
private theorem u61_13_0 : Slice9R s61 61 61 13 0 15 := certify9R (by decide +kernel)
private theorem u61_13_1 : Slice9R s61 61 61 13 15 17 := certify9R (by decide +kernel)
private theorem u61_13_2 : Slice9R s61 61 61 13 17 19 := certify9R (by decide +kernel)
private theorem u61_13_3 : Slice9R s61 61 61 13 19 21 := certify9R (by decide +kernel)
private theorem u61_13_4 : Slice9R s61 61 61 13 21 48 := certify9R (by decide +kernel)
private theorem u61_13_5 : Slice9R s61 61 61 13 48 50 := certify9R (by decide +kernel)
private theorem u61_13_6 : Slice9R s61 61 61 13 50 52 := certify9R (by decide +kernel)
private theorem u61_13_7 : Slice9R s61 61 61 13 52 54 := certify9R (by decide +kernel)
private theorem u61_13_8 : Slice9R s61 61 61 13 54 83 := certify9R (by decide +kernel)
private theorem u61_13_9 : Slice9R s61 61 61 13 83 86 := certify9R (by decide +kernel)
private theorem u61_13_10 : Slice9R s61 61 61 13 86 88 := certify9R (by decide +kernel)
private theorem u61_13_11 : Slice9R s61 61 61 13 88 120 := certify9R (by decide +kernel)
private theorem u61_13_12 : Slice9R s61 61 61 13 120 154 := certify9R (by decide +kernel)
private theorem u61_13_13 : Slice9R s61 61 61 13 154 189 := certify9R (by decide +kernel)
private theorem u61_13_14 : Slice9R s61 61 61 13 189 363 := certify9R (by decide +kernel)
private theorem u61_13_15 : Slice9R s61 61 61 13 363 506 := certify9R (by decide +kernel)
private theorem u61_13_16 : Slice9R s61 61 61 13 506 1296 := certify9R (by decide +kernel)
private theorem run61_13 : Slice9R s61 61 61 13 0 1296 := (link9R (link9R (link9R (link9R u61_13_0 u61_13_1) (link9R u61_13_2 u61_13_3)) (link9R (link9R u61_13_4 u61_13_5) (link9R u61_13_6 u61_13_7))) (link9R (link9R (link9R u61_13_8 u61_13_9) (link9R u61_13_10 u61_13_11)) (link9R (link9R u61_13_12 u61_13_13) (link9R u61_13_14 (link9R u61_13_15 u61_13_16)))))
private theorem u61_14_0 : Slice9R s61 61 61 14 0 12 := certify9R (by decide +kernel)
private theorem u61_14_1 : Slice9R s61 61 61 14 12 14 := certify9R (by decide +kernel)
private theorem u61_14_2 : Slice9R s61 61 61 14 14 16 := certify9R (by decide +kernel)
private theorem u61_14_3 : Slice9R s61 61 61 14 16 18 := certify9R (by decide +kernel)
private theorem u61_14_4 : Slice9R s61 61 61 14 18 20 := certify9R (by decide +kernel)
private theorem u61_14_5 : Slice9R s61 61 61 14 20 47 := certify9R (by decide +kernel)
private theorem u61_14_6 : Slice9R s61 61 61 14 47 49 := certify9R (by decide +kernel)
private theorem u61_14_7 : Slice9R s61 61 61 14 49 51 := certify9R (by decide +kernel)
private theorem u61_14_8 : Slice9R s61 61 61 14 51 53 := certify9R (by decide +kernel)
private theorem u61_14_9 : Slice9R s61 61 61 14 53 82 := certify9R (by decide +kernel)
private theorem u61_14_10 : Slice9R s61 61 61 14 82 84 := certify9R (by decide +kernel)
private theorem u61_14_11 : Slice9R s61 61 61 14 84 86 := certify9R (by decide +kernel)
private theorem u61_14_12 : Slice9R s61 61 61 14 86 117 := certify9R (by decide +kernel)
private theorem u61_14_13 : Slice9R s61 61 61 14 117 120 := certify9R (by decide +kernel)
private theorem u61_14_14 : Slice9R s61 61 61 14 120 152 := certify9R (by decide +kernel)
private theorem u61_14_15 : Slice9R s61 61 61 14 152 185 := certify9R (by decide +kernel)
private theorem u61_14_16 : Slice9R s61 61 61 14 185 221 := certify9R (by decide +kernel)
private theorem u61_14_17 : Slice9R s61 61 61 14 221 292 := certify9R (by decide +kernel)
private theorem u61_14_18 : Slice9R s61 61 61 14 292 364 := certify9R (by decide +kernel)
private theorem u61_14_19 : Slice9R s61 61 61 14 364 505 := certify9R (by decide +kernel)
private theorem u61_14_20 : Slice9R s61 61 61 14 505 1296 := certify9R (by decide +kernel)
private theorem run61_14 : Slice9R s61 61 61 14 0 1296 := (link9R (link9R (link9R (link9R u61_14_0 u61_14_1) (link9R u61_14_2 (link9R u61_14_3 u61_14_4))) (link9R (link9R u61_14_5 u61_14_6) (link9R u61_14_7 (link9R u61_14_8 u61_14_9)))) (link9R (link9R (link9R u61_14_10 u61_14_11) (link9R u61_14_12 (link9R u61_14_13 u61_14_14))) (link9R (link9R u61_14_15 (link9R u61_14_16 u61_14_17)) (link9R u61_14_18 (link9R u61_14_19 u61_14_20)))))
private theorem u61_15_0 : Slice9R s61 61 61 15 0 11 := certify9R (by decide +kernel)
private theorem u61_15_1 : Slice9R s61 61 61 15 11 13 := certify9R (by decide +kernel)
private theorem u61_15_2 : Slice9R s61 61 61 15 13 15 := certify9R (by decide +kernel)
private theorem u61_15_3 : Slice9R s61 61 61 15 15 17 := certify9R (by decide +kernel)
private theorem u61_15_4 : Slice9R s61 61 61 15 17 42 := certify9R (by decide +kernel)
private theorem u61_15_5 : Slice9R s61 61 61 15 42 47 := certify9R (by decide +kernel)
private theorem u61_15_6 : Slice9R s61 61 61 15 47 49 := certify9R (by decide +kernel)
private theorem u61_15_7 : Slice9R s61 61 61 15 49 51 := certify9R (by decide +kernel)
private theorem u61_15_8 : Slice9R s61 61 61 15 51 80 := certify9R (by decide +kernel)
private theorem u61_15_9 : Slice9R s61 61 61 15 80 83 := certify9R (by decide +kernel)
private theorem u61_15_10 : Slice9R s61 61 61 15 83 85 := certify9R (by decide +kernel)
private theorem u61_15_11 : Slice9R s61 61 61 15 85 116 := certify9R (by decide +kernel)
private theorem u61_15_12 : Slice9R s61 61 61 15 116 119 := certify9R (by decide +kernel)
private theorem u61_15_13 : Slice9R s61 61 61 15 119 151 := certify9R (by decide +kernel)
private theorem u61_15_14 : Slice9R s61 61 61 15 151 184 := certify9R (by decide +kernel)
private theorem u61_15_15 : Slice9R s61 61 61 15 184 221 := certify9R (by decide +kernel)
private theorem u61_15_16 : Slice9R s61 61 61 15 221 292 := certify9R (by decide +kernel)
private theorem u61_15_17 : Slice9R s61 61 61 15 292 398 := certify9R (by decide +kernel)
private theorem u61_15_18 : Slice9R s61 61 61 15 398 1296 := certify9R (by decide +kernel)
private theorem run61_15 : Slice9R s61 61 61 15 0 1296 := (link9R (link9R (link9R (link9R u61_15_0 u61_15_1) (link9R u61_15_2 u61_15_3)) (link9R (link9R u61_15_4 u61_15_5) (link9R u61_15_6 (link9R u61_15_7 u61_15_8)))) (link9R (link9R (link9R u61_15_9 u61_15_10) (link9R u61_15_11 (link9R u61_15_12 u61_15_13))) (link9R (link9R u61_15_14 u61_15_15) (link9R u61_15_16 (link9R u61_15_17 u61_15_18)))))
private theorem u61_16_0 : Slice9R s61 61 61 16 0 10 := certify9R (by decide +kernel)
private theorem u61_16_1 : Slice9R s61 61 61 16 10 12 := certify9R (by decide +kernel)
private theorem u61_16_2 : Slice9R s61 61 61 16 12 14 := certify9R (by decide +kernel)
private theorem u61_16_3 : Slice9R s61 61 61 16 14 16 := certify9R (by decide +kernel)
private theorem u61_16_4 : Slice9R s61 61 61 16 16 44 := certify9R (by decide +kernel)
private theorem u61_16_5 : Slice9R s61 61 61 16 44 47 := certify9R (by decide +kernel)
private theorem u61_16_6 : Slice9R s61 61 61 16 47 49 := certify9R (by decide +kernel)
private theorem u61_16_7 : Slice9R s61 61 61 16 49 79 := certify9R (by decide +kernel)
private theorem u61_16_8 : Slice9R s61 61 61 16 79 82 := certify9R (by decide +kernel)
private theorem u61_16_9 : Slice9R s61 61 61 16 82 84 := certify9R (by decide +kernel)
private theorem u61_16_10 : Slice9R s61 61 61 16 84 115 := certify9R (by decide +kernel)
private theorem u61_16_11 : Slice9R s61 61 61 16 115 118 := certify9R (by decide +kernel)
private theorem u61_16_12 : Slice9R s61 61 61 16 118 151 := certify9R (by decide +kernel)
private theorem u61_16_13 : Slice9R s61 61 61 16 151 185 := certify9R (by decide +kernel)
private theorem u61_16_14 : Slice9R s61 61 61 16 185 253 := certify9R (by decide +kernel)
private theorem u61_16_15 : Slice9R s61 61 61 16 253 326 := certify9R (by decide +kernel)
private theorem u61_16_16 : Slice9R s61 61 61 16 326 469 := certify9R (by decide +kernel)
private theorem u61_16_17 : Slice9R s61 61 61 16 469 1296 := certify9R (by decide +kernel)
private theorem run61_16 : Slice9R s61 61 61 16 0 1296 := (link9R (link9R (link9R (link9R u61_16_0 u61_16_1) (link9R u61_16_2 u61_16_3)) (link9R (link9R u61_16_4 u61_16_5) (link9R u61_16_6 (link9R u61_16_7 u61_16_8)))) (link9R (link9R (link9R u61_16_9 u61_16_10) (link9R u61_16_11 u61_16_12)) (link9R (link9R u61_16_13 u61_16_14) (link9R u61_16_15 (link9R u61_16_16 u61_16_17)))))
private theorem u61_17_0 : Slice9R s61 61 61 17 0 9 := certify9R (by decide +kernel)
private theorem u61_17_1 : Slice9R s61 61 61 17 9 11 := certify9R (by decide +kernel)
private theorem u61_17_2 : Slice9R s61 61 61 17 11 13 := certify9R (by decide +kernel)
private theorem u61_17_3 : Slice9R s61 61 61 17 13 41 := certify9R (by decide +kernel)
private theorem u61_17_4 : Slice9R s61 61 61 17 41 45 := certify9R (by decide +kernel)
private theorem u61_17_5 : Slice9R s61 61 61 17 45 47 := certify9R (by decide +kernel)
private theorem u61_17_6 : Slice9R s61 61 61 17 47 76 := certify9R (by decide +kernel)
private theorem u61_17_7 : Slice9R s61 61 61 17 76 81 := certify9R (by decide +kernel)
private theorem u61_17_8 : Slice9R s61 61 61 17 81 83 := certify9R (by decide +kernel)
private theorem u61_17_9 : Slice9R s61 61 61 17 83 114 := certify9R (by decide +kernel)
private theorem u61_17_10 : Slice9R s61 61 61 17 114 117 := certify9R (by decide +kernel)
private theorem u61_17_11 : Slice9R s61 61 61 17 117 150 := certify9R (by decide +kernel)
private theorem u61_17_12 : Slice9R s61 61 61 17 150 185 := certify9R (by decide +kernel)
private theorem u61_17_13 : Slice9R s61 61 61 17 185 256 := certify9R (by decide +kernel)
private theorem u61_17_14 : Slice9R s61 61 61 17 256 396 := certify9R (by decide +kernel)
private theorem u61_17_15 : Slice9R s61 61 61 17 396 1296 := certify9R (by decide +kernel)
private theorem run61_17 : Slice9R s61 61 61 17 0 1296 := (link9R (link9R (link9R (link9R u61_17_0 u61_17_1) (link9R u61_17_2 u61_17_3)) (link9R (link9R u61_17_4 u61_17_5) (link9R u61_17_6 u61_17_7))) (link9R (link9R (link9R u61_17_8 u61_17_9) (link9R u61_17_10 u61_17_11)) (link9R (link9R u61_17_12 u61_17_13) (link9R u61_17_14 u61_17_15))))
private theorem u61_18_0 : Slice9R s61 61 61 18 0 8 := certify9R (by decide +kernel)
private theorem u61_18_1 : Slice9R s61 61 61 18 8 11 := certify9R (by decide +kernel)
private theorem u61_18_2 : Slice9R s61 61 61 18 11 13 := certify9R (by decide +kernel)
private theorem u61_18_3 : Slice9R s61 61 61 18 13 43 := certify9R (by decide +kernel)
private theorem u61_18_4 : Slice9R s61 61 61 18 43 46 := certify9R (by decide +kernel)
private theorem u61_18_5 : Slice9R s61 61 61 18 46 48 := certify9R (by decide +kernel)
private theorem u61_18_6 : Slice9R s61 61 61 18 48 78 := certify9R (by decide +kernel)
private theorem u61_18_7 : Slice9R s61 61 61 18 78 81 := certify9R (by decide +kernel)
private theorem u61_18_8 : Slice9R s61 61 61 18 81 112 := certify9R (by decide +kernel)
private theorem u61_18_9 : Slice9R s61 61 61 18 112 116 := certify9R (by decide +kernel)
private theorem u61_18_10 : Slice9R s61 61 61 18 116 150 := certify9R (by decide +kernel)
private theorem u61_18_11 : Slice9R s61 61 61 18 150 220 := certify9R (by decide +kernel)
private theorem u61_18_12 : Slice9R s61 61 61 18 220 326 := certify9R (by decide +kernel)
private theorem u61_18_13 : Slice9R s61 61 61 18 326 1296 := certify9R (by decide +kernel)
private theorem run61_18 : Slice9R s61 61 61 18 0 1296 := (link9R (link9R (link9R u61_18_0 (link9R u61_18_1 u61_18_2)) (link9R (link9R u61_18_3 u61_18_4) (link9R u61_18_5 u61_18_6))) (link9R (link9R u61_18_7 (link9R u61_18_8 u61_18_9)) (link9R (link9R u61_18_10 u61_18_11) (link9R u61_18_12 u61_18_13))))
private theorem u61_19_0 : Slice9R s61 61 61 19 0 8 := certify9R (by decide +kernel)
private theorem u61_19_1 : Slice9R s61 61 61 19 8 10 := certify9R (by decide +kernel)
private theorem u61_19_2 : Slice9R s61 61 61 19 10 12 := certify9R (by decide +kernel)
private theorem u61_19_3 : Slice9R s61 61 61 19 12 42 := certify9R (by decide +kernel)
private theorem u61_19_4 : Slice9R s61 61 61 19 42 45 := certify9R (by decide +kernel)
private theorem u61_19_5 : Slice9R s61 61 61 19 45 47 := certify9R (by decide +kernel)
private theorem u61_19_6 : Slice9R s61 61 61 19 47 78 := certify9R (by decide +kernel)
private theorem u61_19_7 : Slice9R s61 61 61 19 78 81 := certify9R (by decide +kernel)
private theorem u61_19_8 : Slice9R s61 61 61 19 81 114 := certify9R (by decide +kernel)
private theorem u61_19_9 : Slice9R s61 61 61 19 114 149 := certify9R (by decide +kernel)
private theorem u61_19_10 : Slice9R s61 61 61 19 149 252 := certify9R (by decide +kernel)
private theorem u61_19_11 : Slice9R s61 61 61 19 252 1296 := certify9R (by decide +kernel)
private theorem run61_19 : Slice9R s61 61 61 19 0 1296 := (link9R (link9R (link9R u61_19_0 (link9R u61_19_1 u61_19_2)) (link9R u61_19_3 (link9R u61_19_4 u61_19_5))) (link9R (link9R u61_19_6 (link9R u61_19_7 u61_19_8)) (link9R u61_19_9 (link9R u61_19_10 u61_19_11))))
private theorem u61_20_0 : Slice9R s61 61 61 20 0 8 := certify9R (by decide +kernel)
private theorem u61_20_1 : Slice9R s61 61 61 20 8 10 := certify9R (by decide +kernel)
private theorem u61_20_2 : Slice9R s61 61 61 20 10 40 := certify9R (by decide +kernel)
private theorem u61_20_3 : Slice9R s61 61 61 20 40 44 := certify9R (by decide +kernel)
private theorem u61_20_4 : Slice9R s61 61 61 20 44 46 := certify9R (by decide +kernel)
private theorem u61_20_5 : Slice9R s61 61 61 20 46 78 := certify9R (by decide +kernel)
private theorem u61_20_6 : Slice9R s61 61 61 20 78 111 := certify9R (by decide +kernel)
private theorem u61_20_7 : Slice9R s61 61 61 20 111 148 := certify9R (by decide +kernel)
private theorem u61_20_8 : Slice9R s61 61 61 20 148 288 := certify9R (by decide +kernel)
private theorem u61_20_9 : Slice9R s61 61 61 20 288 1296 := certify9R (by decide +kernel)
private theorem run61_20 : Slice9R s61 61 61 20 0 1296 := (link9R (link9R (link9R u61_20_0 u61_20_1) (link9R u61_20_2 (link9R u61_20_3 u61_20_4))) (link9R (link9R u61_20_5 u61_20_6) (link9R u61_20_7 (link9R u61_20_8 u61_20_9))))
private theorem u61_21_0 : Slice9R s61 61 61 21 0 8 := certify9R (by decide +kernel)
private theorem u61_21_1 : Slice9R s61 61 61 21 8 10 := certify9R (by decide +kernel)
private theorem u61_21_2 : Slice9R s61 61 61 21 10 42 := certify9R (by decide +kernel)
private theorem u61_21_3 : Slice9R s61 61 61 21 42 45 := certify9R (by decide +kernel)
private theorem u61_21_4 : Slice9R s61 61 61 21 45 78 := certify9R (by decide +kernel)
private theorem u61_21_5 : Slice9R s61 61 61 21 78 113 := certify9R (by decide +kernel)
private theorem u61_21_6 : Slice9R s61 61 61 21 113 218 := certify9R (by decide +kernel)
private theorem u61_21_7 : Slice9R s61 61 61 21 218 1296 := certify9R (by decide +kernel)
private theorem run61_21 : Slice9R s61 61 61 21 0 1296 := (link9R (link9R (link9R u61_21_0 u61_21_1) (link9R u61_21_2 u61_21_3)) (link9R (link9R u61_21_4 u61_21_5) (link9R u61_21_6 u61_21_7)))
private theorem u61_22_0 : Slice9R s61 61 61 22 0 7 := certify9R (by decide +kernel)
private theorem u61_22_1 : Slice9R s61 61 61 22 7 10 := certify9R (by decide +kernel)
private theorem u61_22_2 : Slice9R s61 61 61 22 10 42 := certify9R (by decide +kernel)
private theorem u61_22_3 : Slice9R s61 61 61 22 42 74 := certify9R (by decide +kernel)
private theorem u61_22_4 : Slice9R s61 61 61 22 74 111 := certify9R (by decide +kernel)
private theorem u61_22_5 : Slice9R s61 61 61 22 111 252 := certify9R (by decide +kernel)
private theorem u61_22_6 : Slice9R s61 61 61 22 252 1296 := certify9R (by decide +kernel)
private theorem run61_22 : Slice9R s61 61 61 22 0 1296 := (link9R (link9R u61_22_0 (link9R u61_22_1 u61_22_2)) (link9R (link9R u61_22_3 u61_22_4) (link9R u61_22_5 u61_22_6)))
private theorem u61_23_0 : Slice9R s61 61 61 23 0 7 := certify9R (by decide +kernel)
private theorem u61_23_1 : Slice9R s61 61 61 23 7 9 := certify9R (by decide +kernel)
private theorem u61_23_2 : Slice9R s61 61 61 23 9 42 := certify9R (by decide +kernel)
private theorem u61_23_3 : Slice9R s61 61 61 23 42 77 := certify9R (by decide +kernel)
private theorem u61_23_4 : Slice9R s61 61 61 23 77 253 := certify9R (by decide +kernel)
private theorem u61_23_5 : Slice9R s61 61 61 23 253 1296 := certify9R (by decide +kernel)
private theorem run61_23 : Slice9R s61 61 61 23 0 1296 := (link9R (link9R u61_23_0 (link9R u61_23_1 u61_23_2)) (link9R u61_23_3 (link9R u61_23_4 u61_23_5)))
private theorem u61_24_0 : Slice9R s61 61 61 24 0 7 := certify9R (by decide +kernel)
private theorem u61_24_1 : Slice9R s61 61 61 24 7 40 := certify9R (by decide +kernel)
private theorem u61_24_2 : Slice9R s61 61 61 24 40 76 := certify9R (by decide +kernel)
private theorem u61_24_3 : Slice9R s61 61 61 24 76 1296 := certify9R (by decide +kernel)
private theorem run61_24 : Slice9R s61 61 61 24 0 1296 := (link9R (link9R u61_24_0 u61_24_1) (link9R u61_24_2 u61_24_3))
private theorem u61_25_0 : Slice9R s61 61 61 25 0 7 := certify9R (by decide +kernel)
private theorem u61_25_1 : Slice9R s61 61 61 25 7 73 := certify9R (by decide +kernel)
private theorem u61_25_2 : Slice9R s61 61 61 25 73 1296 := certify9R (by decide +kernel)
private theorem run61_25 : Slice9R s61 61 61 25 0 1296 := (link9R u61_25_0 (link9R u61_25_1 u61_25_2))
private theorem u61_26_0 : Slice9R s61 61 61 26 0 38 := certify9R (by decide +kernel)
private theorem u61_26_1 : Slice9R s61 61 61 26 38 1296 := certify9R (by decide +kernel)
private theorem run61_26 : Slice9R s61 61 61 26 0 1296 := (link9R u61_26_0 u61_26_1)
private theorem u61_27_0 : Slice9R s61 61 61 27 0 73 := certify9R (by decide +kernel)
private theorem u61_27_1 : Slice9R s61 61 61 27 73 1296 := certify9R (by decide +kernel)
private theorem run61_27 : Slice9R s61 61 61 27 0 1296 := (link9R u61_27_0 u61_27_1)
private theorem u61_28_0 : Slice9R s61 61 61 28 0 1296 := certify9R (by decide +kernel)
private theorem run61_28 : Slice9R s61 61 61 28 0 1296 := u61_28_0
private theorem u61_29_0 : Slice9R s61 61 61 29 0 1296 := certify9R (by decide +kernel)
private theorem run61_29 : Slice9R s61 61 61 29 0 1296 := u61_29_0
private theorem u61_30_0 : Slice9R s61 61 61 30 0 1296 := certify9R (by decide +kernel)
private theorem run61_30 : Slice9R s61 61 61 30 0 1296 := u61_30_0
private theorem u61_31_0 : Slice9R s61 61 61 31 0 1296 := certify9R (by decide +kernel)
private theorem run61_31 : Slice9R s61 61 61 31 0 1296 := u61_31_0
private theorem u61_32_0 : Slice9R s61 61 61 32 0 1296 := certify9R (by decide +kernel)
private theorem run61_32 : Slice9R s61 61 61 32 0 1296 := u61_32_0
theorem full61 : Full9R s61 61 61 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run61_7
  by_cases e8 : q = 8
  · subst q; exact run61_8
  by_cases e9 : q = 9
  · subst q; exact run61_9
  by_cases e10 : q = 10
  · subst q; exact run61_10
  by_cases e11 : q = 11
  · subst q; exact run61_11
  by_cases e12 : q = 12
  · subst q; exact run61_12
  by_cases e13 : q = 13
  · subst q; exact run61_13
  by_cases e14 : q = 14
  · subst q; exact run61_14
  by_cases e15 : q = 15
  · subst q; exact run61_15
  by_cases e16 : q = 16
  · subst q; exact run61_16
  by_cases e17 : q = 17
  · subst q; exact run61_17
  by_cases e18 : q = 18
  · subst q; exact run61_18
  by_cases e19 : q = 19
  · subst q; exact run61_19
  by_cases e20 : q = 20
  · subst q; exact run61_20
  by_cases e21 : q = 21
  · subst q; exact run61_21
  by_cases e22 : q = 22
  · subst q; exact run61_22
  by_cases e23 : q = 23
  · subst q; exact run61_23
  by_cases e24 : q = 24
  · subst q; exact run61_24
  by_cases e25 : q = 25
  · subst q; exact run61_25
  by_cases e26 : q = 26
  · subst q; exact run61_26
  by_cases e27 : q = 27
  · subst q; exact run61_27
  by_cases e28 : q = 28
  · subst q; exact run61_28
  by_cases e29 : q = 29
  · subst q; exact run61_29
  by_cases e30 : q = 30
  · subst q; exact run61_30
  by_cases e31 : q = 31
  · subst q; exact run61_31
  by_cases e32 : q = 32
  · subst q; exact run61_32
  omega
end E612.Odd.Keel.Low
