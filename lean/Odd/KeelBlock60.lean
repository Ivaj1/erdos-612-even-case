import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s60 : Stream := keelInput% 60 60 ".lake/keel/60-60.bin"
theorem grid60 : grid 60 = true := by decide +kernel
theorem page60 : pages s60 60 60 = true := by decide +kernel
theorem cap60 : SharpR s60 60 60 := by unfold SharpR; decide +kernel
private theorem u60_7_0 : Slice9R s60 60 60 7 0 1296 := certify9R (by decide +kernel)
private theorem run60_7 : Slice9R s60 60 60 7 0 1296 := u60_7_0
private theorem u60_8_0 : Slice9R s60 60 60 8 0 1296 := certify9R (by decide +kernel)
private theorem run60_8 : Slice9R s60 60 60 8 0 1296 := u60_8_0
private theorem u60_9_0 : Slice9R s60 60 60 9 0 60 := certify9R (by decide +kernel)
private theorem u60_9_1 : Slice9R s60 60 60 9 60 830 := certify9R (by decide +kernel)
private theorem u60_9_2 : Slice9R s60 60 60 9 830 1296 := certify9R (by decide +kernel)
private theorem run60_9 : Slice9R s60 60 60 9 0 1296 := (link9R u60_9_0 (link9R u60_9_1 u60_9_2))
private theorem u60_10_0 : Slice9R s60 60 60 10 0 24 := certify9R (by decide +kernel)
private theorem u60_10_1 : Slice9R s60 60 60 10 24 29 := certify9R (by decide +kernel)
private theorem u60_10_2 : Slice9R s60 60 60 10 29 58 := certify9R (by decide +kernel)
private theorem u60_10_3 : Slice9R s60 60 60 10 58 89 := certify9R (by decide +kernel)
private theorem u60_10_4 : Slice9R s60 60 60 10 89 94 := certify9R (by decide +kernel)
private theorem u60_10_5 : Slice9R s60 60 60 10 94 128 := certify9R (by decide +kernel)
private theorem u60_10_6 : Slice9R s60 60 60 10 128 685 := certify9R (by decide +kernel)
private theorem u60_10_7 : Slice9R s60 60 60 10 685 1008 := certify9R (by decide +kernel)
private theorem u60_10_8 : Slice9R s60 60 60 10 1008 1296 := certify9R (by decide +kernel)
private theorem run60_10 : Slice9R s60 60 60 10 0 1296 := (link9R (link9R (link9R u60_10_0 u60_10_1) (link9R u60_10_2 u60_10_3)) (link9R (link9R u60_10_4 u60_10_5) (link9R u60_10_6 (link9R u60_10_7 u60_10_8))))
private theorem u60_11_0 : Slice9R s60 60 60 11 0 20 := certify9R (by decide +kernel)
private theorem u60_11_1 : Slice9R s60 60 60 11 20 24 := certify9R (by decide +kernel)
private theorem u60_11_2 : Slice9R s60 60 60 11 24 51 := certify9R (by decide +kernel)
private theorem u60_11_3 : Slice9R s60 60 60 11 51 55 := certify9R (by decide +kernel)
private theorem u60_11_4 : Slice9R s60 60 60 11 55 59 := certify9R (by decide +kernel)
private theorem u60_11_5 : Slice9R s60 60 60 11 59 88 := certify9R (by decide +kernel)
private theorem u60_11_6 : Slice9R s60 60 60 11 88 92 := certify9R (by decide +kernel)
private theorem u60_11_7 : Slice9R s60 60 60 11 92 123 := certify9R (by decide +kernel)
private theorem u60_11_8 : Slice9R s60 60 60 11 123 156 := certify9R (by decide +kernel)
private theorem u60_11_9 : Slice9R s60 60 60 11 156 436 := certify9R (by decide +kernel)
private theorem u60_11_10 : Slice9R s60 60 60 11 436 615 := certify9R (by decide +kernel)
private theorem u60_11_11 : Slice9R s60 60 60 11 615 865 := certify9R (by decide +kernel)
private theorem u60_11_12 : Slice9R s60 60 60 11 865 1296 := certify9R (by decide +kernel)
private theorem run60_11 : Slice9R s60 60 60 11 0 1296 := (link9R (link9R (link9R u60_11_0 (link9R u60_11_1 u60_11_2)) (link9R u60_11_3 (link9R u60_11_4 u60_11_5))) (link9R (link9R u60_11_6 (link9R u60_11_7 u60_11_8)) (link9R (link9R u60_11_9 u60_11_10) (link9R u60_11_11 u60_11_12))))
private theorem u60_12_0 : Slice9R s60 60 60 12 0 17 := certify9R (by decide +kernel)
private theorem u60_12_1 : Slice9R s60 60 60 12 17 20 := certify9R (by decide +kernel)
private theorem u60_12_2 : Slice9R s60 60 60 12 20 23 := certify9R (by decide +kernel)
private theorem u60_12_3 : Slice9R s60 60 60 12 23 50 := certify9R (by decide +kernel)
private theorem u60_12_4 : Slice9R s60 60 60 12 50 53 := certify9R (by decide +kernel)
private theorem u60_12_5 : Slice9R s60 60 60 12 53 56 := certify9R (by decide +kernel)
private theorem u60_12_6 : Slice9R s60 60 60 12 56 85 := certify9R (by decide +kernel)
private theorem u60_12_7 : Slice9R s60 60 60 12 85 88 := certify9R (by decide +kernel)
private theorem u60_12_8 : Slice9R s60 60 60 12 88 119 := certify9R (by decide +kernel)
private theorem u60_12_9 : Slice9R s60 60 60 12 119 123 := certify9R (by decide +kernel)
private theorem u60_12_10 : Slice9R s60 60 60 12 123 156 := certify9R (by decide +kernel)
private theorem u60_12_11 : Slice9R s60 60 60 12 156 294 := certify9R (by decide +kernel)
private theorem u60_12_12 : Slice9R s60 60 60 12 294 540 := certify9R (by decide +kernel)
private theorem u60_12_13 : Slice9R s60 60 60 12 540 757 := certify9R (by decide +kernel)
private theorem u60_12_14 : Slice9R s60 60 60 12 757 1296 := certify9R (by decide +kernel)
private theorem run60_12 : Slice9R s60 60 60 12 0 1296 := (link9R (link9R (link9R u60_12_0 (link9R u60_12_1 u60_12_2)) (link9R (link9R u60_12_3 u60_12_4) (link9R u60_12_5 u60_12_6))) (link9R (link9R (link9R u60_12_7 u60_12_8) (link9R u60_12_9 u60_12_10)) (link9R (link9R u60_12_11 u60_12_12) (link9R u60_12_13 u60_12_14))))
private theorem u60_13_0 : Slice9R s60 60 60 13 0 15 := certify9R (by decide +kernel)
private theorem u60_13_1 : Slice9R s60 60 60 13 15 17 := certify9R (by decide +kernel)
private theorem u60_13_2 : Slice9R s60 60 60 13 17 19 := certify9R (by decide +kernel)
private theorem u60_13_3 : Slice9R s60 60 60 13 19 21 := certify9R (by decide +kernel)
private theorem u60_13_4 : Slice9R s60 60 60 13 21 48 := certify9R (by decide +kernel)
private theorem u60_13_5 : Slice9R s60 60 60 13 48 50 := certify9R (by decide +kernel)
private theorem u60_13_6 : Slice9R s60 60 60 13 50 52 := certify9R (by decide +kernel)
private theorem u60_13_7 : Slice9R s60 60 60 13 52 54 := certify9R (by decide +kernel)
private theorem u60_13_8 : Slice9R s60 60 60 13 54 84 := certify9R (by decide +kernel)
private theorem u60_13_9 : Slice9R s60 60 60 13 84 86 := certify9R (by decide +kernel)
private theorem u60_13_10 : Slice9R s60 60 60 13 86 88 := certify9R (by decide +kernel)
private theorem u60_13_11 : Slice9R s60 60 60 13 88 120 := certify9R (by decide +kernel)
private theorem u60_13_12 : Slice9R s60 60 60 13 120 154 := certify9R (by decide +kernel)
private theorem u60_13_13 : Slice9R s60 60 60 13 154 189 := certify9R (by decide +kernel)
private theorem u60_13_14 : Slice9R s60 60 60 13 189 363 := certify9R (by decide +kernel)
private theorem u60_13_15 : Slice9R s60 60 60 13 363 540 := certify9R (by decide +kernel)
private theorem u60_13_16 : Slice9R s60 60 60 13 540 1296 := certify9R (by decide +kernel)
private theorem run60_13 : Slice9R s60 60 60 13 0 1296 := (link9R (link9R (link9R (link9R u60_13_0 u60_13_1) (link9R u60_13_2 u60_13_3)) (link9R (link9R u60_13_4 u60_13_5) (link9R u60_13_6 u60_13_7))) (link9R (link9R (link9R u60_13_8 u60_13_9) (link9R u60_13_10 u60_13_11)) (link9R (link9R u60_13_12 u60_13_13) (link9R u60_13_14 (link9R u60_13_15 u60_13_16)))))
private theorem u60_14_0 : Slice9R s60 60 60 14 0 12 := certify9R (by decide +kernel)
private theorem u60_14_1 : Slice9R s60 60 60 14 12 14 := certify9R (by decide +kernel)
private theorem u60_14_2 : Slice9R s60 60 60 14 14 16 := certify9R (by decide +kernel)
private theorem u60_14_3 : Slice9R s60 60 60 14 16 18 := certify9R (by decide +kernel)
private theorem u60_14_4 : Slice9R s60 60 60 14 18 20 := certify9R (by decide +kernel)
private theorem u60_14_5 : Slice9R s60 60 60 14 20 47 := certify9R (by decide +kernel)
private theorem u60_14_6 : Slice9R s60 60 60 14 47 49 := certify9R (by decide +kernel)
private theorem u60_14_7 : Slice9R s60 60 60 14 49 51 := certify9R (by decide +kernel)
private theorem u60_14_8 : Slice9R s60 60 60 14 51 53 := certify9R (by decide +kernel)
private theorem u60_14_9 : Slice9R s60 60 60 14 53 82 := certify9R (by decide +kernel)
private theorem u60_14_10 : Slice9R s60 60 60 14 82 84 := certify9R (by decide +kernel)
private theorem u60_14_11 : Slice9R s60 60 60 14 84 86 := certify9R (by decide +kernel)
private theorem u60_14_12 : Slice9R s60 60 60 14 86 117 := certify9R (by decide +kernel)
private theorem u60_14_13 : Slice9R s60 60 60 14 117 120 := certify9R (by decide +kernel)
private theorem u60_14_14 : Slice9R s60 60 60 14 120 152 := certify9R (by decide +kernel)
private theorem u60_14_15 : Slice9R s60 60 60 14 152 186 := certify9R (by decide +kernel)
private theorem u60_14_16 : Slice9R s60 60 60 14 186 222 := certify9R (by decide +kernel)
private theorem u60_14_17 : Slice9R s60 60 60 14 222 293 := certify9R (by decide +kernel)
private theorem u60_14_18 : Slice9R s60 60 60 14 293 397 := certify9R (by decide +kernel)
private theorem u60_14_19 : Slice9R s60 60 60 14 397 540 := certify9R (by decide +kernel)
private theorem u60_14_20 : Slice9R s60 60 60 14 540 1296 := certify9R (by decide +kernel)
private theorem run60_14 : Slice9R s60 60 60 14 0 1296 := (link9R (link9R (link9R (link9R u60_14_0 u60_14_1) (link9R u60_14_2 (link9R u60_14_3 u60_14_4))) (link9R (link9R u60_14_5 u60_14_6) (link9R u60_14_7 (link9R u60_14_8 u60_14_9)))) (link9R (link9R (link9R u60_14_10 u60_14_11) (link9R u60_14_12 (link9R u60_14_13 u60_14_14))) (link9R (link9R u60_14_15 (link9R u60_14_16 u60_14_17)) (link9R u60_14_18 (link9R u60_14_19 u60_14_20)))))
private theorem u60_15_0 : Slice9R s60 60 60 15 0 11 := certify9R (by decide +kernel)
private theorem u60_15_1 : Slice9R s60 60 60 15 11 13 := certify9R (by decide +kernel)
private theorem u60_15_2 : Slice9R s60 60 60 15 13 15 := certify9R (by decide +kernel)
private theorem u60_15_3 : Slice9R s60 60 60 15 15 17 := certify9R (by decide +kernel)
private theorem u60_15_4 : Slice9R s60 60 60 15 17 43 := certify9R (by decide +kernel)
private theorem u60_15_5 : Slice9R s60 60 60 15 43 47 := certify9R (by decide +kernel)
private theorem u60_15_6 : Slice9R s60 60 60 15 47 49 := certify9R (by decide +kernel)
private theorem u60_15_7 : Slice9R s60 60 60 15 49 51 := certify9R (by decide +kernel)
private theorem u60_15_8 : Slice9R s60 60 60 15 51 80 := certify9R (by decide +kernel)
private theorem u60_15_9 : Slice9R s60 60 60 15 80 83 := certify9R (by decide +kernel)
private theorem u60_15_10 : Slice9R s60 60 60 15 83 85 := certify9R (by decide +kernel)
private theorem u60_15_11 : Slice9R s60 60 60 15 85 116 := certify9R (by decide +kernel)
private theorem u60_15_12 : Slice9R s60 60 60 15 116 119 := certify9R (by decide +kernel)
private theorem u60_15_13 : Slice9R s60 60 60 15 119 151 := certify9R (by decide +kernel)
private theorem u60_15_14 : Slice9R s60 60 60 15 151 184 := certify9R (by decide +kernel)
private theorem u60_15_15 : Slice9R s60 60 60 15 184 221 := certify9R (by decide +kernel)
private theorem u60_15_16 : Slice9R s60 60 60 15 221 292 := certify9R (by decide +kernel)
private theorem u60_15_17 : Slice9R s60 60 60 15 292 398 := certify9R (by decide +kernel)
private theorem u60_15_18 : Slice9R s60 60 60 15 398 1296 := certify9R (by decide +kernel)
private theorem run60_15 : Slice9R s60 60 60 15 0 1296 := (link9R (link9R (link9R (link9R u60_15_0 u60_15_1) (link9R u60_15_2 u60_15_3)) (link9R (link9R u60_15_4 u60_15_5) (link9R u60_15_6 (link9R u60_15_7 u60_15_8)))) (link9R (link9R (link9R u60_15_9 u60_15_10) (link9R u60_15_11 (link9R u60_15_12 u60_15_13))) (link9R (link9R u60_15_14 u60_15_15) (link9R u60_15_16 (link9R u60_15_17 u60_15_18)))))
private theorem u60_16_0 : Slice9R s60 60 60 16 0 10 := certify9R (by decide +kernel)
private theorem u60_16_1 : Slice9R s60 60 60 16 10 12 := certify9R (by decide +kernel)
private theorem u60_16_2 : Slice9R s60 60 60 16 12 14 := certify9R (by decide +kernel)
private theorem u60_16_3 : Slice9R s60 60 60 16 14 16 := certify9R (by decide +kernel)
private theorem u60_16_4 : Slice9R s60 60 60 16 16 44 := certify9R (by decide +kernel)
private theorem u60_16_5 : Slice9R s60 60 60 16 44 47 := certify9R (by decide +kernel)
private theorem u60_16_6 : Slice9R s60 60 60 16 47 49 := certify9R (by decide +kernel)
private theorem u60_16_7 : Slice9R s60 60 60 16 49 79 := certify9R (by decide +kernel)
private theorem u60_16_8 : Slice9R s60 60 60 16 79 82 := certify9R (by decide +kernel)
private theorem u60_16_9 : Slice9R s60 60 60 16 82 84 := certify9R (by decide +kernel)
private theorem u60_16_10 : Slice9R s60 60 60 16 84 115 := certify9R (by decide +kernel)
private theorem u60_16_11 : Slice9R s60 60 60 16 115 118 := certify9R (by decide +kernel)
private theorem u60_16_12 : Slice9R s60 60 60 16 118 151 := certify9R (by decide +kernel)
private theorem u60_16_13 : Slice9R s60 60 60 16 151 185 := certify9R (by decide +kernel)
private theorem u60_16_14 : Slice9R s60 60 60 16 185 253 := certify9R (by decide +kernel)
private theorem u60_16_15 : Slice9R s60 60 60 16 253 326 := certify9R (by decide +kernel)
private theorem u60_16_16 : Slice9R s60 60 60 16 326 469 := certify9R (by decide +kernel)
private theorem u60_16_17 : Slice9R s60 60 60 16 469 1296 := certify9R (by decide +kernel)
private theorem run60_16 : Slice9R s60 60 60 16 0 1296 := (link9R (link9R (link9R (link9R u60_16_0 u60_16_1) (link9R u60_16_2 u60_16_3)) (link9R (link9R u60_16_4 u60_16_5) (link9R u60_16_6 (link9R u60_16_7 u60_16_8)))) (link9R (link9R (link9R u60_16_9 u60_16_10) (link9R u60_16_11 u60_16_12)) (link9R (link9R u60_16_13 u60_16_14) (link9R u60_16_15 (link9R u60_16_16 u60_16_17)))))
private theorem u60_17_0 : Slice9R s60 60 60 17 0 9 := certify9R (by decide +kernel)
private theorem u60_17_1 : Slice9R s60 60 60 17 9 11 := certify9R (by decide +kernel)
private theorem u60_17_2 : Slice9R s60 60 60 17 11 13 := certify9R (by decide +kernel)
private theorem u60_17_3 : Slice9R s60 60 60 17 13 41 := certify9R (by decide +kernel)
private theorem u60_17_4 : Slice9R s60 60 60 17 41 45 := certify9R (by decide +kernel)
private theorem u60_17_5 : Slice9R s60 60 60 17 45 47 := certify9R (by decide +kernel)
private theorem u60_17_6 : Slice9R s60 60 60 17 47 77 := certify9R (by decide +kernel)
private theorem u60_17_7 : Slice9R s60 60 60 17 77 81 := certify9R (by decide +kernel)
private theorem u60_17_8 : Slice9R s60 60 60 17 81 83 := certify9R (by decide +kernel)
private theorem u60_17_9 : Slice9R s60 60 60 17 83 114 := certify9R (by decide +kernel)
private theorem u60_17_10 : Slice9R s60 60 60 17 114 117 := certify9R (by decide +kernel)
private theorem u60_17_11 : Slice9R s60 60 60 17 117 150 := certify9R (by decide +kernel)
private theorem u60_17_12 : Slice9R s60 60 60 17 150 185 := certify9R (by decide +kernel)
private theorem u60_17_13 : Slice9R s60 60 60 17 185 256 := certify9R (by decide +kernel)
private theorem u60_17_14 : Slice9R s60 60 60 17 256 396 := certify9R (by decide +kernel)
private theorem u60_17_15 : Slice9R s60 60 60 17 396 1296 := certify9R (by decide +kernel)
private theorem run60_17 : Slice9R s60 60 60 17 0 1296 := (link9R (link9R (link9R (link9R u60_17_0 u60_17_1) (link9R u60_17_2 u60_17_3)) (link9R (link9R u60_17_4 u60_17_5) (link9R u60_17_6 u60_17_7))) (link9R (link9R (link9R u60_17_8 u60_17_9) (link9R u60_17_10 u60_17_11)) (link9R (link9R u60_17_12 u60_17_13) (link9R u60_17_14 u60_17_15))))
private theorem u60_18_0 : Slice9R s60 60 60 18 0 9 := certify9R (by decide +kernel)
private theorem u60_18_1 : Slice9R s60 60 60 18 9 11 := certify9R (by decide +kernel)
private theorem u60_18_2 : Slice9R s60 60 60 18 11 13 := certify9R (by decide +kernel)
private theorem u60_18_3 : Slice9R s60 60 60 18 13 43 := certify9R (by decide +kernel)
private theorem u60_18_4 : Slice9R s60 60 60 18 43 46 := certify9R (by decide +kernel)
private theorem u60_18_5 : Slice9R s60 60 60 18 46 48 := certify9R (by decide +kernel)
private theorem u60_18_6 : Slice9R s60 60 60 18 48 78 := certify9R (by decide +kernel)
private theorem u60_18_7 : Slice9R s60 60 60 18 78 81 := certify9R (by decide +kernel)
private theorem u60_18_8 : Slice9R s60 60 60 18 81 112 := certify9R (by decide +kernel)
private theorem u60_18_9 : Slice9R s60 60 60 18 112 116 := certify9R (by decide +kernel)
private theorem u60_18_10 : Slice9R s60 60 60 18 116 150 := certify9R (by decide +kernel)
private theorem u60_18_11 : Slice9R s60 60 60 18 150 220 := certify9R (by decide +kernel)
private theorem u60_18_12 : Slice9R s60 60 60 18 220 360 := certify9R (by decide +kernel)
private theorem u60_18_13 : Slice9R s60 60 60 18 360 1296 := certify9R (by decide +kernel)
private theorem run60_18 : Slice9R s60 60 60 18 0 1296 := (link9R (link9R (link9R u60_18_0 (link9R u60_18_1 u60_18_2)) (link9R (link9R u60_18_3 u60_18_4) (link9R u60_18_5 u60_18_6))) (link9R (link9R u60_18_7 (link9R u60_18_8 u60_18_9)) (link9R (link9R u60_18_10 u60_18_11) (link9R u60_18_12 u60_18_13))))
private theorem u60_19_0 : Slice9R s60 60 60 19 0 8 := certify9R (by decide +kernel)
private theorem u60_19_1 : Slice9R s60 60 60 19 8 10 := certify9R (by decide +kernel)
private theorem u60_19_2 : Slice9R s60 60 60 19 10 12 := certify9R (by decide +kernel)
private theorem u60_19_3 : Slice9R s60 60 60 19 12 42 := certify9R (by decide +kernel)
private theorem u60_19_4 : Slice9R s60 60 60 19 42 45 := certify9R (by decide +kernel)
private theorem u60_19_5 : Slice9R s60 60 60 19 45 47 := certify9R (by decide +kernel)
private theorem u60_19_6 : Slice9R s60 60 60 19 47 78 := certify9R (by decide +kernel)
private theorem u60_19_7 : Slice9R s60 60 60 19 78 81 := certify9R (by decide +kernel)
private theorem u60_19_8 : Slice9R s60 60 60 19 81 114 := certify9R (by decide +kernel)
private theorem u60_19_9 : Slice9R s60 60 60 19 114 149 := certify9R (by decide +kernel)
private theorem u60_19_10 : Slice9R s60 60 60 19 149 253 := certify9R (by decide +kernel)
private theorem u60_19_11 : Slice9R s60 60 60 19 253 1296 := certify9R (by decide +kernel)
private theorem run60_19 : Slice9R s60 60 60 19 0 1296 := (link9R (link9R (link9R u60_19_0 (link9R u60_19_1 u60_19_2)) (link9R u60_19_3 (link9R u60_19_4 u60_19_5))) (link9R (link9R u60_19_6 (link9R u60_19_7 u60_19_8)) (link9R u60_19_9 (link9R u60_19_10 u60_19_11))))
private theorem u60_20_0 : Slice9R s60 60 60 20 0 8 := certify9R (by decide +kernel)
private theorem u60_20_1 : Slice9R s60 60 60 20 8 10 := certify9R (by decide +kernel)
private theorem u60_20_2 : Slice9R s60 60 60 20 10 40 := certify9R (by decide +kernel)
private theorem u60_20_3 : Slice9R s60 60 60 20 40 44 := certify9R (by decide +kernel)
private theorem u60_20_4 : Slice9R s60 60 60 20 44 46 := certify9R (by decide +kernel)
private theorem u60_20_5 : Slice9R s60 60 60 20 46 78 := certify9R (by decide +kernel)
private theorem u60_20_6 : Slice9R s60 60 60 20 78 111 := certify9R (by decide +kernel)
private theorem u60_20_7 : Slice9R s60 60 60 20 111 148 := certify9R (by decide +kernel)
private theorem u60_20_8 : Slice9R s60 60 60 20 148 288 := certify9R (by decide +kernel)
private theorem u60_20_9 : Slice9R s60 60 60 20 288 1296 := certify9R (by decide +kernel)
private theorem run60_20 : Slice9R s60 60 60 20 0 1296 := (link9R (link9R (link9R u60_20_0 u60_20_1) (link9R u60_20_2 (link9R u60_20_3 u60_20_4))) (link9R (link9R u60_20_5 u60_20_6) (link9R u60_20_7 (link9R u60_20_8 u60_20_9))))
private theorem u60_21_0 : Slice9R s60 60 60 21 0 8 := certify9R (by decide +kernel)
private theorem u60_21_1 : Slice9R s60 60 60 21 8 10 := certify9R (by decide +kernel)
private theorem u60_21_2 : Slice9R s60 60 60 21 10 42 := certify9R (by decide +kernel)
private theorem u60_21_3 : Slice9R s60 60 60 21 42 45 := certify9R (by decide +kernel)
private theorem u60_21_4 : Slice9R s60 60 60 21 45 78 := certify9R (by decide +kernel)
private theorem u60_21_5 : Slice9R s60 60 60 21 78 113 := certify9R (by decide +kernel)
private theorem u60_21_6 : Slice9R s60 60 60 21 113 252 := certify9R (by decide +kernel)
private theorem u60_21_7 : Slice9R s60 60 60 21 252 1296 := certify9R (by decide +kernel)
private theorem run60_21 : Slice9R s60 60 60 21 0 1296 := (link9R (link9R (link9R u60_21_0 u60_21_1) (link9R u60_21_2 u60_21_3)) (link9R (link9R u60_21_4 u60_21_5) (link9R u60_21_6 u60_21_7)))
private theorem u60_22_0 : Slice9R s60 60 60 22 0 7 := certify9R (by decide +kernel)
private theorem u60_22_1 : Slice9R s60 60 60 22 7 10 := certify9R (by decide +kernel)
private theorem u60_22_2 : Slice9R s60 60 60 22 10 42 := certify9R (by decide +kernel)
private theorem u60_22_3 : Slice9R s60 60 60 22 42 74 := certify9R (by decide +kernel)
private theorem u60_22_4 : Slice9R s60 60 60 22 74 111 := certify9R (by decide +kernel)
private theorem u60_22_5 : Slice9R s60 60 60 22 111 253 := certify9R (by decide +kernel)
private theorem u60_22_6 : Slice9R s60 60 60 22 253 1296 := certify9R (by decide +kernel)
private theorem run60_22 : Slice9R s60 60 60 22 0 1296 := (link9R (link9R u60_22_0 (link9R u60_22_1 u60_22_2)) (link9R (link9R u60_22_3 u60_22_4) (link9R u60_22_5 u60_22_6)))
private theorem u60_23_0 : Slice9R s60 60 60 23 0 7 := certify9R (by decide +kernel)
private theorem u60_23_1 : Slice9R s60 60 60 23 7 36 := certify9R (by decide +kernel)
private theorem u60_23_2 : Slice9R s60 60 60 23 36 43 := certify9R (by decide +kernel)
private theorem u60_23_3 : Slice9R s60 60 60 23 43 109 := certify9R (by decide +kernel)
private theorem u60_23_4 : Slice9R s60 60 60 23 109 1296 := certify9R (by decide +kernel)
private theorem run60_23 : Slice9R s60 60 60 23 0 1296 := (link9R (link9R u60_23_0 u60_23_1) (link9R u60_23_2 (link9R u60_23_3 u60_23_4)))
private theorem u60_24_0 : Slice9R s60 60 60 24 0 7 := certify9R (by decide +kernel)
private theorem u60_24_1 : Slice9R s60 60 60 24 7 40 := certify9R (by decide +kernel)
private theorem u60_24_2 : Slice9R s60 60 60 24 40 76 := certify9R (by decide +kernel)
private theorem u60_24_3 : Slice9R s60 60 60 24 76 1296 := certify9R (by decide +kernel)
private theorem run60_24 : Slice9R s60 60 60 24 0 1296 := (link9R (link9R u60_24_0 u60_24_1) (link9R u60_24_2 u60_24_3))
private theorem u60_25_0 : Slice9R s60 60 60 25 0 7 := certify9R (by decide +kernel)
private theorem u60_25_1 : Slice9R s60 60 60 25 7 73 := certify9R (by decide +kernel)
private theorem u60_25_2 : Slice9R s60 60 60 25 73 1296 := certify9R (by decide +kernel)
private theorem run60_25 : Slice9R s60 60 60 25 0 1296 := (link9R u60_25_0 (link9R u60_25_1 u60_25_2))
private theorem u60_26_0 : Slice9R s60 60 60 26 0 38 := certify9R (by decide +kernel)
private theorem u60_26_1 : Slice9R s60 60 60 26 38 1296 := certify9R (by decide +kernel)
private theorem run60_26 : Slice9R s60 60 60 26 0 1296 := (link9R u60_26_0 u60_26_1)
private theorem u60_27_0 : Slice9R s60 60 60 27 0 108 := certify9R (by decide +kernel)
private theorem u60_27_1 : Slice9R s60 60 60 27 108 1296 := certify9R (by decide +kernel)
private theorem run60_27 : Slice9R s60 60 60 27 0 1296 := (link9R u60_27_0 u60_27_1)
private theorem u60_28_0 : Slice9R s60 60 60 28 0 1296 := certify9R (by decide +kernel)
private theorem run60_28 : Slice9R s60 60 60 28 0 1296 := u60_28_0
private theorem u60_29_0 : Slice9R s60 60 60 29 0 1296 := certify9R (by decide +kernel)
private theorem run60_29 : Slice9R s60 60 60 29 0 1296 := u60_29_0
private theorem u60_30_0 : Slice9R s60 60 60 30 0 1296 := certify9R (by decide +kernel)
private theorem run60_30 : Slice9R s60 60 60 30 0 1296 := u60_30_0
private theorem u60_31_0 : Slice9R s60 60 60 31 0 1296 := certify9R (by decide +kernel)
private theorem run60_31 : Slice9R s60 60 60 31 0 1296 := u60_31_0
private theorem u60_32_0 : Slice9R s60 60 60 32 0 1296 := certify9R (by decide +kernel)
private theorem run60_32 : Slice9R s60 60 60 32 0 1296 := u60_32_0
theorem full60 : Full9R s60 60 60 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run60_7
  by_cases e8 : q = 8
  · subst q; exact run60_8
  by_cases e9 : q = 9
  · subst q; exact run60_9
  by_cases e10 : q = 10
  · subst q; exact run60_10
  by_cases e11 : q = 11
  · subst q; exact run60_11
  by_cases e12 : q = 12
  · subst q; exact run60_12
  by_cases e13 : q = 13
  · subst q; exact run60_13
  by_cases e14 : q = 14
  · subst q; exact run60_14
  by_cases e15 : q = 15
  · subst q; exact run60_15
  by_cases e16 : q = 16
  · subst q; exact run60_16
  by_cases e17 : q = 17
  · subst q; exact run60_17
  by_cases e18 : q = 18
  · subst q; exact run60_18
  by_cases e19 : q = 19
  · subst q; exact run60_19
  by_cases e20 : q = 20
  · subst q; exact run60_20
  by_cases e21 : q = 21
  · subst q; exact run60_21
  by_cases e22 : q = 22
  · subst q; exact run60_22
  by_cases e23 : q = 23
  · subst q; exact run60_23
  by_cases e24 : q = 24
  · subst q; exact run60_24
  by_cases e25 : q = 25
  · subst q; exact run60_25
  by_cases e26 : q = 26
  · subst q; exact run60_26
  by_cases e27 : q = 27
  · subst q; exact run60_27
  by_cases e28 : q = 28
  · subst q; exact run60_28
  by_cases e29 : q = 29
  · subst q; exact run60_29
  by_cases e30 : q = 30
  · subst q; exact run60_30
  by_cases e31 : q = 31
  · subst q; exact run60_31
  by_cases e32 : q = 32
  · subst q; exact run60_32
  omega
end E612.Odd.Keel.Low
