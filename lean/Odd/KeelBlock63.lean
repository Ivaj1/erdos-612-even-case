import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s63 : Stream := keelInput% 63 63 ".lake/keel/63-63.bin"
theorem grid63 : grid 63 = true := by decide +kernel
theorem page63 : pages s63 63 63 = true := by decide +kernel
theorem cap63 : SharpR s63 63 63 := by unfold SharpR; decide +kernel
private theorem u63_7_0 : Slice9R s63 63 63 7 0 1296 := certify9R (by decide +kernel)
private theorem run63_7 : Slice9R s63 63 63 7 0 1296 := u63_7_0
private theorem u63_8_0 : Slice9R s63 63 63 8 0 1296 := certify9R (by decide +kernel)
private theorem run63_8 : Slice9R s63 63 63 8 0 1296 := u63_8_0
private theorem u63_9_0 : Slice9R s63 63 63 9 0 60 := certify9R (by decide +kernel)
private theorem u63_9_1 : Slice9R s63 63 63 9 60 130 := certify9R (by decide +kernel)
private theorem u63_9_2 : Slice9R s63 63 63 9 130 1296 := certify9R (by decide +kernel)
private theorem run63_9 : Slice9R s63 63 63 9 0 1296 := (link9R u63_9_0 (link9R u63_9_1 u63_9_2))
private theorem u63_10_0 : Slice9R s63 63 63 10 0 24 := certify9R (by decide +kernel)
private theorem u63_10_1 : Slice9R s63 63 63 10 24 29 := certify9R (by decide +kernel)
private theorem u63_10_2 : Slice9R s63 63 63 10 29 58 := certify9R (by decide +kernel)
private theorem u63_10_3 : Slice9R s63 63 63 10 58 89 := certify9R (by decide +kernel)
private theorem u63_10_4 : Slice9R s63 63 63 10 89 94 := certify9R (by decide +kernel)
private theorem u63_10_5 : Slice9R s63 63 63 10 94 127 := certify9R (by decide +kernel)
private theorem u63_10_6 : Slice9R s63 63 63 10 127 649 := certify9R (by decide +kernel)
private theorem u63_10_7 : Slice9R s63 63 63 10 649 830 := certify9R (by decide +kernel)
private theorem u63_10_8 : Slice9R s63 63 63 10 830 1296 := certify9R (by decide +kernel)
private theorem run63_10 : Slice9R s63 63 63 10 0 1296 := (link9R (link9R (link9R u63_10_0 u63_10_1) (link9R u63_10_2 u63_10_3)) (link9R (link9R u63_10_4 u63_10_5) (link9R u63_10_6 (link9R u63_10_7 u63_10_8))))
private theorem u63_11_0 : Slice9R s63 63 63 11 0 19 := certify9R (by decide +kernel)
private theorem u63_11_1 : Slice9R s63 63 63 11 19 22 := certify9R (by decide +kernel)
private theorem u63_11_2 : Slice9R s63 63 63 11 22 25 := certify9R (by decide +kernel)
private theorem u63_11_3 : Slice9R s63 63 63 11 25 52 := certify9R (by decide +kernel)
private theorem u63_11_4 : Slice9R s63 63 63 11 52 55 := certify9R (by decide +kernel)
private theorem u63_11_5 : Slice9R s63 63 63 11 55 58 := certify9R (by decide +kernel)
private theorem u63_11_6 : Slice9R s63 63 63 11 58 87 := certify9R (by decide +kernel)
private theorem u63_11_7 : Slice9R s63 63 63 11 87 91 := certify9R (by decide +kernel)
private theorem u63_11_8 : Slice9R s63 63 63 11 91 122 := certify9R (by decide +kernel)
private theorem u63_11_9 : Slice9R s63 63 63 11 122 126 := certify9R (by decide +kernel)
private theorem u63_11_10 : Slice9R s63 63 63 11 126 159 := certify9R (by decide +kernel)
private theorem u63_11_11 : Slice9R s63 63 63 11 159 544 := certify9R (by decide +kernel)
private theorem u63_11_12 : Slice9R s63 63 63 11 544 721 := certify9R (by decide +kernel)
private theorem u63_11_13 : Slice9R s63 63 63 11 721 1296 := certify9R (by decide +kernel)
private theorem run63_11 : Slice9R s63 63 63 11 0 1296 := (link9R (link9R (link9R u63_11_0 (link9R u63_11_1 u63_11_2)) (link9R (link9R u63_11_3 u63_11_4) (link9R u63_11_5 u63_11_6))) (link9R (link9R u63_11_7 (link9R u63_11_8 u63_11_9)) (link9R (link9R u63_11_10 u63_11_11) (link9R u63_11_12 u63_11_13))))
private theorem u63_12_0 : Slice9R s63 63 63 12 0 17 := certify9R (by decide +kernel)
private theorem u63_12_1 : Slice9R s63 63 63 12 17 20 := certify9R (by decide +kernel)
private theorem u63_12_2 : Slice9R s63 63 63 12 20 23 := certify9R (by decide +kernel)
private theorem u63_12_3 : Slice9R s63 63 63 12 23 50 := certify9R (by decide +kernel)
private theorem u63_12_4 : Slice9R s63 63 63 12 50 53 := certify9R (by decide +kernel)
private theorem u63_12_5 : Slice9R s63 63 63 12 53 56 := certify9R (by decide +kernel)
private theorem u63_12_6 : Slice9R s63 63 63 12 56 85 := certify9R (by decide +kernel)
private theorem u63_12_7 : Slice9R s63 63 63 12 85 88 := certify9R (by decide +kernel)
private theorem u63_12_8 : Slice9R s63 63 63 12 88 119 := certify9R (by decide +kernel)
private theorem u63_12_9 : Slice9R s63 63 63 12 119 122 := certify9R (by decide +kernel)
private theorem u63_12_10 : Slice9R s63 63 63 12 122 154 := certify9R (by decide +kernel)
private theorem u63_12_11 : Slice9R s63 63 63 12 154 189 := certify9R (by decide +kernel)
private theorem u63_12_12 : Slice9R s63 63 63 12 189 470 := certify9R (by decide +kernel)
private theorem u63_12_13 : Slice9R s63 63 63 12 470 613 := certify9R (by decide +kernel)
private theorem u63_12_14 : Slice9R s63 63 63 12 613 1296 := certify9R (by decide +kernel)
private theorem run63_12 : Slice9R s63 63 63 12 0 1296 := (link9R (link9R (link9R u63_12_0 (link9R u63_12_1 u63_12_2)) (link9R (link9R u63_12_3 u63_12_4) (link9R u63_12_5 u63_12_6))) (link9R (link9R (link9R u63_12_7 u63_12_8) (link9R u63_12_9 u63_12_10)) (link9R (link9R u63_12_11 u63_12_12) (link9R u63_12_13 u63_12_14))))
private theorem u63_13_0 : Slice9R s63 63 63 13 0 15 := certify9R (by decide +kernel)
private theorem u63_13_1 : Slice9R s63 63 63 13 15 17 := certify9R (by decide +kernel)
private theorem u63_13_2 : Slice9R s63 63 63 13 17 19 := certify9R (by decide +kernel)
private theorem u63_13_3 : Slice9R s63 63 63 13 19 21 := certify9R (by decide +kernel)
private theorem u63_13_4 : Slice9R s63 63 63 13 21 48 := certify9R (by decide +kernel)
private theorem u63_13_5 : Slice9R s63 63 63 13 48 50 := certify9R (by decide +kernel)
private theorem u63_13_6 : Slice9R s63 63 63 13 50 52 := certify9R (by decide +kernel)
private theorem u63_13_7 : Slice9R s63 63 63 13 52 54 := certify9R (by decide +kernel)
private theorem u63_13_8 : Slice9R s63 63 63 13 54 83 := certify9R (by decide +kernel)
private theorem u63_13_9 : Slice9R s63 63 63 13 83 85 := certify9R (by decide +kernel)
private theorem u63_13_10 : Slice9R s63 63 63 13 85 87 := certify9R (by decide +kernel)
private theorem u63_13_11 : Slice9R s63 63 63 13 87 118 := certify9R (by decide +kernel)
private theorem u63_13_12 : Slice9R s63 63 63 13 118 121 := certify9R (by decide +kernel)
private theorem u63_13_13 : Slice9R s63 63 63 13 121 155 := certify9R (by decide +kernel)
private theorem u63_13_14 : Slice9R s63 63 63 13 155 258 := certify9R (by decide +kernel)
private theorem u63_13_15 : Slice9R s63 63 63 13 258 433 := certify9R (by decide +kernel)
private theorem u63_13_16 : Slice9R s63 63 63 13 433 578 := certify9R (by decide +kernel)
private theorem u63_13_17 : Slice9R s63 63 63 13 578 1296 := certify9R (by decide +kernel)
private theorem run63_13 : Slice9R s63 63 63 13 0 1296 := (link9R (link9R (link9R (link9R u63_13_0 u63_13_1) (link9R u63_13_2 u63_13_3)) (link9R (link9R u63_13_4 u63_13_5) (link9R u63_13_6 (link9R u63_13_7 u63_13_8)))) (link9R (link9R (link9R u63_13_9 u63_13_10) (link9R u63_13_11 u63_13_12)) (link9R (link9R u63_13_13 u63_13_14) (link9R u63_13_15 (link9R u63_13_16 u63_13_17)))))
private theorem u63_14_0 : Slice9R s63 63 63 14 0 12 := certify9R (by decide +kernel)
private theorem u63_14_1 : Slice9R s63 63 63 14 12 14 := certify9R (by decide +kernel)
private theorem u63_14_2 : Slice9R s63 63 63 14 14 16 := certify9R (by decide +kernel)
private theorem u63_14_3 : Slice9R s63 63 63 14 16 18 := certify9R (by decide +kernel)
private theorem u63_14_4 : Slice9R s63 63 63 14 18 20 := certify9R (by decide +kernel)
private theorem u63_14_5 : Slice9R s63 63 63 14 20 46 := certify9R (by decide +kernel)
private theorem u63_14_6 : Slice9R s63 63 63 14 46 48 := certify9R (by decide +kernel)
private theorem u63_14_7 : Slice9R s63 63 63 14 48 50 := certify9R (by decide +kernel)
private theorem u63_14_8 : Slice9R s63 63 63 14 50 52 := certify9R (by decide +kernel)
private theorem u63_14_9 : Slice9R s63 63 63 14 52 80 := certify9R (by decide +kernel)
private theorem u63_14_10 : Slice9R s63 63 63 14 80 83 := certify9R (by decide +kernel)
private theorem u63_14_11 : Slice9R s63 63 63 14 83 85 := certify9R (by decide +kernel)
private theorem u63_14_12 : Slice9R s63 63 63 14 85 115 := certify9R (by decide +kernel)
private theorem u63_14_13 : Slice9R s63 63 63 14 115 119 := certify9R (by decide +kernel)
private theorem u63_14_14 : Slice9R s63 63 63 14 119 151 := certify9R (by decide +kernel)
private theorem u63_14_15 : Slice9R s63 63 63 14 151 154 := certify9R (by decide +kernel)
private theorem u63_14_16 : Slice9R s63 63 63 14 154 188 := certify9R (by decide +kernel)
private theorem u63_14_17 : Slice9R s63 63 63 14 188 257 := certify9R (by decide +kernel)
private theorem u63_14_18 : Slice9R s63 63 63 14 257 328 := certify9R (by decide +kernel)
private theorem u63_14_19 : Slice9R s63 63 63 14 328 434 := certify9R (by decide +kernel)
private theorem u63_14_20 : Slice9R s63 63 63 14 434 684 := certify9R (by decide +kernel)
private theorem u63_14_21 : Slice9R s63 63 63 14 684 1296 := certify9R (by decide +kernel)
private theorem run63_14 : Slice9R s63 63 63 14 0 1296 := (link9R (link9R (link9R (link9R u63_14_0 u63_14_1) (link9R u63_14_2 (link9R u63_14_3 u63_14_4))) (link9R (link9R u63_14_5 (link9R u63_14_6 u63_14_7)) (link9R u63_14_8 (link9R u63_14_9 u63_14_10)))) (link9R (link9R (link9R u63_14_11 u63_14_12) (link9R u63_14_13 (link9R u63_14_14 u63_14_15))) (link9R (link9R u63_14_16 (link9R u63_14_17 u63_14_18)) (link9R u63_14_19 (link9R u63_14_20 u63_14_21)))))
private theorem u63_15_0 : Slice9R s63 63 63 15 0 11 := certify9R (by decide +kernel)
private theorem u63_15_1 : Slice9R s63 63 63 15 11 13 := certify9R (by decide +kernel)
private theorem u63_15_2 : Slice9R s63 63 63 15 13 15 := certify9R (by decide +kernel)
private theorem u63_15_3 : Slice9R s63 63 63 15 15 17 := certify9R (by decide +kernel)
private theorem u63_15_4 : Slice9R s63 63 63 15 17 42 := certify9R (by decide +kernel)
private theorem u63_15_5 : Slice9R s63 63 63 15 42 46 := certify9R (by decide +kernel)
private theorem u63_15_6 : Slice9R s63 63 63 15 46 48 := certify9R (by decide +kernel)
private theorem u63_15_7 : Slice9R s63 63 63 15 48 50 := certify9R (by decide +kernel)
private theorem u63_15_8 : Slice9R s63 63 63 15 50 78 := certify9R (by decide +kernel)
private theorem u63_15_9 : Slice9R s63 63 63 15 78 82 := certify9R (by decide +kernel)
private theorem u63_15_10 : Slice9R s63 63 63 15 82 84 := certify9R (by decide +kernel)
private theorem u63_15_11 : Slice9R s63 63 63 15 84 113 := certify9R (by decide +kernel)
private theorem u63_15_12 : Slice9R s63 63 63 15 113 117 := certify9R (by decide +kernel)
private theorem u63_15_13 : Slice9R s63 63 63 15 117 119 := certify9R (by decide +kernel)
private theorem u63_15_14 : Slice9R s63 63 63 15 119 151 := certify9R (by decide +kernel)
private theorem u63_15_15 : Slice9R s63 63 63 15 151 184 := certify9R (by decide +kernel)
private theorem u63_15_16 : Slice9R s63 63 63 15 184 220 := certify9R (by decide +kernel)
private theorem u63_15_17 : Slice9R s63 63 63 15 220 290 := certify9R (by decide +kernel)
private theorem u63_15_18 : Slice9R s63 63 63 15 290 363 := certify9R (by decide +kernel)
private theorem u63_15_19 : Slice9R s63 63 63 15 363 541 := certify9R (by decide +kernel)
private theorem u63_15_20 : Slice9R s63 63 63 15 541 1296 := certify9R (by decide +kernel)
private theorem run63_15 : Slice9R s63 63 63 15 0 1296 := (link9R (link9R (link9R (link9R u63_15_0 u63_15_1) (link9R u63_15_2 (link9R u63_15_3 u63_15_4))) (link9R (link9R u63_15_5 u63_15_6) (link9R u63_15_7 (link9R u63_15_8 u63_15_9)))) (link9R (link9R (link9R u63_15_10 u63_15_11) (link9R u63_15_12 (link9R u63_15_13 u63_15_14))) (link9R (link9R u63_15_15 (link9R u63_15_16 u63_15_17)) (link9R u63_15_18 (link9R u63_15_19 u63_15_20)))))
private theorem u63_16_0 : Slice9R s63 63 63 16 0 10 := certify9R (by decide +kernel)
private theorem u63_16_1 : Slice9R s63 63 63 16 10 12 := certify9R (by decide +kernel)
private theorem u63_16_2 : Slice9R s63 63 63 16 12 14 := certify9R (by decide +kernel)
private theorem u63_16_3 : Slice9R s63 63 63 16 14 16 := certify9R (by decide +kernel)
private theorem u63_16_4 : Slice9R s63 63 63 16 16 44 := certify9R (by decide +kernel)
private theorem u63_16_5 : Slice9R s63 63 63 16 44 47 := certify9R (by decide +kernel)
private theorem u63_16_6 : Slice9R s63 63 63 16 47 49 := certify9R (by decide +kernel)
private theorem u63_16_7 : Slice9R s63 63 63 16 49 79 := certify9R (by decide +kernel)
private theorem u63_16_8 : Slice9R s63 63 63 16 79 82 := certify9R (by decide +kernel)
private theorem u63_16_9 : Slice9R s63 63 63 16 82 84 := certify9R (by decide +kernel)
private theorem u63_16_10 : Slice9R s63 63 63 16 84 115 := certify9R (by decide +kernel)
private theorem u63_16_11 : Slice9R s63 63 63 16 115 118 := certify9R (by decide +kernel)
private theorem u63_16_12 : Slice9R s63 63 63 16 118 150 := certify9R (by decide +kernel)
private theorem u63_16_13 : Slice9R s63 63 63 16 150 184 := certify9R (by decide +kernel)
private theorem u63_16_14 : Slice9R s63 63 63 16 184 221 := certify9R (by decide +kernel)
private theorem u63_16_15 : Slice9R s63 63 63 16 221 292 := certify9R (by decide +kernel)
private theorem u63_16_16 : Slice9R s63 63 63 16 292 398 := certify9R (by decide +kernel)
private theorem u63_16_17 : Slice9R s63 63 63 16 398 1296 := certify9R (by decide +kernel)
private theorem run63_16 : Slice9R s63 63 63 16 0 1296 := (link9R (link9R (link9R (link9R u63_16_0 u63_16_1) (link9R u63_16_2 u63_16_3)) (link9R (link9R u63_16_4 u63_16_5) (link9R u63_16_6 (link9R u63_16_7 u63_16_8)))) (link9R (link9R (link9R u63_16_9 u63_16_10) (link9R u63_16_11 u63_16_12)) (link9R (link9R u63_16_13 u63_16_14) (link9R u63_16_15 (link9R u63_16_16 u63_16_17)))))
private theorem u63_17_0 : Slice9R s63 63 63 17 0 9 := certify9R (by decide +kernel)
private theorem u63_17_1 : Slice9R s63 63 63 17 9 11 := certify9R (by decide +kernel)
private theorem u63_17_2 : Slice9R s63 63 63 17 11 13 := certify9R (by decide +kernel)
private theorem u63_17_3 : Slice9R s63 63 63 17 13 40 := certify9R (by decide +kernel)
private theorem u63_17_4 : Slice9R s63 63 63 17 40 45 := certify9R (by decide +kernel)
private theorem u63_17_5 : Slice9R s63 63 63 17 45 47 := certify9R (by decide +kernel)
private theorem u63_17_6 : Slice9R s63 63 63 17 47 76 := certify9R (by decide +kernel)
private theorem u63_17_7 : Slice9R s63 63 63 17 76 81 := certify9R (by decide +kernel)
private theorem u63_17_8 : Slice9R s63 63 63 17 81 83 := certify9R (by decide +kernel)
private theorem u63_17_9 : Slice9R s63 63 63 17 83 114 := certify9R (by decide +kernel)
private theorem u63_17_10 : Slice9R s63 63 63 17 114 117 := certify9R (by decide +kernel)
private theorem u63_17_11 : Slice9R s63 63 63 17 117 150 := certify9R (by decide +kernel)
private theorem u63_17_12 : Slice9R s63 63 63 17 150 185 := certify9R (by decide +kernel)
private theorem u63_17_13 : Slice9R s63 63 63 17 185 256 := certify9R (by decide +kernel)
private theorem u63_17_14 : Slice9R s63 63 63 17 256 362 := certify9R (by decide +kernel)
private theorem u63_17_15 : Slice9R s63 63 63 17 362 1296 := certify9R (by decide +kernel)
private theorem run63_17 : Slice9R s63 63 63 17 0 1296 := (link9R (link9R (link9R (link9R u63_17_0 u63_17_1) (link9R u63_17_2 u63_17_3)) (link9R (link9R u63_17_4 u63_17_5) (link9R u63_17_6 u63_17_7))) (link9R (link9R (link9R u63_17_8 u63_17_9) (link9R u63_17_10 u63_17_11)) (link9R (link9R u63_17_12 u63_17_13) (link9R u63_17_14 u63_17_15))))
private theorem u63_18_0 : Slice9R s63 63 63 18 0 8 := certify9R (by decide +kernel)
private theorem u63_18_1 : Slice9R s63 63 63 18 8 10 := certify9R (by decide +kernel)
private theorem u63_18_2 : Slice9R s63 63 63 18 10 12 := certify9R (by decide +kernel)
private theorem u63_18_3 : Slice9R s63 63 63 18 12 40 := certify9R (by decide +kernel)
private theorem u63_18_4 : Slice9R s63 63 63 18 40 44 := certify9R (by decide +kernel)
private theorem u63_18_5 : Slice9R s63 63 63 18 44 46 := certify9R (by decide +kernel)
private theorem u63_18_6 : Slice9R s63 63 63 18 46 48 := certify9R (by decide +kernel)
private theorem u63_18_7 : Slice9R s63 63 63 18 48 78 := certify9R (by decide +kernel)
private theorem u63_18_8 : Slice9R s63 63 63 18 78 81 := certify9R (by decide +kernel)
private theorem u63_18_9 : Slice9R s63 63 63 18 81 112 := certify9R (by decide +kernel)
private theorem u63_18_10 : Slice9R s63 63 63 18 112 116 := certify9R (by decide +kernel)
private theorem u63_18_11 : Slice9R s63 63 63 18 116 150 := certify9R (by decide +kernel)
private theorem u63_18_12 : Slice9R s63 63 63 18 150 220 := certify9R (by decide +kernel)
private theorem u63_18_13 : Slice9R s63 63 63 18 220 326 := certify9R (by decide +kernel)
private theorem u63_18_14 : Slice9R s63 63 63 18 326 1296 := certify9R (by decide +kernel)
private theorem run63_18 : Slice9R s63 63 63 18 0 1296 := (link9R (link9R (link9R u63_18_0 (link9R u63_18_1 u63_18_2)) (link9R (link9R u63_18_3 u63_18_4) (link9R u63_18_5 u63_18_6))) (link9R (link9R (link9R u63_18_7 u63_18_8) (link9R u63_18_9 u63_18_10)) (link9R (link9R u63_18_11 u63_18_12) (link9R u63_18_13 u63_18_14))))
private theorem u63_19_0 : Slice9R s63 63 63 19 0 8 := certify9R (by decide +kernel)
private theorem u63_19_1 : Slice9R s63 63 63 19 8 10 := certify9R (by decide +kernel)
private theorem u63_19_2 : Slice9R s63 63 63 19 10 12 := certify9R (by decide +kernel)
private theorem u63_19_3 : Slice9R s63 63 63 19 12 42 := certify9R (by decide +kernel)
private theorem u63_19_4 : Slice9R s63 63 63 19 42 45 := certify9R (by decide +kernel)
private theorem u63_19_5 : Slice9R s63 63 63 19 45 47 := certify9R (by decide +kernel)
private theorem u63_19_6 : Slice9R s63 63 63 19 47 78 := certify9R (by decide +kernel)
private theorem u63_19_7 : Slice9R s63 63 63 19 78 81 := certify9R (by decide +kernel)
private theorem u63_19_8 : Slice9R s63 63 63 19 81 114 := certify9R (by decide +kernel)
private theorem u63_19_9 : Slice9R s63 63 63 19 114 149 := certify9R (by decide +kernel)
private theorem u63_19_10 : Slice9R s63 63 63 19 149 219 := certify9R (by decide +kernel)
private theorem u63_19_11 : Slice9R s63 63 63 19 219 361 := certify9R (by decide +kernel)
private theorem u63_19_12 : Slice9R s63 63 63 19 361 1296 := certify9R (by decide +kernel)
private theorem run63_19 : Slice9R s63 63 63 19 0 1296 := (link9R (link9R (link9R u63_19_0 (link9R u63_19_1 u63_19_2)) (link9R u63_19_3 (link9R u63_19_4 u63_19_5))) (link9R (link9R u63_19_6 (link9R u63_19_7 u63_19_8)) (link9R (link9R u63_19_9 u63_19_10) (link9R u63_19_11 u63_19_12))))
private theorem u63_20_0 : Slice9R s63 63 63 20 0 8 := certify9R (by decide +kernel)
private theorem u63_20_1 : Slice9R s63 63 63 20 8 10 := certify9R (by decide +kernel)
private theorem u63_20_2 : Slice9R s63 63 63 20 10 40 := certify9R (by decide +kernel)
private theorem u63_20_3 : Slice9R s63 63 63 20 40 44 := certify9R (by decide +kernel)
private theorem u63_20_4 : Slice9R s63 63 63 20 44 46 := certify9R (by decide +kernel)
private theorem u63_20_5 : Slice9R s63 63 63 20 46 78 := certify9R (by decide +kernel)
private theorem u63_20_6 : Slice9R s63 63 63 20 78 110 := certify9R (by decide +kernel)
private theorem u63_20_7 : Slice9R s63 63 63 20 110 147 := certify9R (by decide +kernel)
private theorem u63_20_8 : Slice9R s63 63 63 20 147 253 := certify9R (by decide +kernel)
private theorem u63_20_9 : Slice9R s63 63 63 20 253 1296 := certify9R (by decide +kernel)
private theorem run63_20 : Slice9R s63 63 63 20 0 1296 := (link9R (link9R (link9R u63_20_0 u63_20_1) (link9R u63_20_2 (link9R u63_20_3 u63_20_4))) (link9R (link9R u63_20_5 u63_20_6) (link9R u63_20_7 (link9R u63_20_8 u63_20_9))))
private theorem u63_21_0 : Slice9R s63 63 63 21 0 7 := certify9R (by decide +kernel)
private theorem u63_21_1 : Slice9R s63 63 63 21 7 10 := certify9R (by decide +kernel)
private theorem u63_21_2 : Slice9R s63 63 63 21 10 42 := certify9R (by decide +kernel)
private theorem u63_21_3 : Slice9R s63 63 63 21 42 45 := certify9R (by decide +kernel)
private theorem u63_21_4 : Slice9R s63 63 63 21 45 78 := certify9R (by decide +kernel)
private theorem u63_21_5 : Slice9R s63 63 63 21 78 112 := certify9R (by decide +kernel)
private theorem u63_21_6 : Slice9R s63 63 63 21 112 183 := certify9R (by decide +kernel)
private theorem u63_21_7 : Slice9R s63 63 63 21 183 1296 := certify9R (by decide +kernel)
private theorem run63_21 : Slice9R s63 63 63 21 0 1296 := (link9R (link9R (link9R u63_21_0 u63_21_1) (link9R u63_21_2 u63_21_3)) (link9R (link9R u63_21_4 u63_21_5) (link9R u63_21_6 u63_21_7)))
private theorem u63_22_0 : Slice9R s63 63 63 22 0 7 := certify9R (by decide +kernel)
private theorem u63_22_1 : Slice9R s63 63 63 22 7 9 := certify9R (by decide +kernel)
private theorem u63_22_2 : Slice9R s63 63 63 22 9 39 := certify9R (by decide +kernel)
private theorem u63_22_3 : Slice9R s63 63 63 22 39 43 := certify9R (by decide +kernel)
private theorem u63_22_4 : Slice9R s63 63 63 22 43 76 := certify9R (by decide +kernel)
private theorem u63_22_5 : Slice9R s63 63 63 22 76 112 := certify9R (by decide +kernel)
private theorem u63_22_6 : Slice9R s63 63 63 22 112 253 := certify9R (by decide +kernel)
private theorem u63_22_7 : Slice9R s63 63 63 22 253 1296 := certify9R (by decide +kernel)
private theorem run63_22 : Slice9R s63 63 63 22 0 1296 := (link9R (link9R (link9R u63_22_0 u63_22_1) (link9R u63_22_2 u63_22_3)) (link9R (link9R u63_22_4 u63_22_5) (link9R u63_22_6 u63_22_7)))
private theorem u63_23_0 : Slice9R s63 63 63 23 0 7 := certify9R (by decide +kernel)
private theorem u63_23_1 : Slice9R s63 63 63 23 7 9 := certify9R (by decide +kernel)
private theorem u63_23_2 : Slice9R s63 63 63 23 9 41 := certify9R (by decide +kernel)
private theorem u63_23_3 : Slice9R s63 63 63 23 41 75 := certify9R (by decide +kernel)
private theorem u63_23_4 : Slice9R s63 63 63 23 75 180 := certify9R (by decide +kernel)
private theorem u63_23_5 : Slice9R s63 63 63 23 180 1296 := certify9R (by decide +kernel)
private theorem run63_23 : Slice9R s63 63 63 23 0 1296 := (link9R (link9R u63_23_0 (link9R u63_23_1 u63_23_2)) (link9R u63_23_3 (link9R u63_23_4 u63_23_5)))
private theorem u63_24_0 : Slice9R s63 63 63 24 0 7 := certify9R (by decide +kernel)
private theorem u63_24_1 : Slice9R s63 63 63 24 7 40 := certify9R (by decide +kernel)
private theorem u63_24_2 : Slice9R s63 63 63 24 40 76 := certify9R (by decide +kernel)
private theorem u63_24_3 : Slice9R s63 63 63 24 76 1296 := certify9R (by decide +kernel)
private theorem run63_24 : Slice9R s63 63 63 24 0 1296 := (link9R (link9R u63_24_0 u63_24_1) (link9R u63_24_2 u63_24_3))
private theorem u63_25_0 : Slice9R s63 63 63 25 0 7 := certify9R (by decide +kernel)
private theorem u63_25_1 : Slice9R s63 63 63 25 7 72 := certify9R (by decide +kernel)
private theorem u63_25_2 : Slice9R s63 63 63 25 72 1296 := certify9R (by decide +kernel)
private theorem run63_25 : Slice9R s63 63 63 25 0 1296 := (link9R u63_25_0 (link9R u63_25_1 u63_25_2))
private theorem u63_26_0 : Slice9R s63 63 63 26 0 38 := certify9R (by decide +kernel)
private theorem u63_26_1 : Slice9R s63 63 63 26 38 1296 := certify9R (by decide +kernel)
private theorem run63_26 : Slice9R s63 63 63 26 0 1296 := (link9R u63_26_0 u63_26_1)
private theorem u63_27_0 : Slice9R s63 63 63 27 0 73 := certify9R (by decide +kernel)
private theorem u63_27_1 : Slice9R s63 63 63 27 73 1296 := certify9R (by decide +kernel)
private theorem run63_27 : Slice9R s63 63 63 27 0 1296 := (link9R u63_27_0 u63_27_1)
private theorem u63_28_0 : Slice9R s63 63 63 28 0 1296 := certify9R (by decide +kernel)
private theorem run63_28 : Slice9R s63 63 63 28 0 1296 := u63_28_0
private theorem u63_29_0 : Slice9R s63 63 63 29 0 1296 := certify9R (by decide +kernel)
private theorem run63_29 : Slice9R s63 63 63 29 0 1296 := u63_29_0
private theorem u63_30_0 : Slice9R s63 63 63 30 0 1296 := certify9R (by decide +kernel)
private theorem run63_30 : Slice9R s63 63 63 30 0 1296 := u63_30_0
private theorem u63_31_0 : Slice9R s63 63 63 31 0 1296 := certify9R (by decide +kernel)
private theorem run63_31 : Slice9R s63 63 63 31 0 1296 := u63_31_0
private theorem u63_32_0 : Slice9R s63 63 63 32 0 1296 := certify9R (by decide +kernel)
private theorem run63_32 : Slice9R s63 63 63 32 0 1296 := u63_32_0
theorem full63 : Full9R s63 63 63 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run63_7
  by_cases e8 : q = 8
  · subst q; exact run63_8
  by_cases e9 : q = 9
  · subst q; exact run63_9
  by_cases e10 : q = 10
  · subst q; exact run63_10
  by_cases e11 : q = 11
  · subst q; exact run63_11
  by_cases e12 : q = 12
  · subst q; exact run63_12
  by_cases e13 : q = 13
  · subst q; exact run63_13
  by_cases e14 : q = 14
  · subst q; exact run63_14
  by_cases e15 : q = 15
  · subst q; exact run63_15
  by_cases e16 : q = 16
  · subst q; exact run63_16
  by_cases e17 : q = 17
  · subst q; exact run63_17
  by_cases e18 : q = 18
  · subst q; exact run63_18
  by_cases e19 : q = 19
  · subst q; exact run63_19
  by_cases e20 : q = 20
  · subst q; exact run63_20
  by_cases e21 : q = 21
  · subst q; exact run63_21
  by_cases e22 : q = 22
  · subst q; exact run63_22
  by_cases e23 : q = 23
  · subst q; exact run63_23
  by_cases e24 : q = 24
  · subst q; exact run63_24
  by_cases e25 : q = 25
  · subst q; exact run63_25
  by_cases e26 : q = 26
  · subst q; exact run63_26
  by_cases e27 : q = 27
  · subst q; exact run63_27
  by_cases e28 : q = 28
  · subst q; exact run63_28
  by_cases e29 : q = 29
  · subst q; exact run63_29
  by_cases e30 : q = 30
  · subst q; exact run63_30
  by_cases e31 : q = 31
  · subst q; exact run63_31
  by_cases e32 : q = 32
  · subst q; exact run63_32
  omega
end E612.Odd.Keel.Low
