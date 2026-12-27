import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s62 : Stream := keelInput% 62 62 ".lake/keel/62-62.bin"
theorem grid62 : grid 62 = true := by decide +kernel
theorem page62 : pages s62 62 62 = true := by decide +kernel
theorem cap62 : SharpR s62 62 62 := by unfold SharpR; decide +kernel
private theorem u62_7_0 : Slice9R s62 62 62 7 0 1296 := certify9R (by decide +kernel)
private theorem run62_7 : Slice9R s62 62 62 7 0 1296 := u62_7_0
private theorem u62_8_0 : Slice9R s62 62 62 8 0 1296 := certify9R (by decide +kernel)
private theorem run62_8 : Slice9R s62 62 62 8 0 1296 := u62_8_0
private theorem u62_9_0 : Slice9R s62 62 62 9 0 60 := certify9R (by decide +kernel)
private theorem u62_9_1 : Slice9R s62 62 62 9 60 130 := certify9R (by decide +kernel)
private theorem u62_9_2 : Slice9R s62 62 62 9 130 1296 := certify9R (by decide +kernel)
private theorem run62_9 : Slice9R s62 62 62 9 0 1296 := (link9R u62_9_0 (link9R u62_9_1 u62_9_2))
private theorem u62_10_0 : Slice9R s62 62 62 10 0 24 := certify9R (by decide +kernel)
private theorem u62_10_1 : Slice9R s62 62 62 10 24 29 := certify9R (by decide +kernel)
private theorem u62_10_2 : Slice9R s62 62 62 10 29 58 := certify9R (by decide +kernel)
private theorem u62_10_3 : Slice9R s62 62 62 10 58 89 := certify9R (by decide +kernel)
private theorem u62_10_4 : Slice9R s62 62 62 10 89 94 := certify9R (by decide +kernel)
private theorem u62_10_5 : Slice9R s62 62 62 10 94 128 := certify9R (by decide +kernel)
private theorem u62_10_6 : Slice9R s62 62 62 10 128 685 := certify9R (by decide +kernel)
private theorem u62_10_7 : Slice9R s62 62 62 10 685 901 := certify9R (by decide +kernel)
private theorem u62_10_8 : Slice9R s62 62 62 10 901 1296 := certify9R (by decide +kernel)
private theorem run62_10 : Slice9R s62 62 62 10 0 1296 := (link9R (link9R (link9R u62_10_0 u62_10_1) (link9R u62_10_2 u62_10_3)) (link9R (link9R u62_10_4 u62_10_5) (link9R u62_10_6 (link9R u62_10_7 u62_10_8))))
private theorem u62_11_0 : Slice9R s62 62 62 11 0 20 := certify9R (by decide +kernel)
private theorem u62_11_1 : Slice9R s62 62 62 11 20 23 := certify9R (by decide +kernel)
private theorem u62_11_2 : Slice9R s62 62 62 11 23 26 := certify9R (by decide +kernel)
private theorem u62_11_3 : Slice9R s62 62 62 11 26 53 := certify9R (by decide +kernel)
private theorem u62_11_4 : Slice9R s62 62 62 11 53 56 := certify9R (by decide +kernel)
private theorem u62_11_5 : Slice9R s62 62 62 11 56 59 := certify9R (by decide +kernel)
private theorem u62_11_6 : Slice9R s62 62 62 11 59 88 := certify9R (by decide +kernel)
private theorem u62_11_7 : Slice9R s62 62 62 11 88 92 := certify9R (by decide +kernel)
private theorem u62_11_8 : Slice9R s62 62 62 11 92 123 := certify9R (by decide +kernel)
private theorem u62_11_9 : Slice9R s62 62 62 11 123 156 := certify9R (by decide +kernel)
private theorem u62_11_10 : Slice9R s62 62 62 11 156 192 := certify9R (by decide +kernel)
private theorem u62_11_11 : Slice9R s62 62 62 11 192 613 := certify9R (by decide +kernel)
private theorem u62_11_12 : Slice9R s62 62 62 11 613 828 := certify9R (by decide +kernel)
private theorem u62_11_13 : Slice9R s62 62 62 11 828 1296 := certify9R (by decide +kernel)
private theorem run62_11 : Slice9R s62 62 62 11 0 1296 := (link9R (link9R (link9R u62_11_0 (link9R u62_11_1 u62_11_2)) (link9R (link9R u62_11_3 u62_11_4) (link9R u62_11_5 u62_11_6))) (link9R (link9R u62_11_7 (link9R u62_11_8 u62_11_9)) (link9R (link9R u62_11_10 u62_11_11) (link9R u62_11_12 u62_11_13))))
private theorem u62_12_0 : Slice9R s62 62 62 12 0 17 := certify9R (by decide +kernel)
private theorem u62_12_1 : Slice9R s62 62 62 12 17 20 := certify9R (by decide +kernel)
private theorem u62_12_2 : Slice9R s62 62 62 12 20 23 := certify9R (by decide +kernel)
private theorem u62_12_3 : Slice9R s62 62 62 12 23 50 := certify9R (by decide +kernel)
private theorem u62_12_4 : Slice9R s62 62 62 12 50 53 := certify9R (by decide +kernel)
private theorem u62_12_5 : Slice9R s62 62 62 12 53 56 := certify9R (by decide +kernel)
private theorem u62_12_6 : Slice9R s62 62 62 12 56 85 := certify9R (by decide +kernel)
private theorem u62_12_7 : Slice9R s62 62 62 12 85 88 := certify9R (by decide +kernel)
private theorem u62_12_8 : Slice9R s62 62 62 12 88 119 := certify9R (by decide +kernel)
private theorem u62_12_9 : Slice9R s62 62 62 12 119 122 := certify9R (by decide +kernel)
private theorem u62_12_10 : Slice9R s62 62 62 12 122 154 := certify9R (by decide +kernel)
private theorem u62_12_11 : Slice9R s62 62 62 12 154 189 := certify9R (by decide +kernel)
private theorem u62_12_12 : Slice9R s62 62 62 12 189 470 := certify9R (by decide +kernel)
private theorem u62_12_13 : Slice9R s62 62 62 12 470 614 := certify9R (by decide +kernel)
private theorem u62_12_14 : Slice9R s62 62 62 12 614 1296 := certify9R (by decide +kernel)
private theorem run62_12 : Slice9R s62 62 62 12 0 1296 := (link9R (link9R (link9R u62_12_0 (link9R u62_12_1 u62_12_2)) (link9R (link9R u62_12_3 u62_12_4) (link9R u62_12_5 u62_12_6))) (link9R (link9R (link9R u62_12_7 u62_12_8) (link9R u62_12_9 u62_12_10)) (link9R (link9R u62_12_11 u62_12_12) (link9R u62_12_13 u62_12_14))))
private theorem u62_13_0 : Slice9R s62 62 62 13 0 15 := certify9R (by decide +kernel)
private theorem u62_13_1 : Slice9R s62 62 62 13 15 17 := certify9R (by decide +kernel)
private theorem u62_13_2 : Slice9R s62 62 62 13 17 19 := certify9R (by decide +kernel)
private theorem u62_13_3 : Slice9R s62 62 62 13 19 21 := certify9R (by decide +kernel)
private theorem u62_13_4 : Slice9R s62 62 62 13 21 48 := certify9R (by decide +kernel)
private theorem u62_13_5 : Slice9R s62 62 62 13 48 50 := certify9R (by decide +kernel)
private theorem u62_13_6 : Slice9R s62 62 62 13 50 52 := certify9R (by decide +kernel)
private theorem u62_13_7 : Slice9R s62 62 62 13 52 54 := certify9R (by decide +kernel)
private theorem u62_13_8 : Slice9R s62 62 62 13 54 83 := certify9R (by decide +kernel)
private theorem u62_13_9 : Slice9R s62 62 62 13 83 86 := certify9R (by decide +kernel)
private theorem u62_13_10 : Slice9R s62 62 62 13 86 88 := certify9R (by decide +kernel)
private theorem u62_13_11 : Slice9R s62 62 62 13 88 120 := certify9R (by decide +kernel)
private theorem u62_13_12 : Slice9R s62 62 62 13 120 154 := certify9R (by decide +kernel)
private theorem u62_13_13 : Slice9R s62 62 62 13 154 189 := certify9R (by decide +kernel)
private theorem u62_13_14 : Slice9R s62 62 62 13 189 363 := certify9R (by decide +kernel)
private theorem u62_13_15 : Slice9R s62 62 62 13 363 506 := certify9R (by decide +kernel)
private theorem u62_13_16 : Slice9R s62 62 62 13 506 1296 := certify9R (by decide +kernel)
private theorem run62_13 : Slice9R s62 62 62 13 0 1296 := (link9R (link9R (link9R (link9R u62_13_0 u62_13_1) (link9R u62_13_2 u62_13_3)) (link9R (link9R u62_13_4 u62_13_5) (link9R u62_13_6 u62_13_7))) (link9R (link9R (link9R u62_13_8 u62_13_9) (link9R u62_13_10 u62_13_11)) (link9R (link9R u62_13_12 u62_13_13) (link9R u62_13_14 (link9R u62_13_15 u62_13_16)))))
private theorem u62_14_0 : Slice9R s62 62 62 14 0 12 := certify9R (by decide +kernel)
private theorem u62_14_1 : Slice9R s62 62 62 14 12 14 := certify9R (by decide +kernel)
private theorem u62_14_2 : Slice9R s62 62 62 14 14 16 := certify9R (by decide +kernel)
private theorem u62_14_3 : Slice9R s62 62 62 14 16 18 := certify9R (by decide +kernel)
private theorem u62_14_4 : Slice9R s62 62 62 14 18 20 := certify9R (by decide +kernel)
private theorem u62_14_5 : Slice9R s62 62 62 14 20 47 := certify9R (by decide +kernel)
private theorem u62_14_6 : Slice9R s62 62 62 14 47 49 := certify9R (by decide +kernel)
private theorem u62_14_7 : Slice9R s62 62 62 14 49 51 := certify9R (by decide +kernel)
private theorem u62_14_8 : Slice9R s62 62 62 14 51 53 := certify9R (by decide +kernel)
private theorem u62_14_9 : Slice9R s62 62 62 14 53 82 := certify9R (by decide +kernel)
private theorem u62_14_10 : Slice9R s62 62 62 14 82 84 := certify9R (by decide +kernel)
private theorem u62_14_11 : Slice9R s62 62 62 14 84 86 := certify9R (by decide +kernel)
private theorem u62_14_12 : Slice9R s62 62 62 14 86 117 := certify9R (by decide +kernel)
private theorem u62_14_13 : Slice9R s62 62 62 14 117 120 := certify9R (by decide +kernel)
private theorem u62_14_14 : Slice9R s62 62 62 14 120 152 := certify9R (by decide +kernel)
private theorem u62_14_15 : Slice9R s62 62 62 14 152 185 := certify9R (by decide +kernel)
private theorem u62_14_16 : Slice9R s62 62 62 14 185 221 := certify9R (by decide +kernel)
private theorem u62_14_17 : Slice9R s62 62 62 14 221 292 := certify9R (by decide +kernel)
private theorem u62_14_18 : Slice9R s62 62 62 14 292 364 := certify9R (by decide +kernel)
private theorem u62_14_19 : Slice9R s62 62 62 14 364 505 := certify9R (by decide +kernel)
private theorem u62_14_20 : Slice9R s62 62 62 14 505 1296 := certify9R (by decide +kernel)
private theorem run62_14 : Slice9R s62 62 62 14 0 1296 := (link9R (link9R (link9R (link9R u62_14_0 u62_14_1) (link9R u62_14_2 (link9R u62_14_3 u62_14_4))) (link9R (link9R u62_14_5 u62_14_6) (link9R u62_14_7 (link9R u62_14_8 u62_14_9)))) (link9R (link9R (link9R u62_14_10 u62_14_11) (link9R u62_14_12 (link9R u62_14_13 u62_14_14))) (link9R (link9R u62_14_15 (link9R u62_14_16 u62_14_17)) (link9R u62_14_18 (link9R u62_14_19 u62_14_20)))))
private theorem u62_15_0 : Slice9R s62 62 62 15 0 11 := certify9R (by decide +kernel)
private theorem u62_15_1 : Slice9R s62 62 62 15 11 13 := certify9R (by decide +kernel)
private theorem u62_15_2 : Slice9R s62 62 62 15 13 15 := certify9R (by decide +kernel)
private theorem u62_15_3 : Slice9R s62 62 62 15 15 17 := certify9R (by decide +kernel)
private theorem u62_15_4 : Slice9R s62 62 62 15 17 42 := certify9R (by decide +kernel)
private theorem u62_15_5 : Slice9R s62 62 62 15 42 46 := certify9R (by decide +kernel)
private theorem u62_15_6 : Slice9R s62 62 62 15 46 48 := certify9R (by decide +kernel)
private theorem u62_15_7 : Slice9R s62 62 62 15 48 50 := certify9R (by decide +kernel)
private theorem u62_15_8 : Slice9R s62 62 62 15 50 78 := certify9R (by decide +kernel)
private theorem u62_15_9 : Slice9R s62 62 62 15 78 82 := certify9R (by decide +kernel)
private theorem u62_15_10 : Slice9R s62 62 62 15 82 84 := certify9R (by decide +kernel)
private theorem u62_15_11 : Slice9R s62 62 62 15 84 113 := certify9R (by decide +kernel)
private theorem u62_15_12 : Slice9R s62 62 62 15 113 117 := certify9R (by decide +kernel)
private theorem u62_15_13 : Slice9R s62 62 62 15 117 119 := certify9R (by decide +kernel)
private theorem u62_15_14 : Slice9R s62 62 62 15 119 151 := certify9R (by decide +kernel)
private theorem u62_15_15 : Slice9R s62 62 62 15 151 184 := certify9R (by decide +kernel)
private theorem u62_15_16 : Slice9R s62 62 62 15 184 220 := certify9R (by decide +kernel)
private theorem u62_15_17 : Slice9R s62 62 62 15 220 291 := certify9R (by decide +kernel)
private theorem u62_15_18 : Slice9R s62 62 62 15 291 363 := certify9R (by decide +kernel)
private theorem u62_15_19 : Slice9R s62 62 62 15 363 541 := certify9R (by decide +kernel)
private theorem u62_15_20 : Slice9R s62 62 62 15 541 1296 := certify9R (by decide +kernel)
private theorem run62_15 : Slice9R s62 62 62 15 0 1296 := (link9R (link9R (link9R (link9R u62_15_0 u62_15_1) (link9R u62_15_2 (link9R u62_15_3 u62_15_4))) (link9R (link9R u62_15_5 u62_15_6) (link9R u62_15_7 (link9R u62_15_8 u62_15_9)))) (link9R (link9R (link9R u62_15_10 u62_15_11) (link9R u62_15_12 (link9R u62_15_13 u62_15_14))) (link9R (link9R u62_15_15 (link9R u62_15_16 u62_15_17)) (link9R u62_15_18 (link9R u62_15_19 u62_15_20)))))
private theorem u62_16_0 : Slice9R s62 62 62 16 0 10 := certify9R (by decide +kernel)
private theorem u62_16_1 : Slice9R s62 62 62 16 10 12 := certify9R (by decide +kernel)
private theorem u62_16_2 : Slice9R s62 62 62 16 12 14 := certify9R (by decide +kernel)
private theorem u62_16_3 : Slice9R s62 62 62 16 14 16 := certify9R (by decide +kernel)
private theorem u62_16_4 : Slice9R s62 62 62 16 16 44 := certify9R (by decide +kernel)
private theorem u62_16_5 : Slice9R s62 62 62 16 44 47 := certify9R (by decide +kernel)
private theorem u62_16_6 : Slice9R s62 62 62 16 47 49 := certify9R (by decide +kernel)
private theorem u62_16_7 : Slice9R s62 62 62 16 49 79 := certify9R (by decide +kernel)
private theorem u62_16_8 : Slice9R s62 62 62 16 79 82 := certify9R (by decide +kernel)
private theorem u62_16_9 : Slice9R s62 62 62 16 82 84 := certify9R (by decide +kernel)
private theorem u62_16_10 : Slice9R s62 62 62 16 84 115 := certify9R (by decide +kernel)
private theorem u62_16_11 : Slice9R s62 62 62 16 115 118 := certify9R (by decide +kernel)
private theorem u62_16_12 : Slice9R s62 62 62 16 118 150 := certify9R (by decide +kernel)
private theorem u62_16_13 : Slice9R s62 62 62 16 150 184 := certify9R (by decide +kernel)
private theorem u62_16_14 : Slice9R s62 62 62 16 184 221 := certify9R (by decide +kernel)
private theorem u62_16_15 : Slice9R s62 62 62 16 221 292 := certify9R (by decide +kernel)
private theorem u62_16_16 : Slice9R s62 62 62 16 292 432 := certify9R (by decide +kernel)
private theorem u62_16_17 : Slice9R s62 62 62 16 432 1296 := certify9R (by decide +kernel)
private theorem run62_16 : Slice9R s62 62 62 16 0 1296 := (link9R (link9R (link9R (link9R u62_16_0 u62_16_1) (link9R u62_16_2 u62_16_3)) (link9R (link9R u62_16_4 u62_16_5) (link9R u62_16_6 (link9R u62_16_7 u62_16_8)))) (link9R (link9R (link9R u62_16_9 u62_16_10) (link9R u62_16_11 u62_16_12)) (link9R (link9R u62_16_13 u62_16_14) (link9R u62_16_15 (link9R u62_16_16 u62_16_17)))))
private theorem u62_17_0 : Slice9R s62 62 62 17 0 9 := certify9R (by decide +kernel)
private theorem u62_17_1 : Slice9R s62 62 62 17 9 11 := certify9R (by decide +kernel)
private theorem u62_17_2 : Slice9R s62 62 62 17 11 13 := certify9R (by decide +kernel)
private theorem u62_17_3 : Slice9R s62 62 62 17 13 41 := certify9R (by decide +kernel)
private theorem u62_17_4 : Slice9R s62 62 62 17 41 45 := certify9R (by decide +kernel)
private theorem u62_17_5 : Slice9R s62 62 62 17 45 47 := certify9R (by decide +kernel)
private theorem u62_17_6 : Slice9R s62 62 62 17 47 76 := certify9R (by decide +kernel)
private theorem u62_17_7 : Slice9R s62 62 62 17 76 81 := certify9R (by decide +kernel)
private theorem u62_17_8 : Slice9R s62 62 62 17 81 83 := certify9R (by decide +kernel)
private theorem u62_17_9 : Slice9R s62 62 62 17 83 114 := certify9R (by decide +kernel)
private theorem u62_17_10 : Slice9R s62 62 62 17 114 117 := certify9R (by decide +kernel)
private theorem u62_17_11 : Slice9R s62 62 62 17 117 150 := certify9R (by decide +kernel)
private theorem u62_17_12 : Slice9R s62 62 62 17 150 185 := certify9R (by decide +kernel)
private theorem u62_17_13 : Slice9R s62 62 62 17 185 256 := certify9R (by decide +kernel)
private theorem u62_17_14 : Slice9R s62 62 62 17 256 362 := certify9R (by decide +kernel)
private theorem u62_17_15 : Slice9R s62 62 62 17 362 1296 := certify9R (by decide +kernel)
private theorem run62_17 : Slice9R s62 62 62 17 0 1296 := (link9R (link9R (link9R (link9R u62_17_0 u62_17_1) (link9R u62_17_2 u62_17_3)) (link9R (link9R u62_17_4 u62_17_5) (link9R u62_17_6 u62_17_7))) (link9R (link9R (link9R u62_17_8 u62_17_9) (link9R u62_17_10 u62_17_11)) (link9R (link9R u62_17_12 u62_17_13) (link9R u62_17_14 u62_17_15))))
private theorem u62_18_0 : Slice9R s62 62 62 18 0 8 := certify9R (by decide +kernel)
private theorem u62_18_1 : Slice9R s62 62 62 18 8 10 := certify9R (by decide +kernel)
private theorem u62_18_2 : Slice9R s62 62 62 18 10 12 := certify9R (by decide +kernel)
private theorem u62_18_3 : Slice9R s62 62 62 18 12 40 := certify9R (by decide +kernel)
private theorem u62_18_4 : Slice9R s62 62 62 18 40 45 := certify9R (by decide +kernel)
private theorem u62_18_5 : Slice9R s62 62 62 18 45 47 := certify9R (by decide +kernel)
private theorem u62_18_6 : Slice9R s62 62 62 18 47 76 := certify9R (by decide +kernel)
private theorem u62_18_7 : Slice9R s62 62 62 18 76 80 := certify9R (by decide +kernel)
private theorem u62_18_8 : Slice9R s62 62 62 18 80 82 := certify9R (by decide +kernel)
private theorem u62_18_9 : Slice9R s62 62 62 18 82 114 := certify9R (by decide +kernel)
private theorem u62_18_10 : Slice9R s62 62 62 18 114 147 := certify9R (by decide +kernel)
private theorem u62_18_11 : Slice9R s62 62 62 18 147 184 := certify9R (by decide +kernel)
private theorem u62_18_12 : Slice9R s62 62 62 18 184 289 := certify9R (by decide +kernel)
private theorem u62_18_13 : Slice9R s62 62 62 18 289 1296 := certify9R (by decide +kernel)
private theorem run62_18 : Slice9R s62 62 62 18 0 1296 := (link9R (link9R (link9R u62_18_0 (link9R u62_18_1 u62_18_2)) (link9R (link9R u62_18_3 u62_18_4) (link9R u62_18_5 u62_18_6))) (link9R (link9R u62_18_7 (link9R u62_18_8 u62_18_9)) (link9R (link9R u62_18_10 u62_18_11) (link9R u62_18_12 u62_18_13))))
private theorem u62_19_0 : Slice9R s62 62 62 19 0 8 := certify9R (by decide +kernel)
private theorem u62_19_1 : Slice9R s62 62 62 19 8 10 := certify9R (by decide +kernel)
private theorem u62_19_2 : Slice9R s62 62 62 19 10 12 := certify9R (by decide +kernel)
private theorem u62_19_3 : Slice9R s62 62 62 19 12 42 := certify9R (by decide +kernel)
private theorem u62_19_4 : Slice9R s62 62 62 19 42 45 := certify9R (by decide +kernel)
private theorem u62_19_5 : Slice9R s62 62 62 19 45 47 := certify9R (by decide +kernel)
private theorem u62_19_6 : Slice9R s62 62 62 19 47 78 := certify9R (by decide +kernel)
private theorem u62_19_7 : Slice9R s62 62 62 19 78 81 := certify9R (by decide +kernel)
private theorem u62_19_8 : Slice9R s62 62 62 19 81 114 := certify9R (by decide +kernel)
private theorem u62_19_9 : Slice9R s62 62 62 19 114 149 := certify9R (by decide +kernel)
private theorem u62_19_10 : Slice9R s62 62 62 19 149 252 := certify9R (by decide +kernel)
private theorem u62_19_11 : Slice9R s62 62 62 19 252 1296 := certify9R (by decide +kernel)
private theorem run62_19 : Slice9R s62 62 62 19 0 1296 := (link9R (link9R (link9R u62_19_0 (link9R u62_19_1 u62_19_2)) (link9R u62_19_3 (link9R u62_19_4 u62_19_5))) (link9R (link9R u62_19_6 (link9R u62_19_7 u62_19_8)) (link9R u62_19_9 (link9R u62_19_10 u62_19_11))))
private theorem u62_20_0 : Slice9R s62 62 62 20 0 8 := certify9R (by decide +kernel)
private theorem u62_20_1 : Slice9R s62 62 62 20 8 10 := certify9R (by decide +kernel)
private theorem u62_20_2 : Slice9R s62 62 62 20 10 40 := certify9R (by decide +kernel)
private theorem u62_20_3 : Slice9R s62 62 62 20 40 44 := certify9R (by decide +kernel)
private theorem u62_20_4 : Slice9R s62 62 62 20 44 46 := certify9R (by decide +kernel)
private theorem u62_20_5 : Slice9R s62 62 62 20 46 78 := certify9R (by decide +kernel)
private theorem u62_20_6 : Slice9R s62 62 62 20 78 110 := certify9R (by decide +kernel)
private theorem u62_20_7 : Slice9R s62 62 62 20 110 147 := certify9R (by decide +kernel)
private theorem u62_20_8 : Slice9R s62 62 62 20 147 253 := certify9R (by decide +kernel)
private theorem u62_20_9 : Slice9R s62 62 62 20 253 1296 := certify9R (by decide +kernel)
private theorem run62_20 : Slice9R s62 62 62 20 0 1296 := (link9R (link9R (link9R u62_20_0 u62_20_1) (link9R u62_20_2 (link9R u62_20_3 u62_20_4))) (link9R (link9R u62_20_5 u62_20_6) (link9R u62_20_7 (link9R u62_20_8 u62_20_9))))
private theorem u62_21_0 : Slice9R s62 62 62 21 0 8 := certify9R (by decide +kernel)
private theorem u62_21_1 : Slice9R s62 62 62 21 8 10 := certify9R (by decide +kernel)
private theorem u62_21_2 : Slice9R s62 62 62 21 10 42 := certify9R (by decide +kernel)
private theorem u62_21_3 : Slice9R s62 62 62 21 42 45 := certify9R (by decide +kernel)
private theorem u62_21_4 : Slice9R s62 62 62 21 45 78 := certify9R (by decide +kernel)
private theorem u62_21_5 : Slice9R s62 62 62 21 78 113 := certify9R (by decide +kernel)
private theorem u62_21_6 : Slice9R s62 62 62 21 113 218 := certify9R (by decide +kernel)
private theorem u62_21_7 : Slice9R s62 62 62 21 218 1296 := certify9R (by decide +kernel)
private theorem run62_21 : Slice9R s62 62 62 21 0 1296 := (link9R (link9R (link9R u62_21_0 u62_21_1) (link9R u62_21_2 u62_21_3)) (link9R (link9R u62_21_4 u62_21_5) (link9R u62_21_6 u62_21_7)))
private theorem u62_22_0 : Slice9R s62 62 62 22 0 7 := certify9R (by decide +kernel)
private theorem u62_22_1 : Slice9R s62 62 62 22 7 9 := certify9R (by decide +kernel)
private theorem u62_22_2 : Slice9R s62 62 62 22 9 39 := certify9R (by decide +kernel)
private theorem u62_22_3 : Slice9R s62 62 62 22 39 43 := certify9R (by decide +kernel)
private theorem u62_22_4 : Slice9R s62 62 62 22 43 76 := certify9R (by decide +kernel)
private theorem u62_22_5 : Slice9R s62 62 62 22 76 112 := certify9R (by decide +kernel)
private theorem u62_22_6 : Slice9R s62 62 62 22 112 253 := certify9R (by decide +kernel)
private theorem u62_22_7 : Slice9R s62 62 62 22 253 1296 := certify9R (by decide +kernel)
private theorem run62_22 : Slice9R s62 62 62 22 0 1296 := (link9R (link9R (link9R u62_22_0 u62_22_1) (link9R u62_22_2 u62_22_3)) (link9R (link9R u62_22_4 u62_22_5) (link9R u62_22_6 u62_22_7)))
private theorem u62_23_0 : Slice9R s62 62 62 23 0 7 := certify9R (by decide +kernel)
private theorem u62_23_1 : Slice9R s62 62 62 23 7 9 := certify9R (by decide +kernel)
private theorem u62_23_2 : Slice9R s62 62 62 23 9 42 := certify9R (by decide +kernel)
private theorem u62_23_3 : Slice9R s62 62 62 23 42 76 := certify9R (by decide +kernel)
private theorem u62_23_4 : Slice9R s62 62 62 23 76 182 := certify9R (by decide +kernel)
private theorem u62_23_5 : Slice9R s62 62 62 23 182 1296 := certify9R (by decide +kernel)
private theorem run62_23 : Slice9R s62 62 62 23 0 1296 := (link9R (link9R u62_23_0 (link9R u62_23_1 u62_23_2)) (link9R u62_23_3 (link9R u62_23_4 u62_23_5)))
private theorem u62_24_0 : Slice9R s62 62 62 24 0 7 := certify9R (by decide +kernel)
private theorem u62_24_1 : Slice9R s62 62 62 24 7 40 := certify9R (by decide +kernel)
private theorem u62_24_2 : Slice9R s62 62 62 24 40 76 := certify9R (by decide +kernel)
private theorem u62_24_3 : Slice9R s62 62 62 24 76 1296 := certify9R (by decide +kernel)
private theorem run62_24 : Slice9R s62 62 62 24 0 1296 := (link9R (link9R u62_24_0 u62_24_1) (link9R u62_24_2 u62_24_3))
private theorem u62_25_0 : Slice9R s62 62 62 25 0 7 := certify9R (by decide +kernel)
private theorem u62_25_1 : Slice9R s62 62 62 25 7 73 := certify9R (by decide +kernel)
private theorem u62_25_2 : Slice9R s62 62 62 25 73 1296 := certify9R (by decide +kernel)
private theorem run62_25 : Slice9R s62 62 62 25 0 1296 := (link9R u62_25_0 (link9R u62_25_1 u62_25_2))
private theorem u62_26_0 : Slice9R s62 62 62 26 0 38 := certify9R (by decide +kernel)
private theorem u62_26_1 : Slice9R s62 62 62 26 38 1296 := certify9R (by decide +kernel)
private theorem run62_26 : Slice9R s62 62 62 26 0 1296 := (link9R u62_26_0 u62_26_1)
private theorem u62_27_0 : Slice9R s62 62 62 27 0 73 := certify9R (by decide +kernel)
private theorem u62_27_1 : Slice9R s62 62 62 27 73 1296 := certify9R (by decide +kernel)
private theorem run62_27 : Slice9R s62 62 62 27 0 1296 := (link9R u62_27_0 u62_27_1)
private theorem u62_28_0 : Slice9R s62 62 62 28 0 1296 := certify9R (by decide +kernel)
private theorem run62_28 : Slice9R s62 62 62 28 0 1296 := u62_28_0
private theorem u62_29_0 : Slice9R s62 62 62 29 0 1296 := certify9R (by decide +kernel)
private theorem run62_29 : Slice9R s62 62 62 29 0 1296 := u62_29_0
private theorem u62_30_0 : Slice9R s62 62 62 30 0 1296 := certify9R (by decide +kernel)
private theorem run62_30 : Slice9R s62 62 62 30 0 1296 := u62_30_0
private theorem u62_31_0 : Slice9R s62 62 62 31 0 1296 := certify9R (by decide +kernel)
private theorem run62_31 : Slice9R s62 62 62 31 0 1296 := u62_31_0
private theorem u62_32_0 : Slice9R s62 62 62 32 0 1296 := certify9R (by decide +kernel)
private theorem run62_32 : Slice9R s62 62 62 32 0 1296 := u62_32_0
theorem full62 : Full9R s62 62 62 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run62_7
  by_cases e8 : q = 8
  · subst q; exact run62_8
  by_cases e9 : q = 9
  · subst q; exact run62_9
  by_cases e10 : q = 10
  · subst q; exact run62_10
  by_cases e11 : q = 11
  · subst q; exact run62_11
  by_cases e12 : q = 12
  · subst q; exact run62_12
  by_cases e13 : q = 13
  · subst q; exact run62_13
  by_cases e14 : q = 14
  · subst q; exact run62_14
  by_cases e15 : q = 15
  · subst q; exact run62_15
  by_cases e16 : q = 16
  · subst q; exact run62_16
  by_cases e17 : q = 17
  · subst q; exact run62_17
  by_cases e18 : q = 18
  · subst q; exact run62_18
  by_cases e19 : q = 19
  · subst q; exact run62_19
  by_cases e20 : q = 20
  · subst q; exact run62_20
  by_cases e21 : q = 21
  · subst q; exact run62_21
  by_cases e22 : q = 22
  · subst q; exact run62_22
  by_cases e23 : q = 23
  · subst q; exact run62_23
  by_cases e24 : q = 24
  · subst q; exact run62_24
  by_cases e25 : q = 25
  · subst q; exact run62_25
  by_cases e26 : q = 26
  · subst q; exact run62_26
  by_cases e27 : q = 27
  · subst q; exact run62_27
  by_cases e28 : q = 28
  · subst q; exact run62_28
  by_cases e29 : q = 29
  · subst q; exact run62_29
  by_cases e30 : q = 30
  · subst q; exact run62_30
  by_cases e31 : q = 31
  · subst q; exact run62_31
  by_cases e32 : q = 32
  · subst q; exact run62_32
  omega
end E612.Odd.Keel.Low
