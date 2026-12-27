import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s77 : Stream := keelInput% 77 77 ".lake/keel/77-77.bin"
theorem grid77 : grid 77 = true := by decide +kernel
theorem page77 : pages s77 77 77 = true := by decide +kernel
theorem cap77 : SharpR s77 77 77 := by unfold SharpR; decide +kernel
private theorem u77_7_0 : Slice9R s77 77 77 7 0 1296 := certify9R (by decide +kernel)
private theorem run77_7 : Slice9R s77 77 77 7 0 1296 := u77_7_0
private theorem u77_8_0 : Slice9R s77 77 77 8 0 1296 := certify9R (by decide +kernel)
private theorem run77_8 : Slice9R s77 77 77 8 0 1296 := u77_8_0
private theorem u77_9_0 : Slice9R s77 77 77 9 0 30 := certify9R (by decide +kernel)
private theorem u77_9_1 : Slice9R s77 77 77 9 30 64 := certify9R (by decide +kernel)
private theorem u77_9_2 : Slice9R s77 77 77 9 64 973 := certify9R (by decide +kernel)
private theorem u77_9_3 : Slice9R s77 77 77 9 973 1296 := certify9R (by decide +kernel)
private theorem run77_9 : Slice9R s77 77 77 9 0 1296 := (link9R (link9R u77_9_0 u77_9_1) (link9R u77_9_2 u77_9_3))
private theorem u77_10_0 : Slice9R s77 77 77 10 0 23 := certify9R (by decide +kernel)
private theorem u77_10_1 : Slice9R s77 77 77 10 23 27 := certify9R (by decide +kernel)
private theorem u77_10_2 : Slice9R s77 77 77 10 27 55 := certify9R (by decide +kernel)
private theorem u77_10_3 : Slice9R s77 77 77 10 55 59 := certify9R (by decide +kernel)
private theorem u77_10_4 : Slice9R s77 77 77 10 59 89 := certify9R (by decide +kernel)
private theorem u77_10_5 : Slice9R s77 77 77 10 89 93 := certify9R (by decide +kernel)
private theorem u77_10_6 : Slice9R s77 77 77 10 93 125 := certify9R (by decide +kernel)
private theorem u77_10_7 : Slice9R s77 77 77 10 125 160 := certify9R (by decide +kernel)
private theorem u77_10_8 : Slice9R s77 77 77 10 160 686 := certify9R (by decide +kernel)
private theorem u77_10_9 : Slice9R s77 77 77 10 686 901 := certify9R (by decide +kernel)
private theorem u77_10_10 : Slice9R s77 77 77 10 901 1296 := certify9R (by decide +kernel)
private theorem run77_10 : Slice9R s77 77 77 10 0 1296 := (link9R (link9R (link9R u77_10_0 u77_10_1) (link9R u77_10_2 (link9R u77_10_3 u77_10_4))) (link9R (link9R u77_10_5 (link9R u77_10_6 u77_10_7)) (link9R u77_10_8 (link9R u77_10_9 u77_10_10))))
private theorem u77_11_0 : Slice9R s77 77 77 11 0 19 := certify9R (by decide +kernel)
private theorem u77_11_1 : Slice9R s77 77 77 11 19 22 := certify9R (by decide +kernel)
private theorem u77_11_2 : Slice9R s77 77 77 11 22 25 := certify9R (by decide +kernel)
private theorem u77_11_3 : Slice9R s77 77 77 11 25 52 := certify9R (by decide +kernel)
private theorem u77_11_4 : Slice9R s77 77 77 11 52 55 := certify9R (by decide +kernel)
private theorem u77_11_5 : Slice9R s77 77 77 11 55 58 := certify9R (by decide +kernel)
private theorem u77_11_6 : Slice9R s77 77 77 11 58 86 := certify9R (by decide +kernel)
private theorem u77_11_7 : Slice9R s77 77 77 11 86 89 := certify9R (by decide +kernel)
private theorem u77_11_8 : Slice9R s77 77 77 11 89 92 := certify9R (by decide +kernel)
private theorem u77_11_9 : Slice9R s77 77 77 11 92 122 := certify9R (by decide +kernel)
private theorem u77_11_10 : Slice9R s77 77 77 11 122 125 := certify9R (by decide +kernel)
private theorem u77_11_11 : Slice9R s77 77 77 11 125 157 := certify9R (by decide +kernel)
private theorem u77_11_12 : Slice9R s77 77 77 11 157 192 := certify9R (by decide +kernel)
private theorem u77_11_13 : Slice9R s77 77 77 11 192 612 := certify9R (by decide +kernel)
private theorem u77_11_14 : Slice9R s77 77 77 11 612 722 := certify9R (by decide +kernel)
private theorem u77_11_15 : Slice9R s77 77 77 11 722 1296 := certify9R (by decide +kernel)
private theorem run77_11 : Slice9R s77 77 77 11 0 1296 := (link9R (link9R (link9R (link9R u77_11_0 u77_11_1) (link9R u77_11_2 u77_11_3)) (link9R (link9R u77_11_4 u77_11_5) (link9R u77_11_6 u77_11_7))) (link9R (link9R (link9R u77_11_8 u77_11_9) (link9R u77_11_10 u77_11_11)) (link9R (link9R u77_11_12 u77_11_13) (link9R u77_11_14 u77_11_15))))
private theorem u77_12_0 : Slice9R s77 77 77 12 0 16 := certify9R (by decide +kernel)
private theorem u77_12_1 : Slice9R s77 77 77 12 16 18 := certify9R (by decide +kernel)
private theorem u77_12_2 : Slice9R s77 77 77 12 18 20 := certify9R (by decide +kernel)
private theorem u77_12_3 : Slice9R s77 77 77 12 20 22 := certify9R (by decide +kernel)
private theorem u77_12_4 : Slice9R s77 77 77 12 22 24 := certify9R (by decide +kernel)
private theorem u77_12_5 : Slice9R s77 77 77 12 24 50 := certify9R (by decide +kernel)
private theorem u77_12_6 : Slice9R s77 77 77 12 50 52 := certify9R (by decide +kernel)
private theorem u77_12_7 : Slice9R s77 77 77 12 52 54 := certify9R (by decide +kernel)
private theorem u77_12_8 : Slice9R s77 77 77 12 54 56 := certify9R (by decide +kernel)
private theorem u77_12_9 : Slice9R s77 77 77 12 56 84 := certify9R (by decide +kernel)
private theorem u77_12_10 : Slice9R s77 77 77 12 84 86 := certify9R (by decide +kernel)
private theorem u77_12_11 : Slice9R s77 77 77 12 86 88 := certify9R (by decide +kernel)
private theorem u77_12_12 : Slice9R s77 77 77 12 88 90 := certify9R (by decide +kernel)
private theorem u77_12_13 : Slice9R s77 77 77 12 90 121 := certify9R (by decide +kernel)
private theorem u77_12_14 : Slice9R s77 77 77 12 121 123 := certify9R (by decide +kernel)
private theorem u77_12_15 : Slice9R s77 77 77 12 123 154 := certify9R (by decide +kernel)
private theorem u77_12_16 : Slice9R s77 77 77 12 154 157 := certify9R (by decide +kernel)
private theorem u77_12_17 : Slice9R s77 77 77 12 157 294 := certify9R (by decide +kernel)
private theorem u77_12_18 : Slice9R s77 77 77 12 294 507 := certify9R (by decide +kernel)
private theorem u77_12_19 : Slice9R s77 77 77 12 507 649 := certify9R (by decide +kernel)
private theorem u77_12_20 : Slice9R s77 77 77 12 649 1296 := certify9R (by decide +kernel)
private theorem run77_12 : Slice9R s77 77 77 12 0 1296 := (link9R (link9R (link9R (link9R u77_12_0 u77_12_1) (link9R u77_12_2 (link9R u77_12_3 u77_12_4))) (link9R (link9R u77_12_5 u77_12_6) (link9R u77_12_7 (link9R u77_12_8 u77_12_9)))) (link9R (link9R (link9R u77_12_10 u77_12_11) (link9R u77_12_12 (link9R u77_12_13 u77_12_14))) (link9R (link9R u77_12_15 (link9R u77_12_16 u77_12_17)) (link9R u77_12_18 (link9R u77_12_19 u77_12_20)))))
private theorem u77_13_0 : Slice9R s77 77 77 13 0 15 := certify9R (by decide +kernel)
private theorem u77_13_1 : Slice9R s77 77 77 13 15 17 := certify9R (by decide +kernel)
private theorem u77_13_2 : Slice9R s77 77 77 13 17 19 := certify9R (by decide +kernel)
private theorem u77_13_3 : Slice9R s77 77 77 13 19 21 := certify9R (by decide +kernel)
private theorem u77_13_4 : Slice9R s77 77 77 13 21 48 := certify9R (by decide +kernel)
private theorem u77_13_5 : Slice9R s77 77 77 13 48 50 := certify9R (by decide +kernel)
private theorem u77_13_6 : Slice9R s77 77 77 13 50 52 := certify9R (by decide +kernel)
private theorem u77_13_7 : Slice9R s77 77 77 13 52 54 := certify9R (by decide +kernel)
private theorem u77_13_8 : Slice9R s77 77 77 13 54 83 := certify9R (by decide +kernel)
private theorem u77_13_9 : Slice9R s77 77 77 13 83 85 := certify9R (by decide +kernel)
private theorem u77_13_10 : Slice9R s77 77 77 13 85 87 := certify9R (by decide +kernel)
private theorem u77_13_11 : Slice9R s77 77 77 13 87 118 := certify9R (by decide +kernel)
private theorem u77_13_12 : Slice9R s77 77 77 13 118 120 := certify9R (by decide +kernel)
private theorem u77_13_13 : Slice9R s77 77 77 13 120 153 := certify9R (by decide +kernel)
private theorem u77_13_14 : Slice9R s77 77 77 13 153 155 := certify9R (by decide +kernel)
private theorem u77_13_15 : Slice9R s77 77 77 13 155 223 := certify9R (by decide +kernel)
private theorem u77_13_16 : Slice9R s77 77 77 13 223 363 := certify9R (by decide +kernel)
private theorem u77_13_17 : Slice9R s77 77 77 13 363 471 := certify9R (by decide +kernel)
private theorem u77_13_18 : Slice9R s77 77 77 13 471 685 := certify9R (by decide +kernel)
private theorem u77_13_19 : Slice9R s77 77 77 13 685 1296 := certify9R (by decide +kernel)
private theorem run77_13 : Slice9R s77 77 77 13 0 1296 := (link9R (link9R (link9R (link9R u77_13_0 u77_13_1) (link9R u77_13_2 (link9R u77_13_3 u77_13_4))) (link9R (link9R u77_13_5 u77_13_6) (link9R u77_13_7 (link9R u77_13_8 u77_13_9)))) (link9R (link9R (link9R u77_13_10 u77_13_11) (link9R u77_13_12 (link9R u77_13_13 u77_13_14))) (link9R (link9R u77_13_15 u77_13_16) (link9R u77_13_17 (link9R u77_13_18 u77_13_19)))))
private theorem u77_14_0 : Slice9R s77 77 77 14 0 12 := certify9R (by decide +kernel)
private theorem u77_14_1 : Slice9R s77 77 77 14 12 14 := certify9R (by decide +kernel)
private theorem u77_14_2 : Slice9R s77 77 77 14 14 16 := certify9R (by decide +kernel)
private theorem u77_14_3 : Slice9R s77 77 77 14 16 18 := certify9R (by decide +kernel)
private theorem u77_14_4 : Slice9R s77 77 77 14 18 20 := certify9R (by decide +kernel)
private theorem u77_14_5 : Slice9R s77 77 77 14 20 46 := certify9R (by decide +kernel)
private theorem u77_14_6 : Slice9R s77 77 77 14 46 48 := certify9R (by decide +kernel)
private theorem u77_14_7 : Slice9R s77 77 77 14 48 50 := certify9R (by decide +kernel)
private theorem u77_14_8 : Slice9R s77 77 77 14 50 52 := certify9R (by decide +kernel)
private theorem u77_14_9 : Slice9R s77 77 77 14 52 76 := certify9R (by decide +kernel)
private theorem u77_14_10 : Slice9R s77 77 77 14 76 82 := certify9R (by decide +kernel)
private theorem u77_14_11 : Slice9R s77 77 77 14 82 84 := certify9R (by decide +kernel)
private theorem u77_14_12 : Slice9R s77 77 77 14 84 86 := certify9R (by decide +kernel)
private theorem u77_14_13 : Slice9R s77 77 77 14 86 116 := certify9R (by decide +kernel)
private theorem u77_14_14 : Slice9R s77 77 77 14 116 118 := certify9R (by decide +kernel)
private theorem u77_14_15 : Slice9R s77 77 77 14 118 120 := certify9R (by decide +kernel)
private theorem u77_14_16 : Slice9R s77 77 77 14 120 152 := certify9R (by decide +kernel)
private theorem u77_14_17 : Slice9R s77 77 77 14 152 154 := certify9R (by decide +kernel)
private theorem u77_14_18 : Slice9R s77 77 77 14 154 187 := certify9R (by decide +kernel)
private theorem u77_14_19 : Slice9R s77 77 77 14 187 222 := certify9R (by decide +kernel)
private theorem u77_14_20 : Slice9R s77 77 77 14 222 292 := certify9R (by decide +kernel)
private theorem u77_14_21 : Slice9R s77 77 77 14 292 362 := certify9R (by decide +kernel)
private theorem u77_14_22 : Slice9R s77 77 77 14 362 434 := certify9R (by decide +kernel)
private theorem u77_14_23 : Slice9R s77 77 77 14 434 613 := certify9R (by decide +kernel)
private theorem u77_14_24 : Slice9R s77 77 77 14 613 1296 := certify9R (by decide +kernel)
private theorem run77_14 : Slice9R s77 77 77 14 0 1296 := (link9R (link9R (link9R (link9R u77_14_0 (link9R u77_14_1 u77_14_2)) (link9R u77_14_3 (link9R u77_14_4 u77_14_5))) (link9R (link9R u77_14_6 (link9R u77_14_7 u77_14_8)) (link9R u77_14_9 (link9R u77_14_10 u77_14_11)))) (link9R (link9R (link9R u77_14_12 (link9R u77_14_13 u77_14_14)) (link9R u77_14_15 (link9R u77_14_16 u77_14_17))) (link9R (link9R u77_14_18 (link9R u77_14_19 u77_14_20)) (link9R (link9R u77_14_21 u77_14_22) (link9R u77_14_23 u77_14_24)))))
private theorem u77_15_0 : Slice9R s77 77 77 15 0 10 := certify9R (by decide +kernel)
private theorem u77_15_1 : Slice9R s77 77 77 15 10 12 := certify9R (by decide +kernel)
private theorem u77_15_2 : Slice9R s77 77 77 15 12 14 := certify9R (by decide +kernel)
private theorem u77_15_3 : Slice9R s77 77 77 15 14 16 := certify9R (by decide +kernel)
private theorem u77_15_4 : Slice9R s77 77 77 15 16 18 := certify9R (by decide +kernel)
private theorem u77_15_5 : Slice9R s77 77 77 15 18 44 := certify9R (by decide +kernel)
private theorem u77_15_6 : Slice9R s77 77 77 15 44 47 := certify9R (by decide +kernel)
private theorem u77_15_7 : Slice9R s77 77 77 15 47 49 := certify9R (by decide +kernel)
private theorem u77_15_8 : Slice9R s77 77 77 15 49 51 := certify9R (by decide +kernel)
private theorem u77_15_9 : Slice9R s77 77 77 15 51 79 := certify9R (by decide +kernel)
private theorem u77_15_10 : Slice9R s77 77 77 15 79 82 := certify9R (by decide +kernel)
private theorem u77_15_11 : Slice9R s77 77 77 15 82 84 := certify9R (by decide +kernel)
private theorem u77_15_12 : Slice9R s77 77 77 15 84 110 := certify9R (by decide +kernel)
private theorem u77_15_13 : Slice9R s77 77 77 15 110 116 := certify9R (by decide +kernel)
private theorem u77_15_14 : Slice9R s77 77 77 15 116 118 := certify9R (by decide +kernel)
private theorem u77_15_15 : Slice9R s77 77 77 15 118 147 := certify9R (by decide +kernel)
private theorem u77_15_16 : Slice9R s77 77 77 15 147 152 := certify9R (by decide +kernel)
private theorem u77_15_17 : Slice9R s77 77 77 15 152 184 := certify9R (by decide +kernel)
private theorem u77_15_18 : Slice9R s77 77 77 15 184 218 := certify9R (by decide +kernel)
private theorem u77_15_19 : Slice9R s77 77 77 15 218 256 := certify9R (by decide +kernel)
private theorem u77_15_20 : Slice9R s77 77 77 15 256 325 := certify9R (by decide +kernel)
private theorem u77_15_21 : Slice9R s77 77 77 15 325 397 := certify9R (by decide +kernel)
private theorem u77_15_22 : Slice9R s77 77 77 15 397 541 := certify9R (by decide +kernel)
private theorem u77_15_23 : Slice9R s77 77 77 15 541 1296 := certify9R (by decide +kernel)
private theorem run77_15 : Slice9R s77 77 77 15 0 1296 := (link9R (link9R (link9R (link9R u77_15_0 (link9R u77_15_1 u77_15_2)) (link9R u77_15_3 (link9R u77_15_4 u77_15_5))) (link9R (link9R u77_15_6 (link9R u77_15_7 u77_15_8)) (link9R u77_15_9 (link9R u77_15_10 u77_15_11)))) (link9R (link9R (link9R u77_15_12 (link9R u77_15_13 u77_15_14)) (link9R u77_15_15 (link9R u77_15_16 u77_15_17))) (link9R (link9R u77_15_18 (link9R u77_15_19 u77_15_20)) (link9R u77_15_21 (link9R u77_15_22 u77_15_23)))))
private theorem u77_16_0 : Slice9R s77 77 77 16 0 9 := certify9R (by decide +kernel)
private theorem u77_16_1 : Slice9R s77 77 77 16 9 11 := certify9R (by decide +kernel)
private theorem u77_16_2 : Slice9R s77 77 77 16 11 13 := certify9R (by decide +kernel)
private theorem u77_16_3 : Slice9R s77 77 77 16 13 15 := certify9R (by decide +kernel)
private theorem u77_16_4 : Slice9R s77 77 77 16 15 38 := certify9R (by decide +kernel)
private theorem u77_16_5 : Slice9R s77 77 77 16 38 44 := certify9R (by decide +kernel)
private theorem u77_16_6 : Slice9R s77 77 77 16 44 46 := certify9R (by decide +kernel)
private theorem u77_16_7 : Slice9R s77 77 77 16 46 48 := certify9R (by decide +kernel)
private theorem u77_16_8 : Slice9R s77 77 77 16 48 74 := certify9R (by decide +kernel)
private theorem u77_16_9 : Slice9R s77 77 77 16 74 80 := certify9R (by decide +kernel)
private theorem u77_16_10 : Slice9R s77 77 77 16 80 82 := certify9R (by decide +kernel)
private theorem u77_16_11 : Slice9R s77 77 77 16 82 84 := certify9R (by decide +kernel)
private theorem u77_16_12 : Slice9R s77 77 77 16 84 114 := certify9R (by decide +kernel)
private theorem u77_16_13 : Slice9R s77 77 77 16 114 117 := certify9R (by decide +kernel)
private theorem u77_16_14 : Slice9R s77 77 77 16 117 147 := certify9R (by decide +kernel)
private theorem u77_16_15 : Slice9R s77 77 77 16 147 151 := certify9R (by decide +kernel)
private theorem u77_16_16 : Slice9R s77 77 77 16 151 184 := certify9R (by decide +kernel)
private theorem u77_16_17 : Slice9R s77 77 77 16 184 220 := certify9R (by decide +kernel)
private theorem u77_16_18 : Slice9R s77 77 77 16 220 288 := certify9R (by decide +kernel)
private theorem u77_16_19 : Slice9R s77 77 77 16 288 360 := certify9R (by decide +kernel)
private theorem u77_16_20 : Slice9R s77 77 77 16 360 469 := certify9R (by decide +kernel)
private theorem u77_16_21 : Slice9R s77 77 77 16 469 1296 := certify9R (by decide +kernel)
private theorem run77_16 : Slice9R s77 77 77 16 0 1296 := (link9R (link9R (link9R (link9R u77_16_0 u77_16_1) (link9R u77_16_2 (link9R u77_16_3 u77_16_4))) (link9R (link9R u77_16_5 (link9R u77_16_6 u77_16_7)) (link9R u77_16_8 (link9R u77_16_9 u77_16_10)))) (link9R (link9R (link9R u77_16_11 u77_16_12) (link9R u77_16_13 (link9R u77_16_14 u77_16_15))) (link9R (link9R u77_16_16 (link9R u77_16_17 u77_16_18)) (link9R u77_16_19 (link9R u77_16_20 u77_16_21)))))
private theorem u77_17_0 : Slice9R s77 77 77 17 0 8 := certify9R (by decide +kernel)
private theorem u77_17_1 : Slice9R s77 77 77 17 8 10 := certify9R (by decide +kernel)
private theorem u77_17_2 : Slice9R s77 77 77 17 10 12 := certify9R (by decide +kernel)
private theorem u77_17_3 : Slice9R s77 77 77 17 12 14 := certify9R (by decide +kernel)
private theorem u77_17_4 : Slice9R s77 77 77 17 14 42 := certify9R (by decide +kernel)
private theorem u77_17_5 : Slice9R s77 77 77 17 42 45 := certify9R (by decide +kernel)
private theorem u77_17_6 : Slice9R s77 77 77 17 45 47 := certify9R (by decide +kernel)
private theorem u77_17_7 : Slice9R s77 77 77 17 47 73 := certify9R (by decide +kernel)
private theorem u77_17_8 : Slice9R s77 77 77 17 73 79 := certify9R (by decide +kernel)
private theorem u77_17_9 : Slice9R s77 77 77 17 79 81 := certify9R (by decide +kernel)
private theorem u77_17_10 : Slice9R s77 77 77 17 81 83 := certify9R (by decide +kernel)
private theorem u77_17_11 : Slice9R s77 77 77 17 83 113 := certify9R (by decide +kernel)
private theorem u77_17_12 : Slice9R s77 77 77 17 113 116 := certify9R (by decide +kernel)
private theorem u77_17_13 : Slice9R s77 77 77 17 116 147 := certify9R (by decide +kernel)
private theorem u77_17_14 : Slice9R s77 77 77 17 147 151 := certify9R (by decide +kernel)
private theorem u77_17_15 : Slice9R s77 77 77 17 151 185 := certify9R (by decide +kernel)
private theorem u77_17_16 : Slice9R s77 77 77 17 185 254 := certify9R (by decide +kernel)
private theorem u77_17_17 : Slice9R s77 77 77 17 254 325 := certify9R (by decide +kernel)
private theorem u77_17_18 : Slice9R s77 77 77 17 325 468 := certify9R (by decide +kernel)
private theorem u77_17_19 : Slice9R s77 77 77 17 468 1296 := certify9R (by decide +kernel)
private theorem run77_17 : Slice9R s77 77 77 17 0 1296 := (link9R (link9R (link9R (link9R u77_17_0 u77_17_1) (link9R u77_17_2 (link9R u77_17_3 u77_17_4))) (link9R (link9R u77_17_5 u77_17_6) (link9R u77_17_7 (link9R u77_17_8 u77_17_9)))) (link9R (link9R (link9R u77_17_10 u77_17_11) (link9R u77_17_12 (link9R u77_17_13 u77_17_14))) (link9R (link9R u77_17_15 u77_17_16) (link9R u77_17_17 (link9R u77_17_18 u77_17_19)))))
private theorem u77_18_0 : Slice9R s77 77 77 18 0 8 := certify9R (by decide +kernel)
private theorem u77_18_1 : Slice9R s77 77 77 18 8 10 := certify9R (by decide +kernel)
private theorem u77_18_2 : Slice9R s77 77 77 18 10 12 := certify9R (by decide +kernel)
private theorem u77_18_3 : Slice9R s77 77 77 18 12 37 := certify9R (by decide +kernel)
private theorem u77_18_4 : Slice9R s77 77 77 18 37 43 := certify9R (by decide +kernel)
private theorem u77_18_5 : Slice9R s77 77 77 18 43 45 := certify9R (by decide +kernel)
private theorem u77_18_6 : Slice9R s77 77 77 18 45 47 := certify9R (by decide +kernel)
private theorem u77_18_7 : Slice9R s77 77 77 18 47 77 := certify9R (by decide +kernel)
private theorem u77_18_8 : Slice9R s77 77 77 18 77 80 := certify9R (by decide +kernel)
private theorem u77_18_9 : Slice9R s77 77 77 18 80 82 := certify9R (by decide +kernel)
private theorem u77_18_10 : Slice9R s77 77 77 18 82 113 := certify9R (by decide +kernel)
private theorem u77_18_11 : Slice9R s77 77 77 18 113 116 := certify9R (by decide +kernel)
private theorem u77_18_12 : Slice9R s77 77 77 18 116 149 := certify9R (by decide +kernel)
private theorem u77_18_13 : Slice9R s77 77 77 18 149 184 := certify9R (by decide +kernel)
private theorem u77_18_14 : Slice9R s77 77 77 18 184 254 := certify9R (by decide +kernel)
private theorem u77_18_15 : Slice9R s77 77 77 18 254 360 := certify9R (by decide +kernel)
private theorem u77_18_16 : Slice9R s77 77 77 18 360 1296 := certify9R (by decide +kernel)
private theorem run77_18 : Slice9R s77 77 77 18 0 1296 := (link9R (link9R (link9R (link9R u77_18_0 u77_18_1) (link9R u77_18_2 u77_18_3)) (link9R (link9R u77_18_4 u77_18_5) (link9R u77_18_6 u77_18_7))) (link9R (link9R (link9R u77_18_8 u77_18_9) (link9R u77_18_10 u77_18_11)) (link9R (link9R u77_18_12 u77_18_13) (link9R u77_18_14 (link9R u77_18_15 u77_18_16)))))
private theorem u77_19_0 : Slice9R s77 77 77 19 0 7 := certify9R (by decide +kernel)
private theorem u77_19_1 : Slice9R s77 77 77 19 7 9 := certify9R (by decide +kernel)
private theorem u77_19_2 : Slice9R s77 77 77 19 9 11 := certify9R (by decide +kernel)
private theorem u77_19_3 : Slice9R s77 77 77 19 11 37 := certify9R (by decide +kernel)
private theorem u77_19_4 : Slice9R s77 77 77 19 37 43 := certify9R (by decide +kernel)
private theorem u77_19_5 : Slice9R s77 77 77 19 43 45 := certify9R (by decide +kernel)
private theorem u77_19_6 : Slice9R s77 77 77 19 45 47 := certify9R (by decide +kernel)
private theorem u77_19_7 : Slice9R s77 77 77 19 47 77 := certify9R (by decide +kernel)
private theorem u77_19_8 : Slice9R s77 77 77 19 77 80 := certify9R (by decide +kernel)
private theorem u77_19_9 : Slice9R s77 77 77 19 80 110 := certify9R (by decide +kernel)
private theorem u77_19_10 : Slice9R s77 77 77 19 110 115 := certify9R (by decide +kernel)
private theorem u77_19_11 : Slice9R s77 77 77 19 115 149 := certify9R (by decide +kernel)
private theorem u77_19_12 : Slice9R s77 77 77 19 149 218 := certify9R (by decide +kernel)
private theorem u77_19_13 : Slice9R s77 77 77 19 218 324 := certify9R (by decide +kernel)
private theorem u77_19_14 : Slice9R s77 77 77 19 324 1296 := certify9R (by decide +kernel)
private theorem run77_19 : Slice9R s77 77 77 19 0 1296 := (link9R (link9R (link9R u77_19_0 (link9R u77_19_1 u77_19_2)) (link9R (link9R u77_19_3 u77_19_4) (link9R u77_19_5 u77_19_6))) (link9R (link9R (link9R u77_19_7 u77_19_8) (link9R u77_19_9 u77_19_10)) (link9R (link9R u77_19_11 u77_19_12) (link9R u77_19_13 u77_19_14))))
private theorem u77_20_0 : Slice9R s77 77 77 20 0 7 := certify9R (by decide +kernel)
private theorem u77_20_1 : Slice9R s77 77 77 20 7 9 := certify9R (by decide +kernel)
private theorem u77_20_2 : Slice9R s77 77 77 20 9 11 := certify9R (by decide +kernel)
private theorem u77_20_3 : Slice9R s77 77 77 20 11 41 := certify9R (by decide +kernel)
private theorem u77_20_4 : Slice9R s77 77 77 20 41 44 := certify9R (by decide +kernel)
private theorem u77_20_5 : Slice9R s77 77 77 20 44 46 := certify9R (by decide +kernel)
private theorem u77_20_6 : Slice9R s77 77 77 20 46 77 := certify9R (by decide +kernel)
private theorem u77_20_7 : Slice9R s77 77 77 20 77 80 := certify9R (by decide +kernel)
private theorem u77_20_8 : Slice9R s77 77 77 20 80 113 := certify9R (by decide +kernel)
private theorem u77_20_9 : Slice9R s77 77 77 20 113 148 := certify9R (by decide +kernel)
private theorem u77_20_10 : Slice9R s77 77 77 20 148 219 := certify9R (by decide +kernel)
private theorem u77_20_11 : Slice9R s77 77 77 20 219 396 := certify9R (by decide +kernel)
private theorem u77_20_12 : Slice9R s77 77 77 20 396 1296 := certify9R (by decide +kernel)
private theorem run77_20 : Slice9R s77 77 77 20 0 1296 := (link9R (link9R (link9R u77_20_0 (link9R u77_20_1 u77_20_2)) (link9R u77_20_3 (link9R u77_20_4 u77_20_5))) (link9R (link9R u77_20_6 (link9R u77_20_7 u77_20_8)) (link9R (link9R u77_20_9 u77_20_10) (link9R u77_20_11 u77_20_12))))
private theorem u77_21_0 : Slice9R s77 77 77 21 0 7 := certify9R (by decide +kernel)
private theorem u77_21_1 : Slice9R s77 77 77 21 7 9 := certify9R (by decide +kernel)
private theorem u77_21_2 : Slice9R s77 77 77 21 9 37 := certify9R (by decide +kernel)
private theorem u77_21_3 : Slice9R s77 77 77 21 37 43 := certify9R (by decide +kernel)
private theorem u77_21_4 : Slice9R s77 77 77 21 43 45 := certify9R (by decide +kernel)
private theorem u77_21_5 : Slice9R s77 77 77 21 45 77 := certify9R (by decide +kernel)
private theorem u77_21_6 : Slice9R s77 77 77 21 77 109 := certify9R (by decide +kernel)
private theorem u77_21_7 : Slice9R s77 77 77 21 109 146 := certify9R (by decide +kernel)
private theorem u77_21_8 : Slice9R s77 77 77 21 146 253 := certify9R (by decide +kernel)
private theorem u77_21_9 : Slice9R s77 77 77 21 253 1296 := certify9R (by decide +kernel)
private theorem run77_21 : Slice9R s77 77 77 21 0 1296 := (link9R (link9R (link9R u77_21_0 u77_21_1) (link9R u77_21_2 (link9R u77_21_3 u77_21_4))) (link9R (link9R u77_21_5 u77_21_6) (link9R u77_21_7 (link9R u77_21_8 u77_21_9))))
private theorem u77_22_0 : Slice9R s77 77 77 22 0 7 := certify9R (by decide +kernel)
private theorem u77_22_1 : Slice9R s77 77 77 22 7 9 := certify9R (by decide +kernel)
private theorem u77_22_2 : Slice9R s77 77 77 22 9 41 := certify9R (by decide +kernel)
private theorem u77_22_3 : Slice9R s77 77 77 22 41 44 := certify9R (by decide +kernel)
private theorem u77_22_4 : Slice9R s77 77 77 22 44 77 := certify9R (by decide +kernel)
private theorem u77_22_5 : Slice9R s77 77 77 22 77 112 := certify9R (by decide +kernel)
private theorem u77_22_6 : Slice9R s77 77 77 22 112 218 := certify9R (by decide +kernel)
private theorem u77_22_7 : Slice9R s77 77 77 22 218 1296 := certify9R (by decide +kernel)
private theorem run77_22 : Slice9R s77 77 77 22 0 1296 := (link9R (link9R (link9R u77_22_0 u77_22_1) (link9R u77_22_2 u77_22_3)) (link9R (link9R u77_22_4 u77_22_5) (link9R u77_22_6 u77_22_7)))
private theorem u77_23_0 : Slice9R s77 77 77 23 0 6 := certify9R (by decide +kernel)
private theorem u77_23_1 : Slice9R s77 77 77 23 6 8 := certify9R (by decide +kernel)
private theorem u77_23_2 : Slice9R s77 77 77 23 8 37 := certify9R (by decide +kernel)
private theorem u77_23_3 : Slice9R s77 77 77 23 37 42 := certify9R (by decide +kernel)
private theorem u77_23_4 : Slice9R s77 77 77 23 42 75 := certify9R (by decide +kernel)
private theorem u77_23_5 : Slice9R s77 77 77 23 75 111 := certify9R (by decide +kernel)
private theorem u77_23_6 : Slice9R s77 77 77 23 111 1296 := certify9R (by decide +kernel)
private theorem run77_23 : Slice9R s77 77 77 23 0 1296 := (link9R (link9R u77_23_0 (link9R u77_23_1 u77_23_2)) (link9R (link9R u77_23_3 u77_23_4) (link9R u77_23_5 u77_23_6)))
private theorem u77_24_0 : Slice9R s77 77 77 24 0 6 := certify9R (by decide +kernel)
private theorem u77_24_1 : Slice9R s77 77 77 24 6 8 := certify9R (by decide +kernel)
private theorem u77_24_2 : Slice9R s77 77 77 24 8 41 := certify9R (by decide +kernel)
private theorem u77_24_3 : Slice9R s77 77 77 24 41 76 := certify9R (by decide +kernel)
private theorem u77_24_4 : Slice9R s77 77 77 24 76 288 := certify9R (by decide +kernel)
private theorem u77_24_5 : Slice9R s77 77 77 24 288 1296 := certify9R (by decide +kernel)
private theorem run77_24 : Slice9R s77 77 77 24 0 1296 := (link9R (link9R u77_24_0 (link9R u77_24_1 u77_24_2)) (link9R u77_24_3 (link9R u77_24_4 u77_24_5)))
private theorem u77_25_0 : Slice9R s77 77 77 25 0 6 := certify9R (by decide +kernel)
private theorem u77_25_1 : Slice9R s77 77 77 25 6 39 := certify9R (by decide +kernel)
private theorem u77_25_2 : Slice9R s77 77 77 25 39 75 := certify9R (by decide +kernel)
private theorem u77_25_3 : Slice9R s77 77 77 25 75 1296 := certify9R (by decide +kernel)
private theorem run77_25 : Slice9R s77 77 77 25 0 1296 := (link9R (link9R u77_25_0 u77_25_1) (link9R u77_25_2 u77_25_3))
private theorem u77_26_0 : Slice9R s77 77 77 26 0 6 := certify9R (by decide +kernel)
private theorem u77_26_1 : Slice9R s77 77 77 26 6 73 := certify9R (by decide +kernel)
private theorem u77_26_2 : Slice9R s77 77 77 26 73 1296 := certify9R (by decide +kernel)
private theorem run77_26 : Slice9R s77 77 77 26 0 1296 := (link9R u77_26_0 (link9R u77_26_1 u77_26_2))
private theorem u77_27_0 : Slice9R s77 77 77 27 0 38 := certify9R (by decide +kernel)
private theorem u77_27_1 : Slice9R s77 77 77 27 38 1296 := certify9R (by decide +kernel)
private theorem run77_27 : Slice9R s77 77 77 27 0 1296 := (link9R u77_27_0 u77_27_1)
private theorem u77_28_0 : Slice9R s77 77 77 28 0 1296 := certify9R (by decide +kernel)
private theorem run77_28 : Slice9R s77 77 77 28 0 1296 := u77_28_0
private theorem u77_29_0 : Slice9R s77 77 77 29 0 1296 := certify9R (by decide +kernel)
private theorem run77_29 : Slice9R s77 77 77 29 0 1296 := u77_29_0
private theorem u77_30_0 : Slice9R s77 77 77 30 0 1296 := certify9R (by decide +kernel)
private theorem run77_30 : Slice9R s77 77 77 30 0 1296 := u77_30_0
private theorem u77_31_0 : Slice9R s77 77 77 31 0 1296 := certify9R (by decide +kernel)
private theorem run77_31 : Slice9R s77 77 77 31 0 1296 := u77_31_0
private theorem u77_32_0 : Slice9R s77 77 77 32 0 1296 := certify9R (by decide +kernel)
private theorem run77_32 : Slice9R s77 77 77 32 0 1296 := u77_32_0
theorem full77 : Full9R s77 77 77 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run77_7
  by_cases e8 : q = 8
  · subst q; exact run77_8
  by_cases e9 : q = 9
  · subst q; exact run77_9
  by_cases e10 : q = 10
  · subst q; exact run77_10
  by_cases e11 : q = 11
  · subst q; exact run77_11
  by_cases e12 : q = 12
  · subst q; exact run77_12
  by_cases e13 : q = 13
  · subst q; exact run77_13
  by_cases e14 : q = 14
  · subst q; exact run77_14
  by_cases e15 : q = 15
  · subst q; exact run77_15
  by_cases e16 : q = 16
  · subst q; exact run77_16
  by_cases e17 : q = 17
  · subst q; exact run77_17
  by_cases e18 : q = 18
  · subst q; exact run77_18
  by_cases e19 : q = 19
  · subst q; exact run77_19
  by_cases e20 : q = 20
  · subst q; exact run77_20
  by_cases e21 : q = 21
  · subst q; exact run77_21
  by_cases e22 : q = 22
  · subst q; exact run77_22
  by_cases e23 : q = 23
  · subst q; exact run77_23
  by_cases e24 : q = 24
  · subst q; exact run77_24
  by_cases e25 : q = 25
  · subst q; exact run77_25
  by_cases e26 : q = 26
  · subst q; exact run77_26
  by_cases e27 : q = 27
  · subst q; exact run77_27
  by_cases e28 : q = 28
  · subst q; exact run77_28
  by_cases e29 : q = 29
  · subst q; exact run77_29
  by_cases e30 : q = 30
  · subst q; exact run77_30
  by_cases e31 : q = 31
  · subst q; exact run77_31
  by_cases e32 : q = 32
  · subst q; exact run77_32
  omega
end E612.Odd.Keel.Low
