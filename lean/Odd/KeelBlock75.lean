import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s75 : Stream := keelInput% 75 75 ".lake/keel/75-75.bin"
theorem grid75 : grid 75 = true := by decide +kernel
theorem page75 : pages s75 75 75 = true := by decide +kernel
theorem cap75 : SharpR s75 75 75 := by unfold SharpR; decide +kernel
private theorem u75_7_0 : Slice9R s75 75 75 7 0 1296 := certify9R (by decide +kernel)
private theorem run75_7 : Slice9R s75 75 75 7 0 1296 := u75_7_0
private theorem u75_8_0 : Slice9R s75 75 75 8 0 1296 := certify9R (by decide +kernel)
private theorem run75_8 : Slice9R s75 75 75 8 0 1296 := u75_8_0
private theorem u75_9_0 : Slice9R s75 75 75 9 0 31 := certify9R (by decide +kernel)
private theorem u75_9_1 : Slice9R s75 75 75 9 31 95 := certify9R (by decide +kernel)
private theorem u75_9_2 : Slice9R s75 75 75 9 95 1080 := certify9R (by decide +kernel)
private theorem u75_9_3 : Slice9R s75 75 75 9 1080 1296 := certify9R (by decide +kernel)
private theorem run75_9 : Slice9R s75 75 75 9 0 1296 := (link9R (link9R u75_9_0 u75_9_1) (link9R u75_9_2 u75_9_3))
private theorem u75_10_0 : Slice9R s75 75 75 10 0 23 := certify9R (by decide +kernel)
private theorem u75_10_1 : Slice9R s75 75 75 10 23 27 := certify9R (by decide +kernel)
private theorem u75_10_2 : Slice9R s75 75 75 10 27 55 := certify9R (by decide +kernel)
private theorem u75_10_3 : Slice9R s75 75 75 10 55 59 := certify9R (by decide +kernel)
private theorem u75_10_4 : Slice9R s75 75 75 10 59 89 := certify9R (by decide +kernel)
private theorem u75_10_5 : Slice9R s75 75 75 10 89 93 := certify9R (by decide +kernel)
private theorem u75_10_6 : Slice9R s75 75 75 10 93 125 := certify9R (by decide +kernel)
private theorem u75_10_7 : Slice9R s75 75 75 10 125 160 := certify9R (by decide +kernel)
private theorem u75_10_8 : Slice9R s75 75 75 10 160 687 := certify9R (by decide +kernel)
private theorem u75_10_9 : Slice9R s75 75 75 10 687 937 := certify9R (by decide +kernel)
private theorem u75_10_10 : Slice9R s75 75 75 10 937 1296 := certify9R (by decide +kernel)
private theorem run75_10 : Slice9R s75 75 75 10 0 1296 := (link9R (link9R (link9R u75_10_0 u75_10_1) (link9R u75_10_2 (link9R u75_10_3 u75_10_4))) (link9R (link9R u75_10_5 (link9R u75_10_6 u75_10_7)) (link9R u75_10_8 (link9R u75_10_9 u75_10_10))))
private theorem u75_11_0 : Slice9R s75 75 75 11 0 19 := certify9R (by decide +kernel)
private theorem u75_11_1 : Slice9R s75 75 75 11 19 22 := certify9R (by decide +kernel)
private theorem u75_11_2 : Slice9R s75 75 75 11 22 25 := certify9R (by decide +kernel)
private theorem u75_11_3 : Slice9R s75 75 75 11 25 52 := certify9R (by decide +kernel)
private theorem u75_11_4 : Slice9R s75 75 75 11 52 55 := certify9R (by decide +kernel)
private theorem u75_11_5 : Slice9R s75 75 75 11 55 58 := certify9R (by decide +kernel)
private theorem u75_11_6 : Slice9R s75 75 75 11 58 86 := certify9R (by decide +kernel)
private theorem u75_11_7 : Slice9R s75 75 75 11 86 89 := certify9R (by decide +kernel)
private theorem u75_11_8 : Slice9R s75 75 75 11 89 92 := certify9R (by decide +kernel)
private theorem u75_11_9 : Slice9R s75 75 75 11 92 122 := certify9R (by decide +kernel)
private theorem u75_11_10 : Slice9R s75 75 75 11 122 125 := certify9R (by decide +kernel)
private theorem u75_11_11 : Slice9R s75 75 75 11 125 157 := certify9R (by decide +kernel)
private theorem u75_11_12 : Slice9R s75 75 75 11 157 192 := certify9R (by decide +kernel)
private theorem u75_11_13 : Slice9R s75 75 75 11 192 612 := certify9R (by decide +kernel)
private theorem u75_11_14 : Slice9R s75 75 75 11 612 758 := certify9R (by decide +kernel)
private theorem u75_11_15 : Slice9R s75 75 75 11 758 1296 := certify9R (by decide +kernel)
private theorem run75_11 : Slice9R s75 75 75 11 0 1296 := (link9R (link9R (link9R (link9R u75_11_0 u75_11_1) (link9R u75_11_2 u75_11_3)) (link9R (link9R u75_11_4 u75_11_5) (link9R u75_11_6 u75_11_7))) (link9R (link9R (link9R u75_11_8 u75_11_9) (link9R u75_11_10 u75_11_11)) (link9R (link9R u75_11_12 u75_11_13) (link9R u75_11_14 u75_11_15))))
private theorem u75_12_0 : Slice9R s75 75 75 12 0 16 := certify9R (by decide +kernel)
private theorem u75_12_1 : Slice9R s75 75 75 12 16 18 := certify9R (by decide +kernel)
private theorem u75_12_2 : Slice9R s75 75 75 12 18 20 := certify9R (by decide +kernel)
private theorem u75_12_3 : Slice9R s75 75 75 12 20 22 := certify9R (by decide +kernel)
private theorem u75_12_4 : Slice9R s75 75 75 12 22 24 := certify9R (by decide +kernel)
private theorem u75_12_5 : Slice9R s75 75 75 12 24 50 := certify9R (by decide +kernel)
private theorem u75_12_6 : Slice9R s75 75 75 12 50 52 := certify9R (by decide +kernel)
private theorem u75_12_7 : Slice9R s75 75 75 12 52 54 := certify9R (by decide +kernel)
private theorem u75_12_8 : Slice9R s75 75 75 12 54 56 := certify9R (by decide +kernel)
private theorem u75_12_9 : Slice9R s75 75 75 12 56 84 := certify9R (by decide +kernel)
private theorem u75_12_10 : Slice9R s75 75 75 12 84 87 := certify9R (by decide +kernel)
private theorem u75_12_11 : Slice9R s75 75 75 12 87 89 := certify9R (by decide +kernel)
private theorem u75_12_12 : Slice9R s75 75 75 12 89 119 := certify9R (by decide +kernel)
private theorem u75_12_13 : Slice9R s75 75 75 12 119 122 := certify9R (by decide +kernel)
private theorem u75_12_14 : Slice9R s75 75 75 12 122 124 := certify9R (by decide +kernel)
private theorem u75_12_15 : Slice9R s75 75 75 12 124 156 := certify9R (by decide +kernel)
private theorem u75_12_16 : Slice9R s75 75 75 12 156 190 := certify9R (by decide +kernel)
private theorem u75_12_17 : Slice9R s75 75 75 12 190 470 := certify9R (by decide +kernel)
private theorem u75_12_18 : Slice9R s75 75 75 12 470 578 := certify9R (by decide +kernel)
private theorem u75_12_19 : Slice9R s75 75 75 12 578 828 := certify9R (by decide +kernel)
private theorem u75_12_20 : Slice9R s75 75 75 12 828 1296 := certify9R (by decide +kernel)
private theorem run75_12 : Slice9R s75 75 75 12 0 1296 := (link9R (link9R (link9R (link9R u75_12_0 u75_12_1) (link9R u75_12_2 (link9R u75_12_3 u75_12_4))) (link9R (link9R u75_12_5 u75_12_6) (link9R u75_12_7 (link9R u75_12_8 u75_12_9)))) (link9R (link9R (link9R u75_12_10 u75_12_11) (link9R u75_12_12 (link9R u75_12_13 u75_12_14))) (link9R (link9R u75_12_15 (link9R u75_12_16 u75_12_17)) (link9R u75_12_18 (link9R u75_12_19 u75_12_20)))))
private theorem u75_13_0 : Slice9R s75 75 75 13 0 15 := certify9R (by decide +kernel)
private theorem u75_13_1 : Slice9R s75 75 75 13 15 17 := certify9R (by decide +kernel)
private theorem u75_13_2 : Slice9R s75 75 75 13 17 19 := certify9R (by decide +kernel)
private theorem u75_13_3 : Slice9R s75 75 75 13 19 21 := certify9R (by decide +kernel)
private theorem u75_13_4 : Slice9R s75 75 75 13 21 48 := certify9R (by decide +kernel)
private theorem u75_13_5 : Slice9R s75 75 75 13 48 50 := certify9R (by decide +kernel)
private theorem u75_13_6 : Slice9R s75 75 75 13 50 52 := certify9R (by decide +kernel)
private theorem u75_13_7 : Slice9R s75 75 75 13 52 54 := certify9R (by decide +kernel)
private theorem u75_13_8 : Slice9R s75 75 75 13 54 83 := certify9R (by decide +kernel)
private theorem u75_13_9 : Slice9R s75 75 75 13 83 85 := certify9R (by decide +kernel)
private theorem u75_13_10 : Slice9R s75 75 75 13 85 87 := certify9R (by decide +kernel)
private theorem u75_13_11 : Slice9R s75 75 75 13 87 118 := certify9R (by decide +kernel)
private theorem u75_13_12 : Slice9R s75 75 75 13 118 120 := certify9R (by decide +kernel)
private theorem u75_13_13 : Slice9R s75 75 75 13 120 153 := certify9R (by decide +kernel)
private theorem u75_13_14 : Slice9R s75 75 75 13 153 155 := certify9R (by decide +kernel)
private theorem u75_13_15 : Slice9R s75 75 75 13 155 223 := certify9R (by decide +kernel)
private theorem u75_13_16 : Slice9R s75 75 75 13 223 363 := certify9R (by decide +kernel)
private theorem u75_13_17 : Slice9R s75 75 75 13 363 471 := certify9R (by decide +kernel)
private theorem u75_13_18 : Slice9R s75 75 75 13 471 685 := certify9R (by decide +kernel)
private theorem u75_13_19 : Slice9R s75 75 75 13 685 1296 := certify9R (by decide +kernel)
private theorem run75_13 : Slice9R s75 75 75 13 0 1296 := (link9R (link9R (link9R (link9R u75_13_0 u75_13_1) (link9R u75_13_2 (link9R u75_13_3 u75_13_4))) (link9R (link9R u75_13_5 u75_13_6) (link9R u75_13_7 (link9R u75_13_8 u75_13_9)))) (link9R (link9R (link9R u75_13_10 u75_13_11) (link9R u75_13_12 (link9R u75_13_13 u75_13_14))) (link9R (link9R u75_13_15 u75_13_16) (link9R u75_13_17 (link9R u75_13_18 u75_13_19)))))
private theorem u75_14_0 : Slice9R s75 75 75 14 0 12 := certify9R (by decide +kernel)
private theorem u75_14_1 : Slice9R s75 75 75 14 12 14 := certify9R (by decide +kernel)
private theorem u75_14_2 : Slice9R s75 75 75 14 14 16 := certify9R (by decide +kernel)
private theorem u75_14_3 : Slice9R s75 75 75 14 16 18 := certify9R (by decide +kernel)
private theorem u75_14_4 : Slice9R s75 75 75 14 18 20 := certify9R (by decide +kernel)
private theorem u75_14_5 : Slice9R s75 75 75 14 20 46 := certify9R (by decide +kernel)
private theorem u75_14_6 : Slice9R s75 75 75 14 46 48 := certify9R (by decide +kernel)
private theorem u75_14_7 : Slice9R s75 75 75 14 48 50 := certify9R (by decide +kernel)
private theorem u75_14_8 : Slice9R s75 75 75 14 50 52 := certify9R (by decide +kernel)
private theorem u75_14_9 : Slice9R s75 75 75 14 52 77 := certify9R (by decide +kernel)
private theorem u75_14_10 : Slice9R s75 75 75 14 77 82 := certify9R (by decide +kernel)
private theorem u75_14_11 : Slice9R s75 75 75 14 82 84 := certify9R (by decide +kernel)
private theorem u75_14_12 : Slice9R s75 75 75 14 84 86 := certify9R (by decide +kernel)
private theorem u75_14_13 : Slice9R s75 75 75 14 86 116 := certify9R (by decide +kernel)
private theorem u75_14_14 : Slice9R s75 75 75 14 116 118 := certify9R (by decide +kernel)
private theorem u75_14_15 : Slice9R s75 75 75 14 118 120 := certify9R (by decide +kernel)
private theorem u75_14_16 : Slice9R s75 75 75 14 120 152 := certify9R (by decide +kernel)
private theorem u75_14_17 : Slice9R s75 75 75 14 152 154 := certify9R (by decide +kernel)
private theorem u75_14_18 : Slice9R s75 75 75 14 154 187 := certify9R (by decide +kernel)
private theorem u75_14_19 : Slice9R s75 75 75 14 187 222 := certify9R (by decide +kernel)
private theorem u75_14_20 : Slice9R s75 75 75 14 222 292 := certify9R (by decide +kernel)
private theorem u75_14_21 : Slice9R s75 75 75 14 292 362 := certify9R (by decide +kernel)
private theorem u75_14_22 : Slice9R s75 75 75 14 362 435 := certify9R (by decide +kernel)
private theorem u75_14_23 : Slice9R s75 75 75 14 435 720 := certify9R (by decide +kernel)
private theorem u75_14_24 : Slice9R s75 75 75 14 720 1296 := certify9R (by decide +kernel)
private theorem run75_14 : Slice9R s75 75 75 14 0 1296 := (link9R (link9R (link9R (link9R u75_14_0 (link9R u75_14_1 u75_14_2)) (link9R u75_14_3 (link9R u75_14_4 u75_14_5))) (link9R (link9R u75_14_6 (link9R u75_14_7 u75_14_8)) (link9R u75_14_9 (link9R u75_14_10 u75_14_11)))) (link9R (link9R (link9R u75_14_12 (link9R u75_14_13 u75_14_14)) (link9R u75_14_15 (link9R u75_14_16 u75_14_17))) (link9R (link9R u75_14_18 (link9R u75_14_19 u75_14_20)) (link9R (link9R u75_14_21 u75_14_22) (link9R u75_14_23 u75_14_24)))))
private theorem u75_15_0 : Slice9R s75 75 75 15 0 10 := certify9R (by decide +kernel)
private theorem u75_15_1 : Slice9R s75 75 75 15 10 12 := certify9R (by decide +kernel)
private theorem u75_15_2 : Slice9R s75 75 75 15 12 14 := certify9R (by decide +kernel)
private theorem u75_15_3 : Slice9R s75 75 75 15 14 16 := certify9R (by decide +kernel)
private theorem u75_15_4 : Slice9R s75 75 75 15 16 18 := certify9R (by decide +kernel)
private theorem u75_15_5 : Slice9R s75 75 75 15 18 44 := certify9R (by decide +kernel)
private theorem u75_15_6 : Slice9R s75 75 75 15 44 47 := certify9R (by decide +kernel)
private theorem u75_15_7 : Slice9R s75 75 75 15 47 49 := certify9R (by decide +kernel)
private theorem u75_15_8 : Slice9R s75 75 75 15 49 51 := certify9R (by decide +kernel)
private theorem u75_15_9 : Slice9R s75 75 75 15 51 79 := certify9R (by decide +kernel)
private theorem u75_15_10 : Slice9R s75 75 75 15 79 82 := certify9R (by decide +kernel)
private theorem u75_15_11 : Slice9R s75 75 75 15 82 84 := certify9R (by decide +kernel)
private theorem u75_15_12 : Slice9R s75 75 75 15 84 111 := certify9R (by decide +kernel)
private theorem u75_15_13 : Slice9R s75 75 75 15 111 116 := certify9R (by decide +kernel)
private theorem u75_15_14 : Slice9R s75 75 75 15 116 118 := certify9R (by decide +kernel)
private theorem u75_15_15 : Slice9R s75 75 75 15 118 148 := certify9R (by decide +kernel)
private theorem u75_15_16 : Slice9R s75 75 75 15 148 152 := certify9R (by decide +kernel)
private theorem u75_15_17 : Slice9R s75 75 75 15 152 185 := certify9R (by decide +kernel)
private theorem u75_15_18 : Slice9R s75 75 75 15 185 220 := certify9R (by decide +kernel)
private theorem u75_15_19 : Slice9R s75 75 75 15 220 257 := certify9R (by decide +kernel)
private theorem u75_15_20 : Slice9R s75 75 75 15 257 327 := certify9R (by decide +kernel)
private theorem u75_15_21 : Slice9R s75 75 75 15 327 399 := certify9R (by decide +kernel)
private theorem u75_15_22 : Slice9R s75 75 75 15 399 1296 := certify9R (by decide +kernel)
private theorem run75_15 : Slice9R s75 75 75 15 0 1296 := (link9R (link9R (link9R (link9R u75_15_0 u75_15_1) (link9R u75_15_2 (link9R u75_15_3 u75_15_4))) (link9R (link9R u75_15_5 (link9R u75_15_6 u75_15_7)) (link9R u75_15_8 (link9R u75_15_9 u75_15_10)))) (link9R (link9R (link9R u75_15_11 (link9R u75_15_12 u75_15_13)) (link9R u75_15_14 (link9R u75_15_15 u75_15_16))) (link9R (link9R u75_15_17 (link9R u75_15_18 u75_15_19)) (link9R u75_15_20 (link9R u75_15_21 u75_15_22)))))
private theorem u75_16_0 : Slice9R s75 75 75 16 0 9 := certify9R (by decide +kernel)
private theorem u75_16_1 : Slice9R s75 75 75 16 9 11 := certify9R (by decide +kernel)
private theorem u75_16_2 : Slice9R s75 75 75 16 11 13 := certify9R (by decide +kernel)
private theorem u75_16_3 : Slice9R s75 75 75 16 13 15 := certify9R (by decide +kernel)
private theorem u75_16_4 : Slice9R s75 75 75 16 15 38 := certify9R (by decide +kernel)
private theorem u75_16_5 : Slice9R s75 75 75 16 38 45 := certify9R (by decide +kernel)
private theorem u75_16_6 : Slice9R s75 75 75 16 45 47 := certify9R (by decide +kernel)
private theorem u75_16_7 : Slice9R s75 75 75 16 47 49 := certify9R (by decide +kernel)
private theorem u75_16_8 : Slice9R s75 75 75 16 49 78 := certify9R (by decide +kernel)
private theorem u75_16_9 : Slice9R s75 75 75 16 78 81 := certify9R (by decide +kernel)
private theorem u75_16_10 : Slice9R s75 75 75 16 81 83 := certify9R (by decide +kernel)
private theorem u75_16_11 : Slice9R s75 75 75 16 83 110 := certify9R (by decide +kernel)
private theorem u75_16_12 : Slice9R s75 75 75 16 110 116 := certify9R (by decide +kernel)
private theorem u75_16_13 : Slice9R s75 75 75 16 116 118 := certify9R (by decide +kernel)
private theorem u75_16_14 : Slice9R s75 75 75 16 118 150 := certify9R (by decide +kernel)
private theorem u75_16_15 : Slice9R s75 75 75 16 150 181 := certify9R (by decide +kernel)
private theorem u75_16_16 : Slice9R s75 75 75 16 181 218 := certify9R (by decide +kernel)
private theorem u75_16_17 : Slice9R s75 75 75 16 218 256 := certify9R (by decide +kernel)
private theorem u75_16_18 : Slice9R s75 75 75 16 256 327 := certify9R (by decide +kernel)
private theorem u75_16_19 : Slice9R s75 75 75 16 327 434 := certify9R (by decide +kernel)
private theorem u75_16_20 : Slice9R s75 75 75 16 434 1296 := certify9R (by decide +kernel)
private theorem run75_16 : Slice9R s75 75 75 16 0 1296 := (link9R (link9R (link9R (link9R u75_16_0 u75_16_1) (link9R u75_16_2 (link9R u75_16_3 u75_16_4))) (link9R (link9R u75_16_5 u75_16_6) (link9R u75_16_7 (link9R u75_16_8 u75_16_9)))) (link9R (link9R (link9R u75_16_10 u75_16_11) (link9R u75_16_12 (link9R u75_16_13 u75_16_14))) (link9R (link9R u75_16_15 (link9R u75_16_16 u75_16_17)) (link9R u75_16_18 (link9R u75_16_19 u75_16_20)))))
private theorem u75_17_0 : Slice9R s75 75 75 17 0 8 := certify9R (by decide +kernel)
private theorem u75_17_1 : Slice9R s75 75 75 17 8 10 := certify9R (by decide +kernel)
private theorem u75_17_2 : Slice9R s75 75 75 17 10 12 := certify9R (by decide +kernel)
private theorem u75_17_3 : Slice9R s75 75 75 17 12 14 := certify9R (by decide +kernel)
private theorem u75_17_4 : Slice9R s75 75 75 17 14 42 := certify9R (by decide +kernel)
private theorem u75_17_5 : Slice9R s75 75 75 17 42 45 := certify9R (by decide +kernel)
private theorem u75_17_6 : Slice9R s75 75 75 17 45 47 := certify9R (by decide +kernel)
private theorem u75_17_7 : Slice9R s75 75 75 17 47 74 := certify9R (by decide +kernel)
private theorem u75_17_8 : Slice9R s75 75 75 17 74 80 := certify9R (by decide +kernel)
private theorem u75_17_9 : Slice9R s75 75 75 17 80 82 := certify9R (by decide +kernel)
private theorem u75_17_10 : Slice9R s75 75 75 17 82 110 := certify9R (by decide +kernel)
private theorem u75_17_11 : Slice9R s75 75 75 17 110 115 := certify9R (by decide +kernel)
private theorem u75_17_12 : Slice9R s75 75 75 17 115 117 := certify9R (by decide +kernel)
private theorem u75_17_13 : Slice9R s75 75 75 17 117 149 := certify9R (by decide +kernel)
private theorem u75_17_14 : Slice9R s75 75 75 17 149 183 := certify9R (by decide +kernel)
private theorem u75_17_15 : Slice9R s75 75 75 17 183 220 := certify9R (by decide +kernel)
private theorem u75_17_16 : Slice9R s75 75 75 17 220 291 := certify9R (by decide +kernel)
private theorem u75_17_17 : Slice9R s75 75 75 17 291 398 := certify9R (by decide +kernel)
private theorem u75_17_18 : Slice9R s75 75 75 17 398 1296 := certify9R (by decide +kernel)
private theorem run75_17 : Slice9R s75 75 75 17 0 1296 := (link9R (link9R (link9R (link9R u75_17_0 u75_17_1) (link9R u75_17_2 u75_17_3)) (link9R (link9R u75_17_4 u75_17_5) (link9R u75_17_6 (link9R u75_17_7 u75_17_8)))) (link9R (link9R (link9R u75_17_9 u75_17_10) (link9R u75_17_11 (link9R u75_17_12 u75_17_13))) (link9R (link9R u75_17_14 u75_17_15) (link9R u75_17_16 (link9R u75_17_17 u75_17_18)))))
private theorem u75_18_0 : Slice9R s75 75 75 18 0 8 := certify9R (by decide +kernel)
private theorem u75_18_1 : Slice9R s75 75 75 18 8 10 := certify9R (by decide +kernel)
private theorem u75_18_2 : Slice9R s75 75 75 18 10 12 := certify9R (by decide +kernel)
private theorem u75_18_3 : Slice9R s75 75 75 18 12 38 := certify9R (by decide +kernel)
private theorem u75_18_4 : Slice9R s75 75 75 18 38 44 := certify9R (by decide +kernel)
private theorem u75_18_5 : Slice9R s75 75 75 18 44 46 := certify9R (by decide +kernel)
private theorem u75_18_6 : Slice9R s75 75 75 18 46 74 := certify9R (by decide +kernel)
private theorem u75_18_7 : Slice9R s75 75 75 18 74 79 := certify9R (by decide +kernel)
private theorem u75_18_8 : Slice9R s75 75 75 18 79 81 := certify9R (by decide +kernel)
private theorem u75_18_9 : Slice9R s75 75 75 18 81 110 := certify9R (by decide +kernel)
private theorem u75_18_10 : Slice9R s75 75 75 18 110 115 := certify9R (by decide +kernel)
private theorem u75_18_11 : Slice9R s75 75 75 18 115 147 := certify9R (by decide +kernel)
private theorem u75_18_12 : Slice9R s75 75 75 18 147 182 := certify9R (by decide +kernel)
private theorem u75_18_13 : Slice9R s75 75 75 18 182 220 := certify9R (by decide +kernel)
private theorem u75_18_14 : Slice9R s75 75 75 18 220 291 := certify9R (by decide +kernel)
private theorem u75_18_15 : Slice9R s75 75 75 18 291 1296 := certify9R (by decide +kernel)
private theorem run75_18 : Slice9R s75 75 75 18 0 1296 := (link9R (link9R (link9R (link9R u75_18_0 u75_18_1) (link9R u75_18_2 u75_18_3)) (link9R (link9R u75_18_4 u75_18_5) (link9R u75_18_6 u75_18_7))) (link9R (link9R (link9R u75_18_8 u75_18_9) (link9R u75_18_10 u75_18_11)) (link9R (link9R u75_18_12 u75_18_13) (link9R u75_18_14 u75_18_15))))
private theorem u75_19_0 : Slice9R s75 75 75 19 0 7 := certify9R (by decide +kernel)
private theorem u75_19_1 : Slice9R s75 75 75 19 7 9 := certify9R (by decide +kernel)
private theorem u75_19_2 : Slice9R s75 75 75 19 9 11 := certify9R (by decide +kernel)
private theorem u75_19_3 : Slice9R s75 75 75 19 11 38 := certify9R (by decide +kernel)
private theorem u75_19_4 : Slice9R s75 75 75 19 38 43 := certify9R (by decide +kernel)
private theorem u75_19_5 : Slice9R s75 75 75 19 43 45 := certify9R (by decide +kernel)
private theorem u75_19_6 : Slice9R s75 75 75 19 45 47 := certify9R (by decide +kernel)
private theorem u75_19_7 : Slice9R s75 75 75 19 47 77 := certify9R (by decide +kernel)
private theorem u75_19_8 : Slice9R s75 75 75 19 77 80 := certify9R (by decide +kernel)
private theorem u75_19_9 : Slice9R s75 75 75 19 80 111 := certify9R (by decide +kernel)
private theorem u75_19_10 : Slice9R s75 75 75 19 111 115 := certify9R (by decide +kernel)
private theorem u75_19_11 : Slice9R s75 75 75 19 115 149 := certify9R (by decide +kernel)
private theorem u75_19_12 : Slice9R s75 75 75 19 149 218 := certify9R (by decide +kernel)
private theorem u75_19_13 : Slice9R s75 75 75 19 218 325 := certify9R (by decide +kernel)
private theorem u75_19_14 : Slice9R s75 75 75 19 325 1296 := certify9R (by decide +kernel)
private theorem run75_19 : Slice9R s75 75 75 19 0 1296 := (link9R (link9R (link9R u75_19_0 (link9R u75_19_1 u75_19_2)) (link9R (link9R u75_19_3 u75_19_4) (link9R u75_19_5 u75_19_6))) (link9R (link9R (link9R u75_19_7 u75_19_8) (link9R u75_19_9 u75_19_10)) (link9R (link9R u75_19_11 u75_19_12) (link9R u75_19_13 u75_19_14))))
private theorem u75_20_0 : Slice9R s75 75 75 20 0 7 := certify9R (by decide +kernel)
private theorem u75_20_1 : Slice9R s75 75 75 20 7 9 := certify9R (by decide +kernel)
private theorem u75_20_2 : Slice9R s75 75 75 20 9 11 := certify9R (by decide +kernel)
private theorem u75_20_3 : Slice9R s75 75 75 20 11 41 := certify9R (by decide +kernel)
private theorem u75_20_4 : Slice9R s75 75 75 20 41 44 := certify9R (by decide +kernel)
private theorem u75_20_5 : Slice9R s75 75 75 20 44 46 := certify9R (by decide +kernel)
private theorem u75_20_6 : Slice9R s75 75 75 20 46 77 := certify9R (by decide +kernel)
private theorem u75_20_7 : Slice9R s75 75 75 20 77 80 := certify9R (by decide +kernel)
private theorem u75_20_8 : Slice9R s75 75 75 20 80 113 := certify9R (by decide +kernel)
private theorem u75_20_9 : Slice9R s75 75 75 20 113 148 := certify9R (by decide +kernel)
private theorem u75_20_10 : Slice9R s75 75 75 20 148 252 := certify9R (by decide +kernel)
private theorem u75_20_11 : Slice9R s75 75 75 20 252 1296 := certify9R (by decide +kernel)
private theorem run75_20 : Slice9R s75 75 75 20 0 1296 := (link9R (link9R (link9R u75_20_0 (link9R u75_20_1 u75_20_2)) (link9R u75_20_3 (link9R u75_20_4 u75_20_5))) (link9R (link9R u75_20_6 (link9R u75_20_7 u75_20_8)) (link9R u75_20_9 (link9R u75_20_10 u75_20_11))))
private theorem u75_21_0 : Slice9R s75 75 75 21 0 7 := certify9R (by decide +kernel)
private theorem u75_21_1 : Slice9R s75 75 75 21 7 9 := certify9R (by decide +kernel)
private theorem u75_21_2 : Slice9R s75 75 75 21 9 38 := certify9R (by decide +kernel)
private theorem u75_21_3 : Slice9R s75 75 75 21 38 43 := certify9R (by decide +kernel)
private theorem u75_21_4 : Slice9R s75 75 75 21 43 45 := certify9R (by decide +kernel)
private theorem u75_21_5 : Slice9R s75 75 75 21 45 77 := certify9R (by decide +kernel)
private theorem u75_21_6 : Slice9R s75 75 75 21 77 109 := certify9R (by decide +kernel)
private theorem u75_21_7 : Slice9R s75 75 75 21 109 147 := certify9R (by decide +kernel)
private theorem u75_21_8 : Slice9R s75 75 75 21 147 254 := certify9R (by decide +kernel)
private theorem u75_21_9 : Slice9R s75 75 75 21 254 1296 := certify9R (by decide +kernel)
private theorem run75_21 : Slice9R s75 75 75 21 0 1296 := (link9R (link9R (link9R u75_21_0 u75_21_1) (link9R u75_21_2 (link9R u75_21_3 u75_21_4))) (link9R (link9R u75_21_5 u75_21_6) (link9R u75_21_7 (link9R u75_21_8 u75_21_9))))
private theorem u75_22_0 : Slice9R s75 75 75 22 0 7 := certify9R (by decide +kernel)
private theorem u75_22_1 : Slice9R s75 75 75 22 7 9 := certify9R (by decide +kernel)
private theorem u75_22_2 : Slice9R s75 75 75 22 9 37 := certify9R (by decide +kernel)
private theorem u75_22_3 : Slice9R s75 75 75 22 37 43 := certify9R (by decide +kernel)
private theorem u75_22_4 : Slice9R s75 75 75 22 43 75 := certify9R (by decide +kernel)
private theorem u75_22_5 : Slice9R s75 75 75 22 75 109 := certify9R (by decide +kernel)
private theorem u75_22_6 : Slice9R s75 75 75 22 109 181 := certify9R (by decide +kernel)
private theorem u75_22_7 : Slice9R s75 75 75 22 181 1296 := certify9R (by decide +kernel)
private theorem run75_22 : Slice9R s75 75 75 22 0 1296 := (link9R (link9R (link9R u75_22_0 u75_22_1) (link9R u75_22_2 u75_22_3)) (link9R (link9R u75_22_4 u75_22_5) (link9R u75_22_6 u75_22_7)))
private theorem u75_23_0 : Slice9R s75 75 75 23 0 7 := certify9R (by decide +kernel)
private theorem u75_23_1 : Slice9R s75 75 75 23 7 9 := certify9R (by decide +kernel)
private theorem u75_23_2 : Slice9R s75 75 75 23 9 41 := certify9R (by decide +kernel)
private theorem u75_23_3 : Slice9R s75 75 75 23 41 73 := certify9R (by decide +kernel)
private theorem u75_23_4 : Slice9R s75 75 75 23 73 111 := certify9R (by decide +kernel)
private theorem u75_23_5 : Slice9R s75 75 75 23 111 1296 := certify9R (by decide +kernel)
private theorem run75_23 : Slice9R s75 75 75 23 0 1296 := (link9R (link9R u75_23_0 (link9R u75_23_1 u75_23_2)) (link9R u75_23_3 (link9R u75_23_4 u75_23_5)))
private theorem u75_24_0 : Slice9R s75 75 75 24 0 6 := certify9R (by decide +kernel)
private theorem u75_24_1 : Slice9R s75 75 75 24 6 8 := certify9R (by decide +kernel)
private theorem u75_24_2 : Slice9R s75 75 75 24 8 41 := certify9R (by decide +kernel)
private theorem u75_24_3 : Slice9R s75 75 75 24 41 76 := certify9R (by decide +kernel)
private theorem u75_24_4 : Slice9R s75 75 75 24 76 1296 := certify9R (by decide +kernel)
private theorem run75_24 : Slice9R s75 75 75 24 0 1296 := (link9R (link9R u75_24_0 u75_24_1) (link9R u75_24_2 (link9R u75_24_3 u75_24_4)))
private theorem u75_25_0 : Slice9R s75 75 75 25 0 6 := certify9R (by decide +kernel)
private theorem u75_25_1 : Slice9R s75 75 75 25 6 39 := certify9R (by decide +kernel)
private theorem u75_25_2 : Slice9R s75 75 75 25 39 108 := certify9R (by decide +kernel)
private theorem u75_25_3 : Slice9R s75 75 75 25 108 1296 := certify9R (by decide +kernel)
private theorem run75_25 : Slice9R s75 75 75 25 0 1296 := (link9R (link9R u75_25_0 u75_25_1) (link9R u75_25_2 u75_25_3))
private theorem u75_26_0 : Slice9R s75 75 75 26 0 6 := certify9R (by decide +kernel)
private theorem u75_26_1 : Slice9R s75 75 75 26 6 74 := certify9R (by decide +kernel)
private theorem u75_26_2 : Slice9R s75 75 75 26 74 1296 := certify9R (by decide +kernel)
private theorem run75_26 : Slice9R s75 75 75 26 0 1296 := (link9R u75_26_0 (link9R u75_26_1 u75_26_2))
private theorem u75_27_0 : Slice9R s75 75 75 27 0 38 := certify9R (by decide +kernel)
private theorem u75_27_1 : Slice9R s75 75 75 27 38 1296 := certify9R (by decide +kernel)
private theorem run75_27 : Slice9R s75 75 75 27 0 1296 := (link9R u75_27_0 u75_27_1)
private theorem u75_28_0 : Slice9R s75 75 75 28 0 1296 := certify9R (by decide +kernel)
private theorem run75_28 : Slice9R s75 75 75 28 0 1296 := u75_28_0
private theorem u75_29_0 : Slice9R s75 75 75 29 0 1296 := certify9R (by decide +kernel)
private theorem run75_29 : Slice9R s75 75 75 29 0 1296 := u75_29_0
private theorem u75_30_0 : Slice9R s75 75 75 30 0 1296 := certify9R (by decide +kernel)
private theorem run75_30 : Slice9R s75 75 75 30 0 1296 := u75_30_0
private theorem u75_31_0 : Slice9R s75 75 75 31 0 1296 := certify9R (by decide +kernel)
private theorem run75_31 : Slice9R s75 75 75 31 0 1296 := u75_31_0
private theorem u75_32_0 : Slice9R s75 75 75 32 0 1296 := certify9R (by decide +kernel)
private theorem run75_32 : Slice9R s75 75 75 32 0 1296 := u75_32_0
theorem full75 : Full9R s75 75 75 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run75_7
  by_cases e8 : q = 8
  · subst q; exact run75_8
  by_cases e9 : q = 9
  · subst q; exact run75_9
  by_cases e10 : q = 10
  · subst q; exact run75_10
  by_cases e11 : q = 11
  · subst q; exact run75_11
  by_cases e12 : q = 12
  · subst q; exact run75_12
  by_cases e13 : q = 13
  · subst q; exact run75_13
  by_cases e14 : q = 14
  · subst q; exact run75_14
  by_cases e15 : q = 15
  · subst q; exact run75_15
  by_cases e16 : q = 16
  · subst q; exact run75_16
  by_cases e17 : q = 17
  · subst q; exact run75_17
  by_cases e18 : q = 18
  · subst q; exact run75_18
  by_cases e19 : q = 19
  · subst q; exact run75_19
  by_cases e20 : q = 20
  · subst q; exact run75_20
  by_cases e21 : q = 21
  · subst q; exact run75_21
  by_cases e22 : q = 22
  · subst q; exact run75_22
  by_cases e23 : q = 23
  · subst q; exact run75_23
  by_cases e24 : q = 24
  · subst q; exact run75_24
  by_cases e25 : q = 25
  · subst q; exact run75_25
  by_cases e26 : q = 26
  · subst q; exact run75_26
  by_cases e27 : q = 27
  · subst q; exact run75_27
  by_cases e28 : q = 28
  · subst q; exact run75_28
  by_cases e29 : q = 29
  · subst q; exact run75_29
  by_cases e30 : q = 30
  · subst q; exact run75_30
  by_cases e31 : q = 31
  · subst q; exact run75_31
  by_cases e32 : q = 32
  · subst q; exact run75_32
  omega
end E612.Odd.Keel.Low
