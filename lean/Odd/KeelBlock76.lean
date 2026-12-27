import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s76 : Stream := keelInput% 76 76 ".lake/keel/76-76.bin"
theorem grid76 : grid 76 = true := by decide +kernel
theorem page76 : pages s76 76 76 = true := by decide +kernel
theorem cap76 : SharpR s76 76 76 := by unfold SharpR; decide +kernel
private theorem u76_7_0 : Slice9R s76 76 76 7 0 1296 := certify9R (by decide +kernel)
private theorem run76_7 : Slice9R s76 76 76 7 0 1296 := u76_7_0
private theorem u76_8_0 : Slice9R s76 76 76 8 0 1296 := certify9R (by decide +kernel)
private theorem run76_8 : Slice9R s76 76 76 8 0 1296 := u76_8_0
private theorem u76_9_0 : Slice9R s76 76 76 9 0 30 := certify9R (by decide +kernel)
private theorem u76_9_1 : Slice9R s76 76 76 9 30 64 := certify9R (by decide +kernel)
private theorem u76_9_2 : Slice9R s76 76 76 9 64 973 := certify9R (by decide +kernel)
private theorem u76_9_3 : Slice9R s76 76 76 9 973 1296 := certify9R (by decide +kernel)
private theorem run76_9 : Slice9R s76 76 76 9 0 1296 := (link9R (link9R u76_9_0 u76_9_1) (link9R u76_9_2 u76_9_3))
private theorem u76_10_0 : Slice9R s76 76 76 10 0 23 := certify9R (by decide +kernel)
private theorem u76_10_1 : Slice9R s76 76 76 10 23 27 := certify9R (by decide +kernel)
private theorem u76_10_2 : Slice9R s76 76 76 10 27 55 := certify9R (by decide +kernel)
private theorem u76_10_3 : Slice9R s76 76 76 10 55 59 := certify9R (by decide +kernel)
private theorem u76_10_4 : Slice9R s76 76 76 10 59 89 := certify9R (by decide +kernel)
private theorem u76_10_5 : Slice9R s76 76 76 10 89 93 := certify9R (by decide +kernel)
private theorem u76_10_6 : Slice9R s76 76 76 10 93 125 := certify9R (by decide +kernel)
private theorem u76_10_7 : Slice9R s76 76 76 10 125 160 := certify9R (by decide +kernel)
private theorem u76_10_8 : Slice9R s76 76 76 10 160 686 := certify9R (by decide +kernel)
private theorem u76_10_9 : Slice9R s76 76 76 10 686 901 := certify9R (by decide +kernel)
private theorem u76_10_10 : Slice9R s76 76 76 10 901 1296 := certify9R (by decide +kernel)
private theorem run76_10 : Slice9R s76 76 76 10 0 1296 := (link9R (link9R (link9R u76_10_0 u76_10_1) (link9R u76_10_2 (link9R u76_10_3 u76_10_4))) (link9R (link9R u76_10_5 (link9R u76_10_6 u76_10_7)) (link9R u76_10_8 (link9R u76_10_9 u76_10_10))))
private theorem u76_11_0 : Slice9R s76 76 76 11 0 19 := certify9R (by decide +kernel)
private theorem u76_11_1 : Slice9R s76 76 76 11 19 22 := certify9R (by decide +kernel)
private theorem u76_11_2 : Slice9R s76 76 76 11 22 25 := certify9R (by decide +kernel)
private theorem u76_11_3 : Slice9R s76 76 76 11 25 52 := certify9R (by decide +kernel)
private theorem u76_11_4 : Slice9R s76 76 76 11 52 55 := certify9R (by decide +kernel)
private theorem u76_11_5 : Slice9R s76 76 76 11 55 58 := certify9R (by decide +kernel)
private theorem u76_11_6 : Slice9R s76 76 76 11 58 86 := certify9R (by decide +kernel)
private theorem u76_11_7 : Slice9R s76 76 76 11 86 89 := certify9R (by decide +kernel)
private theorem u76_11_8 : Slice9R s76 76 76 11 89 92 := certify9R (by decide +kernel)
private theorem u76_11_9 : Slice9R s76 76 76 11 92 122 := certify9R (by decide +kernel)
private theorem u76_11_10 : Slice9R s76 76 76 11 122 125 := certify9R (by decide +kernel)
private theorem u76_11_11 : Slice9R s76 76 76 11 125 157 := certify9R (by decide +kernel)
private theorem u76_11_12 : Slice9R s76 76 76 11 157 192 := certify9R (by decide +kernel)
private theorem u76_11_13 : Slice9R s76 76 76 11 192 612 := certify9R (by decide +kernel)
private theorem u76_11_14 : Slice9R s76 76 76 11 612 758 := certify9R (by decide +kernel)
private theorem u76_11_15 : Slice9R s76 76 76 11 758 1296 := certify9R (by decide +kernel)
private theorem run76_11 : Slice9R s76 76 76 11 0 1296 := (link9R (link9R (link9R (link9R u76_11_0 u76_11_1) (link9R u76_11_2 u76_11_3)) (link9R (link9R u76_11_4 u76_11_5) (link9R u76_11_6 u76_11_7))) (link9R (link9R (link9R u76_11_8 u76_11_9) (link9R u76_11_10 u76_11_11)) (link9R (link9R u76_11_12 u76_11_13) (link9R u76_11_14 u76_11_15))))
private theorem u76_12_0 : Slice9R s76 76 76 12 0 16 := certify9R (by decide +kernel)
private theorem u76_12_1 : Slice9R s76 76 76 12 16 18 := certify9R (by decide +kernel)
private theorem u76_12_2 : Slice9R s76 76 76 12 18 20 := certify9R (by decide +kernel)
private theorem u76_12_3 : Slice9R s76 76 76 12 20 22 := certify9R (by decide +kernel)
private theorem u76_12_4 : Slice9R s76 76 76 12 22 24 := certify9R (by decide +kernel)
private theorem u76_12_5 : Slice9R s76 76 76 12 24 50 := certify9R (by decide +kernel)
private theorem u76_12_6 : Slice9R s76 76 76 12 50 52 := certify9R (by decide +kernel)
private theorem u76_12_7 : Slice9R s76 76 76 12 52 54 := certify9R (by decide +kernel)
private theorem u76_12_8 : Slice9R s76 76 76 12 54 56 := certify9R (by decide +kernel)
private theorem u76_12_9 : Slice9R s76 76 76 12 56 84 := certify9R (by decide +kernel)
private theorem u76_12_10 : Slice9R s76 76 76 12 84 87 := certify9R (by decide +kernel)
private theorem u76_12_11 : Slice9R s76 76 76 12 87 89 := certify9R (by decide +kernel)
private theorem u76_12_12 : Slice9R s76 76 76 12 89 119 := certify9R (by decide +kernel)
private theorem u76_12_13 : Slice9R s76 76 76 12 119 122 := certify9R (by decide +kernel)
private theorem u76_12_14 : Slice9R s76 76 76 12 122 124 := certify9R (by decide +kernel)
private theorem u76_12_15 : Slice9R s76 76 76 12 124 156 := certify9R (by decide +kernel)
private theorem u76_12_16 : Slice9R s76 76 76 12 156 190 := certify9R (by decide +kernel)
private theorem u76_12_17 : Slice9R s76 76 76 12 190 470 := certify9R (by decide +kernel)
private theorem u76_12_18 : Slice9R s76 76 76 12 470 578 := certify9R (by decide +kernel)
private theorem u76_12_19 : Slice9R s76 76 76 12 578 828 := certify9R (by decide +kernel)
private theorem u76_12_20 : Slice9R s76 76 76 12 828 1296 := certify9R (by decide +kernel)
private theorem run76_12 : Slice9R s76 76 76 12 0 1296 := (link9R (link9R (link9R (link9R u76_12_0 u76_12_1) (link9R u76_12_2 (link9R u76_12_3 u76_12_4))) (link9R (link9R u76_12_5 u76_12_6) (link9R u76_12_7 (link9R u76_12_8 u76_12_9)))) (link9R (link9R (link9R u76_12_10 u76_12_11) (link9R u76_12_12 (link9R u76_12_13 u76_12_14))) (link9R (link9R u76_12_15 (link9R u76_12_16 u76_12_17)) (link9R u76_12_18 (link9R u76_12_19 u76_12_20)))))
private theorem u76_13_0 : Slice9R s76 76 76 13 0 15 := certify9R (by decide +kernel)
private theorem u76_13_1 : Slice9R s76 76 76 13 15 17 := certify9R (by decide +kernel)
private theorem u76_13_2 : Slice9R s76 76 76 13 17 19 := certify9R (by decide +kernel)
private theorem u76_13_3 : Slice9R s76 76 76 13 19 21 := certify9R (by decide +kernel)
private theorem u76_13_4 : Slice9R s76 76 76 13 21 48 := certify9R (by decide +kernel)
private theorem u76_13_5 : Slice9R s76 76 76 13 48 50 := certify9R (by decide +kernel)
private theorem u76_13_6 : Slice9R s76 76 76 13 50 52 := certify9R (by decide +kernel)
private theorem u76_13_7 : Slice9R s76 76 76 13 52 54 := certify9R (by decide +kernel)
private theorem u76_13_8 : Slice9R s76 76 76 13 54 83 := certify9R (by decide +kernel)
private theorem u76_13_9 : Slice9R s76 76 76 13 83 85 := certify9R (by decide +kernel)
private theorem u76_13_10 : Slice9R s76 76 76 13 85 87 := certify9R (by decide +kernel)
private theorem u76_13_11 : Slice9R s76 76 76 13 87 118 := certify9R (by decide +kernel)
private theorem u76_13_12 : Slice9R s76 76 76 13 118 120 := certify9R (by decide +kernel)
private theorem u76_13_13 : Slice9R s76 76 76 13 120 153 := certify9R (by decide +kernel)
private theorem u76_13_14 : Slice9R s76 76 76 13 153 155 := certify9R (by decide +kernel)
private theorem u76_13_15 : Slice9R s76 76 76 13 155 223 := certify9R (by decide +kernel)
private theorem u76_13_16 : Slice9R s76 76 76 13 223 363 := certify9R (by decide +kernel)
private theorem u76_13_17 : Slice9R s76 76 76 13 363 471 := certify9R (by decide +kernel)
private theorem u76_13_18 : Slice9R s76 76 76 13 471 685 := certify9R (by decide +kernel)
private theorem u76_13_19 : Slice9R s76 76 76 13 685 1296 := certify9R (by decide +kernel)
private theorem run76_13 : Slice9R s76 76 76 13 0 1296 := (link9R (link9R (link9R (link9R u76_13_0 u76_13_1) (link9R u76_13_2 (link9R u76_13_3 u76_13_4))) (link9R (link9R u76_13_5 u76_13_6) (link9R u76_13_7 (link9R u76_13_8 u76_13_9)))) (link9R (link9R (link9R u76_13_10 u76_13_11) (link9R u76_13_12 (link9R u76_13_13 u76_13_14))) (link9R (link9R u76_13_15 u76_13_16) (link9R u76_13_17 (link9R u76_13_18 u76_13_19)))))
private theorem u76_14_0 : Slice9R s76 76 76 14 0 12 := certify9R (by decide +kernel)
private theorem u76_14_1 : Slice9R s76 76 76 14 12 14 := certify9R (by decide +kernel)
private theorem u76_14_2 : Slice9R s76 76 76 14 14 16 := certify9R (by decide +kernel)
private theorem u76_14_3 : Slice9R s76 76 76 14 16 18 := certify9R (by decide +kernel)
private theorem u76_14_4 : Slice9R s76 76 76 14 18 20 := certify9R (by decide +kernel)
private theorem u76_14_5 : Slice9R s76 76 76 14 20 46 := certify9R (by decide +kernel)
private theorem u76_14_6 : Slice9R s76 76 76 14 46 48 := certify9R (by decide +kernel)
private theorem u76_14_7 : Slice9R s76 76 76 14 48 50 := certify9R (by decide +kernel)
private theorem u76_14_8 : Slice9R s76 76 76 14 50 52 := certify9R (by decide +kernel)
private theorem u76_14_9 : Slice9R s76 76 76 14 52 77 := certify9R (by decide +kernel)
private theorem u76_14_10 : Slice9R s76 76 76 14 77 82 := certify9R (by decide +kernel)
private theorem u76_14_11 : Slice9R s76 76 76 14 82 84 := certify9R (by decide +kernel)
private theorem u76_14_12 : Slice9R s76 76 76 14 84 86 := certify9R (by decide +kernel)
private theorem u76_14_13 : Slice9R s76 76 76 14 86 116 := certify9R (by decide +kernel)
private theorem u76_14_14 : Slice9R s76 76 76 14 116 118 := certify9R (by decide +kernel)
private theorem u76_14_15 : Slice9R s76 76 76 14 118 120 := certify9R (by decide +kernel)
private theorem u76_14_16 : Slice9R s76 76 76 14 120 152 := certify9R (by decide +kernel)
private theorem u76_14_17 : Slice9R s76 76 76 14 152 154 := certify9R (by decide +kernel)
private theorem u76_14_18 : Slice9R s76 76 76 14 154 187 := certify9R (by decide +kernel)
private theorem u76_14_19 : Slice9R s76 76 76 14 187 222 := certify9R (by decide +kernel)
private theorem u76_14_20 : Slice9R s76 76 76 14 222 292 := certify9R (by decide +kernel)
private theorem u76_14_21 : Slice9R s76 76 76 14 292 362 := certify9R (by decide +kernel)
private theorem u76_14_22 : Slice9R s76 76 76 14 362 434 := certify9R (by decide +kernel)
private theorem u76_14_23 : Slice9R s76 76 76 14 434 613 := certify9R (by decide +kernel)
private theorem u76_14_24 : Slice9R s76 76 76 14 613 1296 := certify9R (by decide +kernel)
private theorem run76_14 : Slice9R s76 76 76 14 0 1296 := (link9R (link9R (link9R (link9R u76_14_0 (link9R u76_14_1 u76_14_2)) (link9R u76_14_3 (link9R u76_14_4 u76_14_5))) (link9R (link9R u76_14_6 (link9R u76_14_7 u76_14_8)) (link9R u76_14_9 (link9R u76_14_10 u76_14_11)))) (link9R (link9R (link9R u76_14_12 (link9R u76_14_13 u76_14_14)) (link9R u76_14_15 (link9R u76_14_16 u76_14_17))) (link9R (link9R u76_14_18 (link9R u76_14_19 u76_14_20)) (link9R (link9R u76_14_21 u76_14_22) (link9R u76_14_23 u76_14_24)))))
private theorem u76_15_0 : Slice9R s76 76 76 15 0 10 := certify9R (by decide +kernel)
private theorem u76_15_1 : Slice9R s76 76 76 15 10 12 := certify9R (by decide +kernel)
private theorem u76_15_2 : Slice9R s76 76 76 15 12 14 := certify9R (by decide +kernel)
private theorem u76_15_3 : Slice9R s76 76 76 15 14 16 := certify9R (by decide +kernel)
private theorem u76_15_4 : Slice9R s76 76 76 15 16 18 := certify9R (by decide +kernel)
private theorem u76_15_5 : Slice9R s76 76 76 15 18 44 := certify9R (by decide +kernel)
private theorem u76_15_6 : Slice9R s76 76 76 15 44 47 := certify9R (by decide +kernel)
private theorem u76_15_7 : Slice9R s76 76 76 15 47 49 := certify9R (by decide +kernel)
private theorem u76_15_8 : Slice9R s76 76 76 15 49 51 := certify9R (by decide +kernel)
private theorem u76_15_9 : Slice9R s76 76 76 15 51 79 := certify9R (by decide +kernel)
private theorem u76_15_10 : Slice9R s76 76 76 15 79 82 := certify9R (by decide +kernel)
private theorem u76_15_11 : Slice9R s76 76 76 15 82 84 := certify9R (by decide +kernel)
private theorem u76_15_12 : Slice9R s76 76 76 15 84 110 := certify9R (by decide +kernel)
private theorem u76_15_13 : Slice9R s76 76 76 15 110 116 := certify9R (by decide +kernel)
private theorem u76_15_14 : Slice9R s76 76 76 15 116 118 := certify9R (by decide +kernel)
private theorem u76_15_15 : Slice9R s76 76 76 15 118 147 := certify9R (by decide +kernel)
private theorem u76_15_16 : Slice9R s76 76 76 15 147 152 := certify9R (by decide +kernel)
private theorem u76_15_17 : Slice9R s76 76 76 15 152 184 := certify9R (by decide +kernel)
private theorem u76_15_18 : Slice9R s76 76 76 15 184 219 := certify9R (by decide +kernel)
private theorem u76_15_19 : Slice9R s76 76 76 15 219 257 := certify9R (by decide +kernel)
private theorem u76_15_20 : Slice9R s76 76 76 15 257 327 := certify9R (by decide +kernel)
private theorem u76_15_21 : Slice9R s76 76 76 15 327 399 := certify9R (by decide +kernel)
private theorem u76_15_22 : Slice9R s76 76 76 15 399 1296 := certify9R (by decide +kernel)
private theorem run76_15 : Slice9R s76 76 76 15 0 1296 := (link9R (link9R (link9R (link9R u76_15_0 u76_15_1) (link9R u76_15_2 (link9R u76_15_3 u76_15_4))) (link9R (link9R u76_15_5 (link9R u76_15_6 u76_15_7)) (link9R u76_15_8 (link9R u76_15_9 u76_15_10)))) (link9R (link9R (link9R u76_15_11 (link9R u76_15_12 u76_15_13)) (link9R u76_15_14 (link9R u76_15_15 u76_15_16))) (link9R (link9R u76_15_17 (link9R u76_15_18 u76_15_19)) (link9R u76_15_20 (link9R u76_15_21 u76_15_22)))))
private theorem u76_16_0 : Slice9R s76 76 76 16 0 9 := certify9R (by decide +kernel)
private theorem u76_16_1 : Slice9R s76 76 76 16 9 11 := certify9R (by decide +kernel)
private theorem u76_16_2 : Slice9R s76 76 76 16 11 13 := certify9R (by decide +kernel)
private theorem u76_16_3 : Slice9R s76 76 76 16 13 15 := certify9R (by decide +kernel)
private theorem u76_16_4 : Slice9R s76 76 76 16 15 38 := certify9R (by decide +kernel)
private theorem u76_16_5 : Slice9R s76 76 76 16 38 45 := certify9R (by decide +kernel)
private theorem u76_16_6 : Slice9R s76 76 76 16 45 47 := certify9R (by decide +kernel)
private theorem u76_16_7 : Slice9R s76 76 76 16 47 49 := certify9R (by decide +kernel)
private theorem u76_16_8 : Slice9R s76 76 76 16 49 78 := certify9R (by decide +kernel)
private theorem u76_16_9 : Slice9R s76 76 76 16 78 81 := certify9R (by decide +kernel)
private theorem u76_16_10 : Slice9R s76 76 76 16 81 83 := certify9R (by decide +kernel)
private theorem u76_16_11 : Slice9R s76 76 76 16 83 110 := certify9R (by decide +kernel)
private theorem u76_16_12 : Slice9R s76 76 76 16 110 116 := certify9R (by decide +kernel)
private theorem u76_16_13 : Slice9R s76 76 76 16 116 118 := certify9R (by decide +kernel)
private theorem u76_16_14 : Slice9R s76 76 76 16 118 150 := certify9R (by decide +kernel)
private theorem u76_16_15 : Slice9R s76 76 76 16 150 181 := certify9R (by decide +kernel)
private theorem u76_16_16 : Slice9R s76 76 76 16 181 218 := certify9R (by decide +kernel)
private theorem u76_16_17 : Slice9R s76 76 76 16 218 256 := certify9R (by decide +kernel)
private theorem u76_16_18 : Slice9R s76 76 76 16 256 327 := certify9R (by decide +kernel)
private theorem u76_16_19 : Slice9R s76 76 76 16 327 434 := certify9R (by decide +kernel)
private theorem u76_16_20 : Slice9R s76 76 76 16 434 1296 := certify9R (by decide +kernel)
private theorem run76_16 : Slice9R s76 76 76 16 0 1296 := (link9R (link9R (link9R (link9R u76_16_0 u76_16_1) (link9R u76_16_2 (link9R u76_16_3 u76_16_4))) (link9R (link9R u76_16_5 u76_16_6) (link9R u76_16_7 (link9R u76_16_8 u76_16_9)))) (link9R (link9R (link9R u76_16_10 u76_16_11) (link9R u76_16_12 (link9R u76_16_13 u76_16_14))) (link9R (link9R u76_16_15 (link9R u76_16_16 u76_16_17)) (link9R u76_16_18 (link9R u76_16_19 u76_16_20)))))
private theorem u76_17_0 : Slice9R s76 76 76 17 0 8 := certify9R (by decide +kernel)
private theorem u76_17_1 : Slice9R s76 76 76 17 8 10 := certify9R (by decide +kernel)
private theorem u76_17_2 : Slice9R s76 76 76 17 10 12 := certify9R (by decide +kernel)
private theorem u76_17_3 : Slice9R s76 76 76 17 12 14 := certify9R (by decide +kernel)
private theorem u76_17_4 : Slice9R s76 76 76 17 14 42 := certify9R (by decide +kernel)
private theorem u76_17_5 : Slice9R s76 76 76 17 42 45 := certify9R (by decide +kernel)
private theorem u76_17_6 : Slice9R s76 76 76 17 45 47 := certify9R (by decide +kernel)
private theorem u76_17_7 : Slice9R s76 76 76 17 47 74 := certify9R (by decide +kernel)
private theorem u76_17_8 : Slice9R s76 76 76 17 74 80 := certify9R (by decide +kernel)
private theorem u76_17_9 : Slice9R s76 76 76 17 80 82 := certify9R (by decide +kernel)
private theorem u76_17_10 : Slice9R s76 76 76 17 82 110 := certify9R (by decide +kernel)
private theorem u76_17_11 : Slice9R s76 76 76 17 110 115 := certify9R (by decide +kernel)
private theorem u76_17_12 : Slice9R s76 76 76 17 115 117 := certify9R (by decide +kernel)
private theorem u76_17_13 : Slice9R s76 76 76 17 117 149 := certify9R (by decide +kernel)
private theorem u76_17_14 : Slice9R s76 76 76 17 149 182 := certify9R (by decide +kernel)
private theorem u76_17_15 : Slice9R s76 76 76 17 182 220 := certify9R (by decide +kernel)
private theorem u76_17_16 : Slice9R s76 76 76 17 220 290 := certify9R (by decide +kernel)
private theorem u76_17_17 : Slice9R s76 76 76 17 290 397 := certify9R (by decide +kernel)
private theorem u76_17_18 : Slice9R s76 76 76 17 397 1296 := certify9R (by decide +kernel)
private theorem run76_17 : Slice9R s76 76 76 17 0 1296 := (link9R (link9R (link9R (link9R u76_17_0 u76_17_1) (link9R u76_17_2 u76_17_3)) (link9R (link9R u76_17_4 u76_17_5) (link9R u76_17_6 (link9R u76_17_7 u76_17_8)))) (link9R (link9R (link9R u76_17_9 u76_17_10) (link9R u76_17_11 (link9R u76_17_12 u76_17_13))) (link9R (link9R u76_17_14 u76_17_15) (link9R u76_17_16 (link9R u76_17_17 u76_17_18)))))
private theorem u76_18_0 : Slice9R s76 76 76 18 0 8 := certify9R (by decide +kernel)
private theorem u76_18_1 : Slice9R s76 76 76 18 8 10 := certify9R (by decide +kernel)
private theorem u76_18_2 : Slice9R s76 76 76 18 10 12 := certify9R (by decide +kernel)
private theorem u76_18_3 : Slice9R s76 76 76 18 12 37 := certify9R (by decide +kernel)
private theorem u76_18_4 : Slice9R s76 76 76 18 37 43 := certify9R (by decide +kernel)
private theorem u76_18_5 : Slice9R s76 76 76 18 43 45 := certify9R (by decide +kernel)
private theorem u76_18_6 : Slice9R s76 76 76 18 45 47 := certify9R (by decide +kernel)
private theorem u76_18_7 : Slice9R s76 76 76 18 47 77 := certify9R (by decide +kernel)
private theorem u76_18_8 : Slice9R s76 76 76 18 77 80 := certify9R (by decide +kernel)
private theorem u76_18_9 : Slice9R s76 76 76 18 80 82 := certify9R (by decide +kernel)
private theorem u76_18_10 : Slice9R s76 76 76 18 82 113 := certify9R (by decide +kernel)
private theorem u76_18_11 : Slice9R s76 76 76 18 113 116 := certify9R (by decide +kernel)
private theorem u76_18_12 : Slice9R s76 76 76 18 116 149 := certify9R (by decide +kernel)
private theorem u76_18_13 : Slice9R s76 76 76 18 149 184 := certify9R (by decide +kernel)
private theorem u76_18_14 : Slice9R s76 76 76 18 184 254 := certify9R (by decide +kernel)
private theorem u76_18_15 : Slice9R s76 76 76 18 254 360 := certify9R (by decide +kernel)
private theorem u76_18_16 : Slice9R s76 76 76 18 360 1296 := certify9R (by decide +kernel)
private theorem run76_18 : Slice9R s76 76 76 18 0 1296 := (link9R (link9R (link9R (link9R u76_18_0 u76_18_1) (link9R u76_18_2 u76_18_3)) (link9R (link9R u76_18_4 u76_18_5) (link9R u76_18_6 u76_18_7))) (link9R (link9R (link9R u76_18_8 u76_18_9) (link9R u76_18_10 u76_18_11)) (link9R (link9R u76_18_12 u76_18_13) (link9R u76_18_14 (link9R u76_18_15 u76_18_16)))))
private theorem u76_19_0 : Slice9R s76 76 76 19 0 7 := certify9R (by decide +kernel)
private theorem u76_19_1 : Slice9R s76 76 76 19 7 9 := certify9R (by decide +kernel)
private theorem u76_19_2 : Slice9R s76 76 76 19 9 11 := certify9R (by decide +kernel)
private theorem u76_19_3 : Slice9R s76 76 76 19 11 37 := certify9R (by decide +kernel)
private theorem u76_19_4 : Slice9R s76 76 76 19 37 43 := certify9R (by decide +kernel)
private theorem u76_19_5 : Slice9R s76 76 76 19 43 45 := certify9R (by decide +kernel)
private theorem u76_19_6 : Slice9R s76 76 76 19 45 47 := certify9R (by decide +kernel)
private theorem u76_19_7 : Slice9R s76 76 76 19 47 77 := certify9R (by decide +kernel)
private theorem u76_19_8 : Slice9R s76 76 76 19 77 80 := certify9R (by decide +kernel)
private theorem u76_19_9 : Slice9R s76 76 76 19 80 110 := certify9R (by decide +kernel)
private theorem u76_19_10 : Slice9R s76 76 76 19 110 115 := certify9R (by decide +kernel)
private theorem u76_19_11 : Slice9R s76 76 76 19 115 149 := certify9R (by decide +kernel)
private theorem u76_19_12 : Slice9R s76 76 76 19 149 218 := certify9R (by decide +kernel)
private theorem u76_19_13 : Slice9R s76 76 76 19 218 324 := certify9R (by decide +kernel)
private theorem u76_19_14 : Slice9R s76 76 76 19 324 1296 := certify9R (by decide +kernel)
private theorem run76_19 : Slice9R s76 76 76 19 0 1296 := (link9R (link9R (link9R u76_19_0 (link9R u76_19_1 u76_19_2)) (link9R (link9R u76_19_3 u76_19_4) (link9R u76_19_5 u76_19_6))) (link9R (link9R (link9R u76_19_7 u76_19_8) (link9R u76_19_9 u76_19_10)) (link9R (link9R u76_19_11 u76_19_12) (link9R u76_19_13 u76_19_14))))
private theorem u76_20_0 : Slice9R s76 76 76 20 0 7 := certify9R (by decide +kernel)
private theorem u76_20_1 : Slice9R s76 76 76 20 7 9 := certify9R (by decide +kernel)
private theorem u76_20_2 : Slice9R s76 76 76 20 9 11 := certify9R (by decide +kernel)
private theorem u76_20_3 : Slice9R s76 76 76 20 11 41 := certify9R (by decide +kernel)
private theorem u76_20_4 : Slice9R s76 76 76 20 41 44 := certify9R (by decide +kernel)
private theorem u76_20_5 : Slice9R s76 76 76 20 44 46 := certify9R (by decide +kernel)
private theorem u76_20_6 : Slice9R s76 76 76 20 46 77 := certify9R (by decide +kernel)
private theorem u76_20_7 : Slice9R s76 76 76 20 77 80 := certify9R (by decide +kernel)
private theorem u76_20_8 : Slice9R s76 76 76 20 80 113 := certify9R (by decide +kernel)
private theorem u76_20_9 : Slice9R s76 76 76 20 113 148 := certify9R (by decide +kernel)
private theorem u76_20_10 : Slice9R s76 76 76 20 148 219 := certify9R (by decide +kernel)
private theorem u76_20_11 : Slice9R s76 76 76 20 219 1296 := certify9R (by decide +kernel)
private theorem run76_20 : Slice9R s76 76 76 20 0 1296 := (link9R (link9R (link9R u76_20_0 (link9R u76_20_1 u76_20_2)) (link9R u76_20_3 (link9R u76_20_4 u76_20_5))) (link9R (link9R u76_20_6 (link9R u76_20_7 u76_20_8)) (link9R u76_20_9 (link9R u76_20_10 u76_20_11))))
private theorem u76_21_0 : Slice9R s76 76 76 21 0 7 := certify9R (by decide +kernel)
private theorem u76_21_1 : Slice9R s76 76 76 21 7 9 := certify9R (by decide +kernel)
private theorem u76_21_2 : Slice9R s76 76 76 21 9 37 := certify9R (by decide +kernel)
private theorem u76_21_3 : Slice9R s76 76 76 21 37 43 := certify9R (by decide +kernel)
private theorem u76_21_4 : Slice9R s76 76 76 21 43 45 := certify9R (by decide +kernel)
private theorem u76_21_5 : Slice9R s76 76 76 21 45 77 := certify9R (by decide +kernel)
private theorem u76_21_6 : Slice9R s76 76 76 21 77 109 := certify9R (by decide +kernel)
private theorem u76_21_7 : Slice9R s76 76 76 21 109 147 := certify9R (by decide +kernel)
private theorem u76_21_8 : Slice9R s76 76 76 21 147 254 := certify9R (by decide +kernel)
private theorem u76_21_9 : Slice9R s76 76 76 21 254 1296 := certify9R (by decide +kernel)
private theorem run76_21 : Slice9R s76 76 76 21 0 1296 := (link9R (link9R (link9R u76_21_0 u76_21_1) (link9R u76_21_2 (link9R u76_21_3 u76_21_4))) (link9R (link9R u76_21_5 u76_21_6) (link9R u76_21_7 (link9R u76_21_8 u76_21_9))))
private theorem u76_22_0 : Slice9R s76 76 76 22 0 7 := certify9R (by decide +kernel)
private theorem u76_22_1 : Slice9R s76 76 76 22 7 9 := certify9R (by decide +kernel)
private theorem u76_22_2 : Slice9R s76 76 76 22 9 37 := certify9R (by decide +kernel)
private theorem u76_22_3 : Slice9R s76 76 76 22 37 42 := certify9R (by decide +kernel)
private theorem u76_22_4 : Slice9R s76 76 76 22 42 44 := certify9R (by decide +kernel)
private theorem u76_22_5 : Slice9R s76 76 76 22 44 77 := certify9R (by decide +kernel)
private theorem u76_22_6 : Slice9R s76 76 76 22 77 112 := certify9R (by decide +kernel)
private theorem u76_22_7 : Slice9R s76 76 76 22 112 218 := certify9R (by decide +kernel)
private theorem u76_22_8 : Slice9R s76 76 76 22 218 1296 := certify9R (by decide +kernel)
private theorem run76_22 : Slice9R s76 76 76 22 0 1296 := (link9R (link9R (link9R u76_22_0 u76_22_1) (link9R u76_22_2 u76_22_3)) (link9R (link9R u76_22_4 u76_22_5) (link9R u76_22_6 (link9R u76_22_7 u76_22_8))))
private theorem u76_23_0 : Slice9R s76 76 76 23 0 6 := certify9R (by decide +kernel)
private theorem u76_23_1 : Slice9R s76 76 76 23 6 8 := certify9R (by decide +kernel)
private theorem u76_23_2 : Slice9R s76 76 76 23 8 38 := certify9R (by decide +kernel)
private theorem u76_23_3 : Slice9R s76 76 76 23 38 43 := certify9R (by decide +kernel)
private theorem u76_23_4 : Slice9R s76 76 76 23 43 77 := certify9R (by decide +kernel)
private theorem u76_23_5 : Slice9R s76 76 76 23 77 182 := certify9R (by decide +kernel)
private theorem u76_23_6 : Slice9R s76 76 76 23 182 1296 := certify9R (by decide +kernel)
private theorem run76_23 : Slice9R s76 76 76 23 0 1296 := (link9R (link9R u76_23_0 (link9R u76_23_1 u76_23_2)) (link9R (link9R u76_23_3 u76_23_4) (link9R u76_23_5 u76_23_6)))
private theorem u76_24_0 : Slice9R s76 76 76 24 0 6 := certify9R (by decide +kernel)
private theorem u76_24_1 : Slice9R s76 76 76 24 6 8 := certify9R (by decide +kernel)
private theorem u76_24_2 : Slice9R s76 76 76 24 8 41 := certify9R (by decide +kernel)
private theorem u76_24_3 : Slice9R s76 76 76 24 41 76 := certify9R (by decide +kernel)
private theorem u76_24_4 : Slice9R s76 76 76 24 76 1296 := certify9R (by decide +kernel)
private theorem run76_24 : Slice9R s76 76 76 24 0 1296 := (link9R (link9R u76_24_0 u76_24_1) (link9R u76_24_2 (link9R u76_24_3 u76_24_4)))
private theorem u76_25_0 : Slice9R s76 76 76 25 0 6 := certify9R (by decide +kernel)
private theorem u76_25_1 : Slice9R s76 76 76 25 6 39 := certify9R (by decide +kernel)
private theorem u76_25_2 : Slice9R s76 76 76 25 39 75 := certify9R (by decide +kernel)
private theorem u76_25_3 : Slice9R s76 76 76 25 75 1296 := certify9R (by decide +kernel)
private theorem run76_25 : Slice9R s76 76 76 25 0 1296 := (link9R (link9R u76_25_0 u76_25_1) (link9R u76_25_2 u76_25_3))
private theorem u76_26_0 : Slice9R s76 76 76 26 0 6 := certify9R (by decide +kernel)
private theorem u76_26_1 : Slice9R s76 76 76 26 6 74 := certify9R (by decide +kernel)
private theorem u76_26_2 : Slice9R s76 76 76 26 74 1296 := certify9R (by decide +kernel)
private theorem run76_26 : Slice9R s76 76 76 26 0 1296 := (link9R u76_26_0 (link9R u76_26_1 u76_26_2))
private theorem u76_27_0 : Slice9R s76 76 76 27 0 38 := certify9R (by decide +kernel)
private theorem u76_27_1 : Slice9R s76 76 76 27 38 1296 := certify9R (by decide +kernel)
private theorem run76_27 : Slice9R s76 76 76 27 0 1296 := (link9R u76_27_0 u76_27_1)
private theorem u76_28_0 : Slice9R s76 76 76 28 0 1296 := certify9R (by decide +kernel)
private theorem run76_28 : Slice9R s76 76 76 28 0 1296 := u76_28_0
private theorem u76_29_0 : Slice9R s76 76 76 29 0 1296 := certify9R (by decide +kernel)
private theorem run76_29 : Slice9R s76 76 76 29 0 1296 := u76_29_0
private theorem u76_30_0 : Slice9R s76 76 76 30 0 1296 := certify9R (by decide +kernel)
private theorem run76_30 : Slice9R s76 76 76 30 0 1296 := u76_30_0
private theorem u76_31_0 : Slice9R s76 76 76 31 0 1296 := certify9R (by decide +kernel)
private theorem run76_31 : Slice9R s76 76 76 31 0 1296 := u76_31_0
private theorem u76_32_0 : Slice9R s76 76 76 32 0 1296 := certify9R (by decide +kernel)
private theorem run76_32 : Slice9R s76 76 76 32 0 1296 := u76_32_0
theorem full76 : Full9R s76 76 76 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run76_7
  by_cases e8 : q = 8
  · subst q; exact run76_8
  by_cases e9 : q = 9
  · subst q; exact run76_9
  by_cases e10 : q = 10
  · subst q; exact run76_10
  by_cases e11 : q = 11
  · subst q; exact run76_11
  by_cases e12 : q = 12
  · subst q; exact run76_12
  by_cases e13 : q = 13
  · subst q; exact run76_13
  by_cases e14 : q = 14
  · subst q; exact run76_14
  by_cases e15 : q = 15
  · subst q; exact run76_15
  by_cases e16 : q = 16
  · subst q; exact run76_16
  by_cases e17 : q = 17
  · subst q; exact run76_17
  by_cases e18 : q = 18
  · subst q; exact run76_18
  by_cases e19 : q = 19
  · subst q; exact run76_19
  by_cases e20 : q = 20
  · subst q; exact run76_20
  by_cases e21 : q = 21
  · subst q; exact run76_21
  by_cases e22 : q = 22
  · subst q; exact run76_22
  by_cases e23 : q = 23
  · subst q; exact run76_23
  by_cases e24 : q = 24
  · subst q; exact run76_24
  by_cases e25 : q = 25
  · subst q; exact run76_25
  by_cases e26 : q = 26
  · subst q; exact run76_26
  by_cases e27 : q = 27
  · subst q; exact run76_27
  by_cases e28 : q = 28
  · subst q; exact run76_28
  by_cases e29 : q = 29
  · subst q; exact run76_29
  by_cases e30 : q = 30
  · subst q; exact run76_30
  by_cases e31 : q = 31
  · subst q; exact run76_31
  by_cases e32 : q = 32
  · subst q; exact run76_32
  omega
end E612.Odd.Keel.Low
