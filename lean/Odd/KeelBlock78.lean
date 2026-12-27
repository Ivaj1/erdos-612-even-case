import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s78 : Stream := keelInput% 78 78 ".lake/keel/78-78.bin"
theorem grid78 : grid 78 = true := by decide +kernel
theorem page78 : pages s78 78 78 = true := by decide +kernel
theorem cap78 : SharpR s78 78 78 := by unfold SharpR; decide +kernel
private theorem u78_7_0 : Slice9R s78 78 78 7 0 1296 := certify9R (by decide +kernel)
private theorem run78_7 : Slice9R s78 78 78 7 0 1296 := u78_7_0
private theorem u78_8_0 : Slice9R s78 78 78 8 0 1296 := certify9R (by decide +kernel)
private theorem run78_8 : Slice9R s78 78 78 8 0 1296 := u78_8_0
private theorem u78_9_0 : Slice9R s78 78 78 9 0 30 := certify9R (by decide +kernel)
private theorem u78_9_1 : Slice9R s78 78 78 9 30 63 := certify9R (by decide +kernel)
private theorem u78_9_2 : Slice9R s78 78 78 9 63 902 := certify9R (by decide +kernel)
private theorem u78_9_3 : Slice9R s78 78 78 9 902 1296 := certify9R (by decide +kernel)
private theorem run78_9 : Slice9R s78 78 78 9 0 1296 := (link9R (link9R u78_9_0 u78_9_1) (link9R u78_9_2 u78_9_3))
private theorem u78_10_0 : Slice9R s78 78 78 10 0 23 := certify9R (by decide +kernel)
private theorem u78_10_1 : Slice9R s78 78 78 10 23 27 := certify9R (by decide +kernel)
private theorem u78_10_2 : Slice9R s78 78 78 10 27 55 := certify9R (by decide +kernel)
private theorem u78_10_3 : Slice9R s78 78 78 10 55 59 := certify9R (by decide +kernel)
private theorem u78_10_4 : Slice9R s78 78 78 10 59 89 := certify9R (by decide +kernel)
private theorem u78_10_5 : Slice9R s78 78 78 10 89 93 := certify9R (by decide +kernel)
private theorem u78_10_6 : Slice9R s78 78 78 10 93 125 := certify9R (by decide +kernel)
private theorem u78_10_7 : Slice9R s78 78 78 10 125 159 := certify9R (by decide +kernel)
private theorem u78_10_8 : Slice9R s78 78 78 10 159 684 := certify9R (by decide +kernel)
private theorem u78_10_9 : Slice9R s78 78 78 10 684 865 := certify9R (by decide +kernel)
private theorem u78_10_10 : Slice9R s78 78 78 10 865 1296 := certify9R (by decide +kernel)
private theorem run78_10 : Slice9R s78 78 78 10 0 1296 := (link9R (link9R (link9R u78_10_0 u78_10_1) (link9R u78_10_2 (link9R u78_10_3 u78_10_4))) (link9R (link9R u78_10_5 (link9R u78_10_6 u78_10_7)) (link9R u78_10_8 (link9R u78_10_9 u78_10_10))))
private theorem u78_11_0 : Slice9R s78 78 78 11 0 19 := certify9R (by decide +kernel)
private theorem u78_11_1 : Slice9R s78 78 78 11 19 22 := certify9R (by decide +kernel)
private theorem u78_11_2 : Slice9R s78 78 78 11 22 25 := certify9R (by decide +kernel)
private theorem u78_11_3 : Slice9R s78 78 78 11 25 52 := certify9R (by decide +kernel)
private theorem u78_11_4 : Slice9R s78 78 78 11 52 55 := certify9R (by decide +kernel)
private theorem u78_11_5 : Slice9R s78 78 78 11 55 58 := certify9R (by decide +kernel)
private theorem u78_11_6 : Slice9R s78 78 78 11 58 86 := certify9R (by decide +kernel)
private theorem u78_11_7 : Slice9R s78 78 78 11 86 89 := certify9R (by decide +kernel)
private theorem u78_11_8 : Slice9R s78 78 78 11 89 92 := certify9R (by decide +kernel)
private theorem u78_11_9 : Slice9R s78 78 78 11 92 122 := certify9R (by decide +kernel)
private theorem u78_11_10 : Slice9R s78 78 78 11 122 125 := certify9R (by decide +kernel)
private theorem u78_11_11 : Slice9R s78 78 78 11 125 157 := certify9R (by decide +kernel)
private theorem u78_11_12 : Slice9R s78 78 78 11 157 192 := certify9R (by decide +kernel)
private theorem u78_11_13 : Slice9R s78 78 78 11 192 612 := certify9R (by decide +kernel)
private theorem u78_11_14 : Slice9R s78 78 78 11 612 722 := certify9R (by decide +kernel)
private theorem u78_11_15 : Slice9R s78 78 78 11 722 1296 := certify9R (by decide +kernel)
private theorem run78_11 : Slice9R s78 78 78 11 0 1296 := (link9R (link9R (link9R (link9R u78_11_0 u78_11_1) (link9R u78_11_2 u78_11_3)) (link9R (link9R u78_11_4 u78_11_5) (link9R u78_11_6 u78_11_7))) (link9R (link9R (link9R u78_11_8 u78_11_9) (link9R u78_11_10 u78_11_11)) (link9R (link9R u78_11_12 u78_11_13) (link9R u78_11_14 u78_11_15))))
private theorem u78_12_0 : Slice9R s78 78 78 12 0 16 := certify9R (by decide +kernel)
private theorem u78_12_1 : Slice9R s78 78 78 12 16 18 := certify9R (by decide +kernel)
private theorem u78_12_2 : Slice9R s78 78 78 12 18 20 := certify9R (by decide +kernel)
private theorem u78_12_3 : Slice9R s78 78 78 12 20 22 := certify9R (by decide +kernel)
private theorem u78_12_4 : Slice9R s78 78 78 12 22 24 := certify9R (by decide +kernel)
private theorem u78_12_5 : Slice9R s78 78 78 12 24 50 := certify9R (by decide +kernel)
private theorem u78_12_6 : Slice9R s78 78 78 12 50 52 := certify9R (by decide +kernel)
private theorem u78_12_7 : Slice9R s78 78 78 12 52 54 := certify9R (by decide +kernel)
private theorem u78_12_8 : Slice9R s78 78 78 12 54 56 := certify9R (by decide +kernel)
private theorem u78_12_9 : Slice9R s78 78 78 12 56 84 := certify9R (by decide +kernel)
private theorem u78_12_10 : Slice9R s78 78 78 12 84 86 := certify9R (by decide +kernel)
private theorem u78_12_11 : Slice9R s78 78 78 12 86 88 := certify9R (by decide +kernel)
private theorem u78_12_12 : Slice9R s78 78 78 12 88 90 := certify9R (by decide +kernel)
private theorem u78_12_13 : Slice9R s78 78 78 12 90 121 := certify9R (by decide +kernel)
private theorem u78_12_14 : Slice9R s78 78 78 12 121 123 := certify9R (by decide +kernel)
private theorem u78_12_15 : Slice9R s78 78 78 12 123 154 := certify9R (by decide +kernel)
private theorem u78_12_16 : Slice9R s78 78 78 12 154 157 := certify9R (by decide +kernel)
private theorem u78_12_17 : Slice9R s78 78 78 12 157 294 := certify9R (by decide +kernel)
private theorem u78_12_18 : Slice9R s78 78 78 12 294 507 := certify9R (by decide +kernel)
private theorem u78_12_19 : Slice9R s78 78 78 12 507 649 := certify9R (by decide +kernel)
private theorem u78_12_20 : Slice9R s78 78 78 12 649 1296 := certify9R (by decide +kernel)
private theorem run78_12 : Slice9R s78 78 78 12 0 1296 := (link9R (link9R (link9R (link9R u78_12_0 u78_12_1) (link9R u78_12_2 (link9R u78_12_3 u78_12_4))) (link9R (link9R u78_12_5 u78_12_6) (link9R u78_12_7 (link9R u78_12_8 u78_12_9)))) (link9R (link9R (link9R u78_12_10 u78_12_11) (link9R u78_12_12 (link9R u78_12_13 u78_12_14))) (link9R (link9R u78_12_15 (link9R u78_12_16 u78_12_17)) (link9R u78_12_18 (link9R u78_12_19 u78_12_20)))))
private theorem u78_13_0 : Slice9R s78 78 78 13 0 15 := certify9R (by decide +kernel)
private theorem u78_13_1 : Slice9R s78 78 78 13 15 17 := certify9R (by decide +kernel)
private theorem u78_13_2 : Slice9R s78 78 78 13 17 19 := certify9R (by decide +kernel)
private theorem u78_13_3 : Slice9R s78 78 78 13 19 21 := certify9R (by decide +kernel)
private theorem u78_13_4 : Slice9R s78 78 78 13 21 48 := certify9R (by decide +kernel)
private theorem u78_13_5 : Slice9R s78 78 78 13 48 50 := certify9R (by decide +kernel)
private theorem u78_13_6 : Slice9R s78 78 78 13 50 52 := certify9R (by decide +kernel)
private theorem u78_13_7 : Slice9R s78 78 78 13 52 54 := certify9R (by decide +kernel)
private theorem u78_13_8 : Slice9R s78 78 78 13 54 83 := certify9R (by decide +kernel)
private theorem u78_13_9 : Slice9R s78 78 78 13 83 85 := certify9R (by decide +kernel)
private theorem u78_13_10 : Slice9R s78 78 78 13 85 87 := certify9R (by decide +kernel)
private theorem u78_13_11 : Slice9R s78 78 78 13 87 118 := certify9R (by decide +kernel)
private theorem u78_13_12 : Slice9R s78 78 78 13 118 120 := certify9R (by decide +kernel)
private theorem u78_13_13 : Slice9R s78 78 78 13 120 153 := certify9R (by decide +kernel)
private theorem u78_13_14 : Slice9R s78 78 78 13 153 155 := certify9R (by decide +kernel)
private theorem u78_13_15 : Slice9R s78 78 78 13 155 223 := certify9R (by decide +kernel)
private theorem u78_13_16 : Slice9R s78 78 78 13 223 363 := certify9R (by decide +kernel)
private theorem u78_13_17 : Slice9R s78 78 78 13 363 471 := certify9R (by decide +kernel)
private theorem u78_13_18 : Slice9R s78 78 78 13 471 684 := certify9R (by decide +kernel)
private theorem u78_13_19 : Slice9R s78 78 78 13 684 1296 := certify9R (by decide +kernel)
private theorem run78_13 : Slice9R s78 78 78 13 0 1296 := (link9R (link9R (link9R (link9R u78_13_0 u78_13_1) (link9R u78_13_2 (link9R u78_13_3 u78_13_4))) (link9R (link9R u78_13_5 u78_13_6) (link9R u78_13_7 (link9R u78_13_8 u78_13_9)))) (link9R (link9R (link9R u78_13_10 u78_13_11) (link9R u78_13_12 (link9R u78_13_13 u78_13_14))) (link9R (link9R u78_13_15 u78_13_16) (link9R u78_13_17 (link9R u78_13_18 u78_13_19)))))
private theorem u78_14_0 : Slice9R s78 78 78 14 0 12 := certify9R (by decide +kernel)
private theorem u78_14_1 : Slice9R s78 78 78 14 12 14 := certify9R (by decide +kernel)
private theorem u78_14_2 : Slice9R s78 78 78 14 14 16 := certify9R (by decide +kernel)
private theorem u78_14_3 : Slice9R s78 78 78 14 16 18 := certify9R (by decide +kernel)
private theorem u78_14_4 : Slice9R s78 78 78 14 18 20 := certify9R (by decide +kernel)
private theorem u78_14_5 : Slice9R s78 78 78 14 20 46 := certify9R (by decide +kernel)
private theorem u78_14_6 : Slice9R s78 78 78 14 46 48 := certify9R (by decide +kernel)
private theorem u78_14_7 : Slice9R s78 78 78 14 48 50 := certify9R (by decide +kernel)
private theorem u78_14_8 : Slice9R s78 78 78 14 50 52 := certify9R (by decide +kernel)
private theorem u78_14_9 : Slice9R s78 78 78 14 52 75 := certify9R (by decide +kernel)
private theorem u78_14_10 : Slice9R s78 78 78 14 75 82 := certify9R (by decide +kernel)
private theorem u78_14_11 : Slice9R s78 78 78 14 82 84 := certify9R (by decide +kernel)
private theorem u78_14_12 : Slice9R s78 78 78 14 84 86 := certify9R (by decide +kernel)
private theorem u78_14_13 : Slice9R s78 78 78 14 86 116 := certify9R (by decide +kernel)
private theorem u78_14_14 : Slice9R s78 78 78 14 116 118 := certify9R (by decide +kernel)
private theorem u78_14_15 : Slice9R s78 78 78 14 118 120 := certify9R (by decide +kernel)
private theorem u78_14_16 : Slice9R s78 78 78 14 120 152 := certify9R (by decide +kernel)
private theorem u78_14_17 : Slice9R s78 78 78 14 152 154 := certify9R (by decide +kernel)
private theorem u78_14_18 : Slice9R s78 78 78 14 154 187 := certify9R (by decide +kernel)
private theorem u78_14_19 : Slice9R s78 78 78 14 187 222 := certify9R (by decide +kernel)
private theorem u78_14_20 : Slice9R s78 78 78 14 222 292 := certify9R (by decide +kernel)
private theorem u78_14_21 : Slice9R s78 78 78 14 292 362 := certify9R (by decide +kernel)
private theorem u78_14_22 : Slice9R s78 78 78 14 362 434 := certify9R (by decide +kernel)
private theorem u78_14_23 : Slice9R s78 78 78 14 434 613 := certify9R (by decide +kernel)
private theorem u78_14_24 : Slice9R s78 78 78 14 613 1296 := certify9R (by decide +kernel)
private theorem run78_14 : Slice9R s78 78 78 14 0 1296 := (link9R (link9R (link9R (link9R u78_14_0 (link9R u78_14_1 u78_14_2)) (link9R u78_14_3 (link9R u78_14_4 u78_14_5))) (link9R (link9R u78_14_6 (link9R u78_14_7 u78_14_8)) (link9R u78_14_9 (link9R u78_14_10 u78_14_11)))) (link9R (link9R (link9R u78_14_12 (link9R u78_14_13 u78_14_14)) (link9R u78_14_15 (link9R u78_14_16 u78_14_17))) (link9R (link9R u78_14_18 (link9R u78_14_19 u78_14_20)) (link9R (link9R u78_14_21 u78_14_22) (link9R u78_14_23 u78_14_24)))))
private theorem u78_15_0 : Slice9R s78 78 78 15 0 10 := certify9R (by decide +kernel)
private theorem u78_15_1 : Slice9R s78 78 78 15 10 12 := certify9R (by decide +kernel)
private theorem u78_15_2 : Slice9R s78 78 78 15 12 14 := certify9R (by decide +kernel)
private theorem u78_15_3 : Slice9R s78 78 78 15 14 16 := certify9R (by decide +kernel)
private theorem u78_15_4 : Slice9R s78 78 78 15 16 18 := certify9R (by decide +kernel)
private theorem u78_15_5 : Slice9R s78 78 78 15 18 44 := certify9R (by decide +kernel)
private theorem u78_15_6 : Slice9R s78 78 78 15 44 47 := certify9R (by decide +kernel)
private theorem u78_15_7 : Slice9R s78 78 78 15 47 49 := certify9R (by decide +kernel)
private theorem u78_15_8 : Slice9R s78 78 78 15 49 51 := certify9R (by decide +kernel)
private theorem u78_15_9 : Slice9R s78 78 78 15 51 79 := certify9R (by decide +kernel)
private theorem u78_15_10 : Slice9R s78 78 78 15 79 82 := certify9R (by decide +kernel)
private theorem u78_15_11 : Slice9R s78 78 78 15 82 84 := certify9R (by decide +kernel)
private theorem u78_15_12 : Slice9R s78 78 78 15 84 109 := certify9R (by decide +kernel)
private theorem u78_15_13 : Slice9R s78 78 78 15 109 116 := certify9R (by decide +kernel)
private theorem u78_15_14 : Slice9R s78 78 78 15 116 118 := certify9R (by decide +kernel)
private theorem u78_15_15 : Slice9R s78 78 78 15 118 147 := certify9R (by decide +kernel)
private theorem u78_15_16 : Slice9R s78 78 78 15 147 152 := certify9R (by decide +kernel)
private theorem u78_15_17 : Slice9R s78 78 78 15 152 184 := certify9R (by decide +kernel)
private theorem u78_15_18 : Slice9R s78 78 78 15 184 218 := certify9R (by decide +kernel)
private theorem u78_15_19 : Slice9R s78 78 78 15 218 256 := certify9R (by decide +kernel)
private theorem u78_15_20 : Slice9R s78 78 78 15 256 325 := certify9R (by decide +kernel)
private theorem u78_15_21 : Slice9R s78 78 78 15 325 397 := certify9R (by decide +kernel)
private theorem u78_15_22 : Slice9R s78 78 78 15 397 541 := certify9R (by decide +kernel)
private theorem u78_15_23 : Slice9R s78 78 78 15 541 1296 := certify9R (by decide +kernel)
private theorem run78_15 : Slice9R s78 78 78 15 0 1296 := (link9R (link9R (link9R (link9R u78_15_0 (link9R u78_15_1 u78_15_2)) (link9R u78_15_3 (link9R u78_15_4 u78_15_5))) (link9R (link9R u78_15_6 (link9R u78_15_7 u78_15_8)) (link9R u78_15_9 (link9R u78_15_10 u78_15_11)))) (link9R (link9R (link9R u78_15_12 (link9R u78_15_13 u78_15_14)) (link9R u78_15_15 (link9R u78_15_16 u78_15_17))) (link9R (link9R u78_15_18 (link9R u78_15_19 u78_15_20)) (link9R u78_15_21 (link9R u78_15_22 u78_15_23)))))
private theorem u78_16_0 : Slice9R s78 78 78 16 0 9 := certify9R (by decide +kernel)
private theorem u78_16_1 : Slice9R s78 78 78 16 9 11 := certify9R (by decide +kernel)
private theorem u78_16_2 : Slice9R s78 78 78 16 11 13 := certify9R (by decide +kernel)
private theorem u78_16_3 : Slice9R s78 78 78 16 13 15 := certify9R (by decide +kernel)
private theorem u78_16_4 : Slice9R s78 78 78 16 15 37 := certify9R (by decide +kernel)
private theorem u78_16_5 : Slice9R s78 78 78 16 37 44 := certify9R (by decide +kernel)
private theorem u78_16_6 : Slice9R s78 78 78 16 44 46 := certify9R (by decide +kernel)
private theorem u78_16_7 : Slice9R s78 78 78 16 46 48 := certify9R (by decide +kernel)
private theorem u78_16_8 : Slice9R s78 78 78 16 48 73 := certify9R (by decide +kernel)
private theorem u78_16_9 : Slice9R s78 78 78 16 73 80 := certify9R (by decide +kernel)
private theorem u78_16_10 : Slice9R s78 78 78 16 80 82 := certify9R (by decide +kernel)
private theorem u78_16_11 : Slice9R s78 78 78 16 82 84 := certify9R (by decide +kernel)
private theorem u78_16_12 : Slice9R s78 78 78 16 84 114 := certify9R (by decide +kernel)
private theorem u78_16_13 : Slice9R s78 78 78 16 114 117 := certify9R (by decide +kernel)
private theorem u78_16_14 : Slice9R s78 78 78 16 117 147 := certify9R (by decide +kernel)
private theorem u78_16_15 : Slice9R s78 78 78 16 147 151 := certify9R (by decide +kernel)
private theorem u78_16_16 : Slice9R s78 78 78 16 151 184 := certify9R (by decide +kernel)
private theorem u78_16_17 : Slice9R s78 78 78 16 184 220 := certify9R (by decide +kernel)
private theorem u78_16_18 : Slice9R s78 78 78 16 220 288 := certify9R (by decide +kernel)
private theorem u78_16_19 : Slice9R s78 78 78 16 288 360 := certify9R (by decide +kernel)
private theorem u78_16_20 : Slice9R s78 78 78 16 360 469 := certify9R (by decide +kernel)
private theorem u78_16_21 : Slice9R s78 78 78 16 469 1296 := certify9R (by decide +kernel)
private theorem run78_16 : Slice9R s78 78 78 16 0 1296 := (link9R (link9R (link9R (link9R u78_16_0 u78_16_1) (link9R u78_16_2 (link9R u78_16_3 u78_16_4))) (link9R (link9R u78_16_5 (link9R u78_16_6 u78_16_7)) (link9R u78_16_8 (link9R u78_16_9 u78_16_10)))) (link9R (link9R (link9R u78_16_11 u78_16_12) (link9R u78_16_13 (link9R u78_16_14 u78_16_15))) (link9R (link9R u78_16_16 (link9R u78_16_17 u78_16_18)) (link9R u78_16_19 (link9R u78_16_20 u78_16_21)))))
private theorem u78_17_0 : Slice9R s78 78 78 17 0 8 := certify9R (by decide +kernel)
private theorem u78_17_1 : Slice9R s78 78 78 17 8 10 := certify9R (by decide +kernel)
private theorem u78_17_2 : Slice9R s78 78 78 17 10 12 := certify9R (by decide +kernel)
private theorem u78_17_3 : Slice9R s78 78 78 17 12 14 := certify9R (by decide +kernel)
private theorem u78_17_4 : Slice9R s78 78 78 17 14 42 := certify9R (by decide +kernel)
private theorem u78_17_5 : Slice9R s78 78 78 17 42 45 := certify9R (by decide +kernel)
private theorem u78_17_6 : Slice9R s78 78 78 17 45 47 := certify9R (by decide +kernel)
private theorem u78_17_7 : Slice9R s78 78 78 17 47 73 := certify9R (by decide +kernel)
private theorem u78_17_8 : Slice9R s78 78 78 17 73 79 := certify9R (by decide +kernel)
private theorem u78_17_9 : Slice9R s78 78 78 17 79 81 := certify9R (by decide +kernel)
private theorem u78_17_10 : Slice9R s78 78 78 17 81 83 := certify9R (by decide +kernel)
private theorem u78_17_11 : Slice9R s78 78 78 17 83 113 := certify9R (by decide +kernel)
private theorem u78_17_12 : Slice9R s78 78 78 17 113 116 := certify9R (by decide +kernel)
private theorem u78_17_13 : Slice9R s78 78 78 17 116 147 := certify9R (by decide +kernel)
private theorem u78_17_14 : Slice9R s78 78 78 17 147 151 := certify9R (by decide +kernel)
private theorem u78_17_15 : Slice9R s78 78 78 17 151 185 := certify9R (by decide +kernel)
private theorem u78_17_16 : Slice9R s78 78 78 17 185 254 := certify9R (by decide +kernel)
private theorem u78_17_17 : Slice9R s78 78 78 17 254 325 := certify9R (by decide +kernel)
private theorem u78_17_18 : Slice9R s78 78 78 17 325 433 := certify9R (by decide +kernel)
private theorem u78_17_19 : Slice9R s78 78 78 17 433 1296 := certify9R (by decide +kernel)
private theorem run78_17 : Slice9R s78 78 78 17 0 1296 := (link9R (link9R (link9R (link9R u78_17_0 u78_17_1) (link9R u78_17_2 (link9R u78_17_3 u78_17_4))) (link9R (link9R u78_17_5 u78_17_6) (link9R u78_17_7 (link9R u78_17_8 u78_17_9)))) (link9R (link9R (link9R u78_17_10 u78_17_11) (link9R u78_17_12 (link9R u78_17_13 u78_17_14))) (link9R (link9R u78_17_15 u78_17_16) (link9R u78_17_17 (link9R u78_17_18 u78_17_19)))))
private theorem u78_18_0 : Slice9R s78 78 78 18 0 8 := certify9R (by decide +kernel)
private theorem u78_18_1 : Slice9R s78 78 78 18 8 10 := certify9R (by decide +kernel)
private theorem u78_18_2 : Slice9R s78 78 78 18 10 12 := certify9R (by decide +kernel)
private theorem u78_18_3 : Slice9R s78 78 78 18 12 37 := certify9R (by decide +kernel)
private theorem u78_18_4 : Slice9R s78 78 78 18 37 43 := certify9R (by decide +kernel)
private theorem u78_18_5 : Slice9R s78 78 78 18 43 45 := certify9R (by decide +kernel)
private theorem u78_18_6 : Slice9R s78 78 78 18 45 47 := certify9R (by decide +kernel)
private theorem u78_18_7 : Slice9R s78 78 78 18 47 77 := certify9R (by decide +kernel)
private theorem u78_18_8 : Slice9R s78 78 78 18 77 80 := certify9R (by decide +kernel)
private theorem u78_18_9 : Slice9R s78 78 78 18 80 82 := certify9R (by decide +kernel)
private theorem u78_18_10 : Slice9R s78 78 78 18 82 113 := certify9R (by decide +kernel)
private theorem u78_18_11 : Slice9R s78 78 78 18 113 116 := certify9R (by decide +kernel)
private theorem u78_18_12 : Slice9R s78 78 78 18 116 149 := certify9R (by decide +kernel)
private theorem u78_18_13 : Slice9R s78 78 78 18 149 184 := certify9R (by decide +kernel)
private theorem u78_18_14 : Slice9R s78 78 78 18 184 254 := certify9R (by decide +kernel)
private theorem u78_18_15 : Slice9R s78 78 78 18 254 360 := certify9R (by decide +kernel)
private theorem u78_18_16 : Slice9R s78 78 78 18 360 1296 := certify9R (by decide +kernel)
private theorem run78_18 : Slice9R s78 78 78 18 0 1296 := (link9R (link9R (link9R (link9R u78_18_0 u78_18_1) (link9R u78_18_2 u78_18_3)) (link9R (link9R u78_18_4 u78_18_5) (link9R u78_18_6 u78_18_7))) (link9R (link9R (link9R u78_18_8 u78_18_9) (link9R u78_18_10 u78_18_11)) (link9R (link9R u78_18_12 u78_18_13) (link9R u78_18_14 (link9R u78_18_15 u78_18_16)))))
private theorem u78_19_0 : Slice9R s78 78 78 19 0 7 := certify9R (by decide +kernel)
private theorem u78_19_1 : Slice9R s78 78 78 19 7 9 := certify9R (by decide +kernel)
private theorem u78_19_2 : Slice9R s78 78 78 19 9 11 := certify9R (by decide +kernel)
private theorem u78_19_3 : Slice9R s78 78 78 19 11 37 := certify9R (by decide +kernel)
private theorem u78_19_4 : Slice9R s78 78 78 19 37 43 := certify9R (by decide +kernel)
private theorem u78_19_5 : Slice9R s78 78 78 19 43 45 := certify9R (by decide +kernel)
private theorem u78_19_6 : Slice9R s78 78 78 19 45 47 := certify9R (by decide +kernel)
private theorem u78_19_7 : Slice9R s78 78 78 19 47 77 := certify9R (by decide +kernel)
private theorem u78_19_8 : Slice9R s78 78 78 19 77 80 := certify9R (by decide +kernel)
private theorem u78_19_9 : Slice9R s78 78 78 19 80 110 := certify9R (by decide +kernel)
private theorem u78_19_10 : Slice9R s78 78 78 19 110 115 := certify9R (by decide +kernel)
private theorem u78_19_11 : Slice9R s78 78 78 19 115 149 := certify9R (by decide +kernel)
private theorem u78_19_12 : Slice9R s78 78 78 19 149 218 := certify9R (by decide +kernel)
private theorem u78_19_13 : Slice9R s78 78 78 19 218 324 := certify9R (by decide +kernel)
private theorem u78_19_14 : Slice9R s78 78 78 19 324 1296 := certify9R (by decide +kernel)
private theorem run78_19 : Slice9R s78 78 78 19 0 1296 := (link9R (link9R (link9R u78_19_0 (link9R u78_19_1 u78_19_2)) (link9R (link9R u78_19_3 u78_19_4) (link9R u78_19_5 u78_19_6))) (link9R (link9R (link9R u78_19_7 u78_19_8) (link9R u78_19_9 u78_19_10)) (link9R (link9R u78_19_11 u78_19_12) (link9R u78_19_13 u78_19_14))))
private theorem u78_20_0 : Slice9R s78 78 78 20 0 7 := certify9R (by decide +kernel)
private theorem u78_20_1 : Slice9R s78 78 78 20 7 9 := certify9R (by decide +kernel)
private theorem u78_20_2 : Slice9R s78 78 78 20 9 11 := certify9R (by decide +kernel)
private theorem u78_20_3 : Slice9R s78 78 78 20 11 41 := certify9R (by decide +kernel)
private theorem u78_20_4 : Slice9R s78 78 78 20 41 44 := certify9R (by decide +kernel)
private theorem u78_20_5 : Slice9R s78 78 78 20 44 46 := certify9R (by decide +kernel)
private theorem u78_20_6 : Slice9R s78 78 78 20 46 77 := certify9R (by decide +kernel)
private theorem u78_20_7 : Slice9R s78 78 78 20 77 80 := certify9R (by decide +kernel)
private theorem u78_20_8 : Slice9R s78 78 78 20 80 113 := certify9R (by decide +kernel)
private theorem u78_20_9 : Slice9R s78 78 78 20 113 148 := certify9R (by decide +kernel)
private theorem u78_20_10 : Slice9R s78 78 78 20 148 219 := certify9R (by decide +kernel)
private theorem u78_20_11 : Slice9R s78 78 78 20 219 396 := certify9R (by decide +kernel)
private theorem u78_20_12 : Slice9R s78 78 78 20 396 1296 := certify9R (by decide +kernel)
private theorem run78_20 : Slice9R s78 78 78 20 0 1296 := (link9R (link9R (link9R u78_20_0 (link9R u78_20_1 u78_20_2)) (link9R u78_20_3 (link9R u78_20_4 u78_20_5))) (link9R (link9R u78_20_6 (link9R u78_20_7 u78_20_8)) (link9R (link9R u78_20_9 u78_20_10) (link9R u78_20_11 u78_20_12))))
private theorem u78_21_0 : Slice9R s78 78 78 21 0 7 := certify9R (by decide +kernel)
private theorem u78_21_1 : Slice9R s78 78 78 21 7 9 := certify9R (by decide +kernel)
private theorem u78_21_2 : Slice9R s78 78 78 21 9 37 := certify9R (by decide +kernel)
private theorem u78_21_3 : Slice9R s78 78 78 21 37 43 := certify9R (by decide +kernel)
private theorem u78_21_4 : Slice9R s78 78 78 21 43 45 := certify9R (by decide +kernel)
private theorem u78_21_5 : Slice9R s78 78 78 21 45 77 := certify9R (by decide +kernel)
private theorem u78_21_6 : Slice9R s78 78 78 21 77 109 := certify9R (by decide +kernel)
private theorem u78_21_7 : Slice9R s78 78 78 21 109 146 := certify9R (by decide +kernel)
private theorem u78_21_8 : Slice9R s78 78 78 21 146 253 := certify9R (by decide +kernel)
private theorem u78_21_9 : Slice9R s78 78 78 21 253 1296 := certify9R (by decide +kernel)
private theorem run78_21 : Slice9R s78 78 78 21 0 1296 := (link9R (link9R (link9R u78_21_0 u78_21_1) (link9R u78_21_2 (link9R u78_21_3 u78_21_4))) (link9R (link9R u78_21_5 u78_21_6) (link9R u78_21_7 (link9R u78_21_8 u78_21_9))))
private theorem u78_22_0 : Slice9R s78 78 78 22 0 7 := certify9R (by decide +kernel)
private theorem u78_22_1 : Slice9R s78 78 78 22 7 9 := certify9R (by decide +kernel)
private theorem u78_22_2 : Slice9R s78 78 78 22 9 41 := certify9R (by decide +kernel)
private theorem u78_22_3 : Slice9R s78 78 78 22 41 44 := certify9R (by decide +kernel)
private theorem u78_22_4 : Slice9R s78 78 78 22 44 77 := certify9R (by decide +kernel)
private theorem u78_22_5 : Slice9R s78 78 78 22 77 112 := certify9R (by decide +kernel)
private theorem u78_22_6 : Slice9R s78 78 78 22 112 218 := certify9R (by decide +kernel)
private theorem u78_22_7 : Slice9R s78 78 78 22 218 1296 := certify9R (by decide +kernel)
private theorem run78_22 : Slice9R s78 78 78 22 0 1296 := (link9R (link9R (link9R u78_22_0 u78_22_1) (link9R u78_22_2 u78_22_3)) (link9R (link9R u78_22_4 u78_22_5) (link9R u78_22_6 u78_22_7)))
private theorem u78_23_0 : Slice9R s78 78 78 23 0 6 := certify9R (by decide +kernel)
private theorem u78_23_1 : Slice9R s78 78 78 23 6 8 := certify9R (by decide +kernel)
private theorem u78_23_2 : Slice9R s78 78 78 23 8 37 := certify9R (by decide +kernel)
private theorem u78_23_3 : Slice9R s78 78 78 23 37 42 := certify9R (by decide +kernel)
private theorem u78_23_4 : Slice9R s78 78 78 23 42 75 := certify9R (by decide +kernel)
private theorem u78_23_5 : Slice9R s78 78 78 23 75 111 := certify9R (by decide +kernel)
private theorem u78_23_6 : Slice9R s78 78 78 23 111 1296 := certify9R (by decide +kernel)
private theorem run78_23 : Slice9R s78 78 78 23 0 1296 := (link9R (link9R u78_23_0 (link9R u78_23_1 u78_23_2)) (link9R (link9R u78_23_3 u78_23_4) (link9R u78_23_5 u78_23_6)))
private theorem u78_24_0 : Slice9R s78 78 78 24 0 6 := certify9R (by decide +kernel)
private theorem u78_24_1 : Slice9R s78 78 78 24 6 8 := certify9R (by decide +kernel)
private theorem u78_24_2 : Slice9R s78 78 78 24 8 40 := certify9R (by decide +kernel)
private theorem u78_24_3 : Slice9R s78 78 78 24 40 74 := certify9R (by decide +kernel)
private theorem u78_24_4 : Slice9R s78 78 78 24 74 181 := certify9R (by decide +kernel)
private theorem u78_24_5 : Slice9R s78 78 78 24 181 1296 := certify9R (by decide +kernel)
private theorem run78_24 : Slice9R s78 78 78 24 0 1296 := (link9R (link9R u78_24_0 (link9R u78_24_1 u78_24_2)) (link9R u78_24_3 (link9R u78_24_4 u78_24_5)))
private theorem u78_25_0 : Slice9R s78 78 78 25 0 6 := certify9R (by decide +kernel)
private theorem u78_25_1 : Slice9R s78 78 78 25 6 39 := certify9R (by decide +kernel)
private theorem u78_25_2 : Slice9R s78 78 78 25 39 75 := certify9R (by decide +kernel)
private theorem u78_25_3 : Slice9R s78 78 78 25 75 1296 := certify9R (by decide +kernel)
private theorem run78_25 : Slice9R s78 78 78 25 0 1296 := (link9R (link9R u78_25_0 u78_25_1) (link9R u78_25_2 u78_25_3))
private theorem u78_26_0 : Slice9R s78 78 78 26 0 6 := certify9R (by decide +kernel)
private theorem u78_26_1 : Slice9R s78 78 78 26 6 73 := certify9R (by decide +kernel)
private theorem u78_26_2 : Slice9R s78 78 78 26 73 1296 := certify9R (by decide +kernel)
private theorem run78_26 : Slice9R s78 78 78 26 0 1296 := (link9R u78_26_0 (link9R u78_26_1 u78_26_2))
private theorem u78_27_0 : Slice9R s78 78 78 27 0 38 := certify9R (by decide +kernel)
private theorem u78_27_1 : Slice9R s78 78 78 27 38 1296 := certify9R (by decide +kernel)
private theorem run78_27 : Slice9R s78 78 78 27 0 1296 := (link9R u78_27_0 u78_27_1)
private theorem u78_28_0 : Slice9R s78 78 78 28 0 144 := certify9R (by decide +kernel)
private theorem u78_28_1 : Slice9R s78 78 78 28 144 1296 := certify9R (by decide +kernel)
private theorem run78_28 : Slice9R s78 78 78 28 0 1296 := (link9R u78_28_0 u78_28_1)
private theorem u78_29_0 : Slice9R s78 78 78 29 0 1296 := certify9R (by decide +kernel)
private theorem run78_29 : Slice9R s78 78 78 29 0 1296 := u78_29_0
private theorem u78_30_0 : Slice9R s78 78 78 30 0 1296 := certify9R (by decide +kernel)
private theorem run78_30 : Slice9R s78 78 78 30 0 1296 := u78_30_0
private theorem u78_31_0 : Slice9R s78 78 78 31 0 1296 := certify9R (by decide +kernel)
private theorem run78_31 : Slice9R s78 78 78 31 0 1296 := u78_31_0
private theorem u78_32_0 : Slice9R s78 78 78 32 0 1296 := certify9R (by decide +kernel)
private theorem run78_32 : Slice9R s78 78 78 32 0 1296 := u78_32_0
theorem full78 : Full9R s78 78 78 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run78_7
  by_cases e8 : q = 8
  · subst q; exact run78_8
  by_cases e9 : q = 9
  · subst q; exact run78_9
  by_cases e10 : q = 10
  · subst q; exact run78_10
  by_cases e11 : q = 11
  · subst q; exact run78_11
  by_cases e12 : q = 12
  · subst q; exact run78_12
  by_cases e13 : q = 13
  · subst q; exact run78_13
  by_cases e14 : q = 14
  · subst q; exact run78_14
  by_cases e15 : q = 15
  · subst q; exact run78_15
  by_cases e16 : q = 16
  · subst q; exact run78_16
  by_cases e17 : q = 17
  · subst q; exact run78_17
  by_cases e18 : q = 18
  · subst q; exact run78_18
  by_cases e19 : q = 19
  · subst q; exact run78_19
  by_cases e20 : q = 20
  · subst q; exact run78_20
  by_cases e21 : q = 21
  · subst q; exact run78_21
  by_cases e22 : q = 22
  · subst q; exact run78_22
  by_cases e23 : q = 23
  · subst q; exact run78_23
  by_cases e24 : q = 24
  · subst q; exact run78_24
  by_cases e25 : q = 25
  · subst q; exact run78_25
  by_cases e26 : q = 26
  · subst q; exact run78_26
  by_cases e27 : q = 27
  · subst q; exact run78_27
  by_cases e28 : q = 28
  · subst q; exact run78_28
  by_cases e29 : q = 29
  · subst q; exact run78_29
  by_cases e30 : q = 30
  · subst q; exact run78_30
  by_cases e31 : q = 31
  · subst q; exact run78_31
  by_cases e32 : q = 32
  · subst q; exact run78_32
  omega
end E612.Odd.Keel.Low
