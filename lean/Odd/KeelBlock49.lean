import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s49 : Stream := keelInput% 49 49 ".lake/keel/49-49.bin"
theorem grid49 : grid 49 = true := by decide +kernel
theorem page49 : pages s49 49 49 = true := by decide +kernel
theorem cap49 : SharpR s49 49 49 := by unfold SharpR; decide +kernel
private theorem u49_7_0 : Slice9R s49 49 49 7 0 1296 := certify9R (by decide +kernel)
private theorem run49_7 : Slice9R s49 49 49 7 0 1296 := u49_7_0
private theorem u49_8_0 : Slice9R s49 49 49 8 0 1296 := certify9R (by decide +kernel)
private theorem run49_8 : Slice9R s49 49 49 8 0 1296 := u49_8_0
private theorem u49_9_0 : Slice9R s49 49 49 9 0 64 := certify9R (by decide +kernel)
private theorem u49_9_1 : Slice9R s49 49 49 9 64 1296 := certify9R (by decide +kernel)
private theorem run49_9 : Slice9R s49 49 49 9 0 1296 := (link9R u49_9_0 u49_9_1)
private theorem u49_10_0 : Slice9R s49 49 49 10 0 25 := certify9R (by decide +kernel)
private theorem u49_10_1 : Slice9R s49 49 49 10 25 55 := certify9R (by decide +kernel)
private theorem u49_10_2 : Slice9R s49 49 49 10 55 61 := certify9R (by decide +kernel)
private theorem u49_10_3 : Slice9R s49 49 49 10 61 94 := certify9R (by decide +kernel)
private theorem u49_10_4 : Slice9R s49 49 49 10 94 159 := certify9R (by decide +kernel)
private theorem u49_10_5 : Slice9R s49 49 49 10 159 723 := certify9R (by decide +kernel)
private theorem u49_10_6 : Slice9R s49 49 49 10 723 1296 := certify9R (by decide +kernel)
private theorem run49_10 : Slice9R s49 49 49 10 0 1296 := (link9R (link9R u49_10_0 (link9R u49_10_1 u49_10_2)) (link9R (link9R u49_10_3 u49_10_4) (link9R u49_10_5 u49_10_6)))
private theorem u49_11_0 : Slice9R s49 49 49 11 0 21 := certify9R (by decide +kernel)
private theorem u49_11_1 : Slice9R s49 49 49 11 21 26 := certify9R (by decide +kernel)
private theorem u49_11_2 : Slice9R s49 49 49 11 26 54 := certify9R (by decide +kernel)
private theorem u49_11_3 : Slice9R s49 49 49 11 54 59 := certify9R (by decide +kernel)
private theorem u49_11_4 : Slice9R s49 49 49 11 59 89 := certify9R (by decide +kernel)
private theorem u49_11_5 : Slice9R s49 49 49 11 89 121 := certify9R (by decide +kernel)
private theorem u49_11_6 : Slice9R s49 49 49 11 121 126 := certify9R (by decide +kernel)
private theorem u49_11_7 : Slice9R s49 49 49 11 126 436 := certify9R (by decide +kernel)
private theorem u49_11_8 : Slice9R s49 49 49 11 436 651 := certify9R (by decide +kernel)
private theorem u49_11_9 : Slice9R s49 49 49 11 651 1296 := certify9R (by decide +kernel)
private theorem run49_11 : Slice9R s49 49 49 11 0 1296 := (link9R (link9R (link9R u49_11_0 u49_11_1) (link9R u49_11_2 (link9R u49_11_3 u49_11_4))) (link9R (link9R u49_11_5 u49_11_6) (link9R u49_11_7 (link9R u49_11_8 u49_11_9))))
private theorem u49_12_0 : Slice9R s49 49 49 12 0 18 := certify9R (by decide +kernel)
private theorem u49_12_1 : Slice9R s49 49 49 12 18 22 := certify9R (by decide +kernel)
private theorem u49_12_2 : Slice9R s49 49 49 12 22 50 := certify9R (by decide +kernel)
private theorem u49_12_3 : Slice9R s49 49 49 12 50 54 := certify9R (by decide +kernel)
private theorem u49_12_4 : Slice9R s49 49 49 12 54 84 := certify9R (by decide +kernel)
private theorem u49_12_5 : Slice9R s49 49 49 12 84 88 := certify9R (by decide +kernel)
private theorem u49_12_6 : Slice9R s49 49 49 12 88 119 := certify9R (by decide +kernel)
private theorem u49_12_7 : Slice9R s49 49 49 12 119 123 := certify9R (by decide +kernel)
private theorem u49_12_8 : Slice9R s49 49 49 12 123 156 := certify9R (by decide +kernel)
private theorem u49_12_9 : Slice9R s49 49 49 12 156 365 := certify9R (by decide +kernel)
private theorem u49_12_10 : Slice9R s49 49 49 12 365 578 := certify9R (by decide +kernel)
private theorem u49_12_11 : Slice9R s49 49 49 12 578 1296 := certify9R (by decide +kernel)
private theorem run49_12 : Slice9R s49 49 49 12 0 1296 := (link9R (link9R (link9R u49_12_0 (link9R u49_12_1 u49_12_2)) (link9R u49_12_3 (link9R u49_12_4 u49_12_5))) (link9R (link9R u49_12_6 (link9R u49_12_7 u49_12_8)) (link9R u49_12_9 (link9R u49_12_10 u49_12_11))))
private theorem u49_13_0 : Slice9R s49 49 49 13 0 16 := certify9R (by decide +kernel)
private theorem u49_13_1 : Slice9R s49 49 49 13 16 19 := certify9R (by decide +kernel)
private theorem u49_13_2 : Slice9R s49 49 49 13 19 22 := certify9R (by decide +kernel)
private theorem u49_13_3 : Slice9R s49 49 49 13 22 50 := certify9R (by decide +kernel)
private theorem u49_13_4 : Slice9R s49 49 49 13 50 53 := certify9R (by decide +kernel)
private theorem u49_13_5 : Slice9R s49 49 49 13 53 83 := certify9R (by decide +kernel)
private theorem u49_13_6 : Slice9R s49 49 49 13 83 86 := certify9R (by decide +kernel)
private theorem u49_13_7 : Slice9R s49 49 49 13 86 118 := certify9R (by decide +kernel)
private theorem u49_13_8 : Slice9R s49 49 49 13 118 153 := certify9R (by decide +kernel)
private theorem u49_13_9 : Slice9R s49 49 49 13 153 189 := certify9R (by decide +kernel)
private theorem u49_13_10 : Slice9R s49 49 49 13 189 399 := certify9R (by decide +kernel)
private theorem u49_13_11 : Slice9R s49 49 49 13 399 578 := certify9R (by decide +kernel)
private theorem u49_13_12 : Slice9R s49 49 49 13 578 1296 := certify9R (by decide +kernel)
private theorem run49_13 : Slice9R s49 49 49 13 0 1296 := (link9R (link9R (link9R u49_13_0 (link9R u49_13_1 u49_13_2)) (link9R u49_13_3 (link9R u49_13_4 u49_13_5))) (link9R (link9R u49_13_6 (link9R u49_13_7 u49_13_8)) (link9R (link9R u49_13_9 u49_13_10) (link9R u49_13_11 u49_13_12))))
private theorem u49_14_0 : Slice9R s49 49 49 14 0 13 := certify9R (by decide +kernel)
private theorem u49_14_1 : Slice9R s49 49 49 14 13 16 := certify9R (by decide +kernel)
private theorem u49_14_2 : Slice9R s49 49 49 14 16 19 := certify9R (by decide +kernel)
private theorem u49_14_3 : Slice9R s49 49 49 14 19 46 := certify9R (by decide +kernel)
private theorem u49_14_4 : Slice9R s49 49 49 14 46 49 := certify9R (by decide +kernel)
private theorem u49_14_5 : Slice9R s49 49 49 14 49 52 := certify9R (by decide +kernel)
private theorem u49_14_6 : Slice9R s49 49 49 14 52 81 := certify9R (by decide +kernel)
private theorem u49_14_7 : Slice9R s49 49 49 14 81 84 := certify9R (by decide +kernel)
private theorem u49_14_8 : Slice9R s49 49 49 14 84 114 := certify9R (by decide +kernel)
private theorem u49_14_9 : Slice9R s49 49 49 14 114 119 := certify9R (by decide +kernel)
private theorem u49_14_10 : Slice9R s49 49 49 14 119 152 := certify9R (by decide +kernel)
private theorem u49_14_11 : Slice9R s49 49 49 14 152 187 := certify9R (by decide +kernel)
private theorem u49_14_12 : Slice9R s49 49 49 14 187 257 := certify9R (by decide +kernel)
private theorem u49_14_13 : Slice9R s49 49 49 14 257 362 := certify9R (by decide +kernel)
private theorem u49_14_14 : Slice9R s49 49 49 14 362 506 := certify9R (by decide +kernel)
private theorem u49_14_15 : Slice9R s49 49 49 14 506 1296 := certify9R (by decide +kernel)
private theorem run49_14 : Slice9R s49 49 49 14 0 1296 := (link9R (link9R (link9R (link9R u49_14_0 u49_14_1) (link9R u49_14_2 u49_14_3)) (link9R (link9R u49_14_4 u49_14_5) (link9R u49_14_6 u49_14_7))) (link9R (link9R (link9R u49_14_8 u49_14_9) (link9R u49_14_10 u49_14_11)) (link9R (link9R u49_14_12 u49_14_13) (link9R u49_14_14 u49_14_15))))
private theorem u49_15_0 : Slice9R s49 49 49 15 0 11 := certify9R (by decide +kernel)
private theorem u49_15_1 : Slice9R s49 49 49 15 11 14 := certify9R (by decide +kernel)
private theorem u49_15_2 : Slice9R s49 49 49 15 14 17 := certify9R (by decide +kernel)
private theorem u49_15_3 : Slice9R s49 49 49 15 17 44 := certify9R (by decide +kernel)
private theorem u49_15_4 : Slice9R s49 49 49 15 44 48 := certify9R (by decide +kernel)
private theorem u49_15_5 : Slice9R s49 49 49 15 48 51 := certify9R (by decide +kernel)
private theorem u49_15_6 : Slice9R s49 49 49 15 51 81 := certify9R (by decide +kernel)
private theorem u49_15_7 : Slice9R s49 49 49 15 81 84 := certify9R (by decide +kernel)
private theorem u49_15_8 : Slice9R s49 49 49 15 84 115 := certify9R (by decide +kernel)
private theorem u49_15_9 : Slice9R s49 49 49 15 115 119 := certify9R (by decide +kernel)
private theorem u49_15_10 : Slice9R s49 49 49 15 119 152 := certify9R (by decide +kernel)
private theorem u49_15_11 : Slice9R s49 49 49 15 152 187 := certify9R (by decide +kernel)
private theorem u49_15_12 : Slice9R s49 49 49 15 187 288 := certify9R (by decide +kernel)
private theorem u49_15_13 : Slice9R s49 49 49 15 288 397 := certify9R (by decide +kernel)
private theorem u49_15_14 : Slice9R s49 49 49 15 397 1296 := certify9R (by decide +kernel)
private theorem run49_15 : Slice9R s49 49 49 15 0 1296 := (link9R (link9R (link9R u49_15_0 (link9R u49_15_1 u49_15_2)) (link9R (link9R u49_15_3 u49_15_4) (link9R u49_15_5 u49_15_6))) (link9R (link9R (link9R u49_15_7 u49_15_8) (link9R u49_15_9 u49_15_10)) (link9R (link9R u49_15_11 u49_15_12) (link9R u49_15_13 u49_15_14))))
private theorem u49_16_0 : Slice9R s49 49 49 16 0 10 := certify9R (by decide +kernel)
private theorem u49_16_1 : Slice9R s49 49 49 16 10 13 := certify9R (by decide +kernel)
private theorem u49_16_2 : Slice9R s49 49 49 16 13 16 := certify9R (by decide +kernel)
private theorem u49_16_3 : Slice9R s49 49 49 16 16 45 := certify9R (by decide +kernel)
private theorem u49_16_4 : Slice9R s49 49 49 16 45 48 := certify9R (by decide +kernel)
private theorem u49_16_5 : Slice9R s49 49 49 16 48 79 := certify9R (by decide +kernel)
private theorem u49_16_6 : Slice9R s49 49 49 16 79 83 := certify9R (by decide +kernel)
private theorem u49_16_7 : Slice9R s49 49 49 16 83 114 := certify9R (by decide +kernel)
private theorem u49_16_8 : Slice9R s49 49 49 16 114 118 := certify9R (by decide +kernel)
private theorem u49_16_9 : Slice9R s49 49 49 16 118 152 := certify9R (by decide +kernel)
private theorem u49_16_10 : Slice9R s49 49 49 16 152 220 := certify9R (by decide +kernel)
private theorem u49_16_11 : Slice9R s49 49 49 16 220 325 := certify9R (by decide +kernel)
private theorem u49_16_12 : Slice9R s49 49 49 16 325 1296 := certify9R (by decide +kernel)
private theorem run49_16 : Slice9R s49 49 49 16 0 1296 := (link9R (link9R (link9R u49_16_0 (link9R u49_16_1 u49_16_2)) (link9R u49_16_3 (link9R u49_16_4 u49_16_5))) (link9R (link9R u49_16_6 (link9R u49_16_7 u49_16_8)) (link9R (link9R u49_16_9 u49_16_10) (link9R u49_16_11 u49_16_12))))
private theorem u49_17_0 : Slice9R s49 49 49 17 0 10 := certify9R (by decide +kernel)
private theorem u49_17_1 : Slice9R s49 49 49 17 10 13 := certify9R (by decide +kernel)
private theorem u49_17_2 : Slice9R s49 49 49 17 13 43 := certify9R (by decide +kernel)
private theorem u49_17_3 : Slice9R s49 49 49 17 43 47 := certify9R (by decide +kernel)
private theorem u49_17_4 : Slice9R s49 49 49 17 47 75 := certify9R (by decide +kernel)
private theorem u49_17_5 : Slice9R s49 49 49 17 75 81 := certify9R (by decide +kernel)
private theorem u49_17_6 : Slice9R s49 49 49 17 81 112 := certify9R (by decide +kernel)
private theorem u49_17_7 : Slice9R s49 49 49 17 112 117 := certify9R (by decide +kernel)
private theorem u49_17_8 : Slice9R s49 49 49 17 117 151 := certify9R (by decide +kernel)
private theorem u49_17_9 : Slice9R s49 49 49 17 151 252 := certify9R (by decide +kernel)
private theorem u49_17_10 : Slice9R s49 49 49 17 252 362 := certify9R (by decide +kernel)
private theorem u49_17_11 : Slice9R s49 49 49 17 362 1296 := certify9R (by decide +kernel)
private theorem run49_17 : Slice9R s49 49 49 17 0 1296 := (link9R (link9R (link9R u49_17_0 (link9R u49_17_1 u49_17_2)) (link9R u49_17_3 (link9R u49_17_4 u49_17_5))) (link9R (link9R u49_17_6 (link9R u49_17_7 u49_17_8)) (link9R u49_17_9 (link9R u49_17_10 u49_17_11))))
private theorem u49_18_0 : Slice9R s49 49 49 18 0 9 := certify9R (by decide +kernel)
private theorem u49_18_1 : Slice9R s49 49 49 18 9 12 := certify9R (by decide +kernel)
private theorem u49_18_2 : Slice9R s49 49 49 18 12 42 := certify9R (by decide +kernel)
private theorem u49_18_3 : Slice9R s49 49 49 18 42 46 := certify9R (by decide +kernel)
private theorem u49_18_4 : Slice9R s49 49 49 18 46 75 := certify9R (by decide +kernel)
private theorem u49_18_5 : Slice9R s49 49 49 18 75 81 := certify9R (by decide +kernel)
private theorem u49_18_6 : Slice9R s49 49 49 18 81 114 := certify9R (by decide +kernel)
private theorem u49_18_7 : Slice9R s49 49 49 18 114 149 := certify9R (by decide +kernel)
private theorem u49_18_8 : Slice9R s49 49 49 18 149 220 := certify9R (by decide +kernel)
private theorem u49_18_9 : Slice9R s49 49 49 18 220 397 := certify9R (by decide +kernel)
private theorem u49_18_10 : Slice9R s49 49 49 18 397 1296 := certify9R (by decide +kernel)
private theorem run49_18 : Slice9R s49 49 49 18 0 1296 := (link9R (link9R (link9R u49_18_0 u49_18_1) (link9R u49_18_2 (link9R u49_18_3 u49_18_4))) (link9R (link9R u49_18_5 (link9R u49_18_6 u49_18_7)) (link9R u49_18_8 (link9R u49_18_9 u49_18_10))))
private theorem u49_19_0 : Slice9R s49 49 49 19 0 9 := certify9R (by decide +kernel)
private theorem u49_19_1 : Slice9R s49 49 49 19 9 12 := certify9R (by decide +kernel)
private theorem u49_19_2 : Slice9R s49 49 49 19 12 43 := certify9R (by decide +kernel)
private theorem u49_19_3 : Slice9R s49 49 49 19 43 46 := certify9R (by decide +kernel)
private theorem u49_19_4 : Slice9R s49 49 49 19 46 77 := certify9R (by decide +kernel)
private theorem u49_19_5 : Slice9R s49 49 49 19 77 81 := certify9R (by decide +kernel)
private theorem u49_19_6 : Slice9R s49 49 49 19 81 115 := certify9R (by decide +kernel)
private theorem u49_19_7 : Slice9R s49 49 49 19 115 184 := certify9R (by decide +kernel)
private theorem u49_19_8 : Slice9R s49 49 49 19 184 360 := certify9R (by decide +kernel)
private theorem u49_19_9 : Slice9R s49 49 49 19 360 1296 := certify9R (by decide +kernel)
private theorem run49_19 : Slice9R s49 49 49 19 0 1296 := (link9R (link9R (link9R u49_19_0 u49_19_1) (link9R u49_19_2 (link9R u49_19_3 u49_19_4))) (link9R (link9R u49_19_5 u49_19_6) (link9R u49_19_7 (link9R u49_19_8 u49_19_9))))
private theorem u49_20_0 : Slice9R s49 49 49 20 0 9 := certify9R (by decide +kernel)
private theorem u49_20_1 : Slice9R s49 49 49 20 9 39 := certify9R (by decide +kernel)
private theorem u49_20_2 : Slice9R s49 49 49 20 39 45 := certify9R (by decide +kernel)
private theorem u49_20_3 : Slice9R s49 49 49 20 45 77 := certify9R (by decide +kernel)
private theorem u49_20_4 : Slice9R s49 49 49 20 77 111 := certify9R (by decide +kernel)
private theorem u49_20_5 : Slice9R s49 49 49 20 111 182 := certify9R (by decide +kernel)
private theorem u49_20_6 : Slice9R s49 49 49 20 182 396 := certify9R (by decide +kernel)
private theorem u49_20_7 : Slice9R s49 49 49 20 396 1296 := certify9R (by decide +kernel)
private theorem run49_20 : Slice9R s49 49 49 20 0 1296 := (link9R (link9R (link9R u49_20_0 u49_20_1) (link9R u49_20_2 u49_20_3)) (link9R (link9R u49_20_4 u49_20_5) (link9R u49_20_6 u49_20_7)))
private theorem u49_21_0 : Slice9R s49 49 49 21 0 8 := certify9R (by decide +kernel)
private theorem u49_21_1 : Slice9R s49 49 49 21 8 11 := certify9R (by decide +kernel)
private theorem u49_21_2 : Slice9R s49 49 49 21 11 43 := certify9R (by decide +kernel)
private theorem u49_21_3 : Slice9R s49 49 49 21 43 76 := certify9R (by decide +kernel)
private theorem u49_21_4 : Slice9R s49 49 49 21 76 112 := certify9R (by decide +kernel)
private theorem u49_21_5 : Slice9R s49 49 49 21 112 253 := certify9R (by decide +kernel)
private theorem u49_21_6 : Slice9R s49 49 49 21 253 1296 := certify9R (by decide +kernel)
private theorem run49_21 : Slice9R s49 49 49 21 0 1296 := (link9R (link9R u49_21_0 (link9R u49_21_1 u49_21_2)) (link9R (link9R u49_21_3 u49_21_4) (link9R u49_21_5 u49_21_6)))
private theorem u49_22_0 : Slice9R s49 49 49 22 0 8 := certify9R (by decide +kernel)
private theorem u49_22_1 : Slice9R s49 49 49 22 8 39 := certify9R (by decide +kernel)
private theorem u49_22_2 : Slice9R s49 49 49 22 39 44 := certify9R (by decide +kernel)
private theorem u49_22_3 : Slice9R s49 49 49 22 44 109 := certify9R (by decide +kernel)
private theorem u49_22_4 : Slice9R s49 49 49 22 109 288 := certify9R (by decide +kernel)
private theorem u49_22_5 : Slice9R s49 49 49 22 288 1296 := certify9R (by decide +kernel)
private theorem run49_22 : Slice9R s49 49 49 22 0 1296 := (link9R (link9R u49_22_0 (link9R u49_22_1 u49_22_2)) (link9R u49_22_3 (link9R u49_22_4 u49_22_5)))
private theorem u49_23_0 : Slice9R s49 49 49 23 0 8 := certify9R (by decide +kernel)
private theorem u49_23_1 : Slice9R s49 49 49 23 8 41 := certify9R (by decide +kernel)
private theorem u49_23_2 : Slice9R s49 49 49 23 41 77 := certify9R (by decide +kernel)
private theorem u49_23_3 : Slice9R s49 49 49 23 77 1296 := certify9R (by decide +kernel)
private theorem run49_23 : Slice9R s49 49 49 23 0 1296 := (link9R (link9R u49_23_0 u49_23_1) (link9R u49_23_2 u49_23_3))
private theorem u49_24_0 : Slice9R s49 49 49 24 0 8 := certify9R (by decide +kernel)
private theorem u49_24_1 : Slice9R s49 49 49 24 8 73 := certify9R (by decide +kernel)
private theorem u49_24_2 : Slice9R s49 49 49 24 73 1296 := certify9R (by decide +kernel)
private theorem run49_24 : Slice9R s49 49 49 24 0 1296 := (link9R u49_24_0 (link9R u49_24_1 u49_24_2))
private theorem u49_25_0 : Slice9R s49 49 49 25 0 38 := certify9R (by decide +kernel)
private theorem u49_25_1 : Slice9R s49 49 49 25 38 216 := certify9R (by decide +kernel)
private theorem u49_25_2 : Slice9R s49 49 49 25 216 1296 := certify9R (by decide +kernel)
private theorem run49_25 : Slice9R s49 49 49 25 0 1296 := (link9R u49_25_0 (link9R u49_25_1 u49_25_2))
private theorem u49_26_0 : Slice9R s49 49 49 26 0 40 := certify9R (by decide +kernel)
private theorem u49_26_1 : Slice9R s49 49 49 26 40 1296 := certify9R (by decide +kernel)
private theorem run49_26 : Slice9R s49 49 49 26 0 1296 := (link9R u49_26_0 u49_26_1)
private theorem u49_27_0 : Slice9R s49 49 49 27 0 1296 := certify9R (by decide +kernel)
private theorem run49_27 : Slice9R s49 49 49 27 0 1296 := u49_27_0
private theorem u49_28_0 : Slice9R s49 49 49 28 0 1296 := certify9R (by decide +kernel)
private theorem run49_28 : Slice9R s49 49 49 28 0 1296 := u49_28_0
private theorem u49_29_0 : Slice9R s49 49 49 29 0 1296 := certify9R (by decide +kernel)
private theorem run49_29 : Slice9R s49 49 49 29 0 1296 := u49_29_0
private theorem u49_30_0 : Slice9R s49 49 49 30 0 1296 := certify9R (by decide +kernel)
private theorem run49_30 : Slice9R s49 49 49 30 0 1296 := u49_30_0
private theorem u49_31_0 : Slice9R s49 49 49 31 0 1296 := certify9R (by decide +kernel)
private theorem run49_31 : Slice9R s49 49 49 31 0 1296 := u49_31_0
private theorem u49_32_0 : Slice9R s49 49 49 32 0 1296 := certify9R (by decide +kernel)
private theorem run49_32 : Slice9R s49 49 49 32 0 1296 := u49_32_0
theorem full49 : Full9R s49 49 49 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run49_7
  by_cases e8 : q = 8
  · subst q; exact run49_8
  by_cases e9 : q = 9
  · subst q; exact run49_9
  by_cases e10 : q = 10
  · subst q; exact run49_10
  by_cases e11 : q = 11
  · subst q; exact run49_11
  by_cases e12 : q = 12
  · subst q; exact run49_12
  by_cases e13 : q = 13
  · subst q; exact run49_13
  by_cases e14 : q = 14
  · subst q; exact run49_14
  by_cases e15 : q = 15
  · subst q; exact run49_15
  by_cases e16 : q = 16
  · subst q; exact run49_16
  by_cases e17 : q = 17
  · subst q; exact run49_17
  by_cases e18 : q = 18
  · subst q; exact run49_18
  by_cases e19 : q = 19
  · subst q; exact run49_19
  by_cases e20 : q = 20
  · subst q; exact run49_20
  by_cases e21 : q = 21
  · subst q; exact run49_21
  by_cases e22 : q = 22
  · subst q; exact run49_22
  by_cases e23 : q = 23
  · subst q; exact run49_23
  by_cases e24 : q = 24
  · subst q; exact run49_24
  by_cases e25 : q = 25
  · subst q; exact run49_25
  by_cases e26 : q = 26
  · subst q; exact run49_26
  by_cases e27 : q = 27
  · subst q; exact run49_27
  by_cases e28 : q = 28
  · subst q; exact run49_28
  by_cases e29 : q = 29
  · subst q; exact run49_29
  by_cases e30 : q = 30
  · subst q; exact run49_30
  by_cases e31 : q = 31
  · subst q; exact run49_31
  by_cases e32 : q = 32
  · subst q; exact run49_32
  omega
end E612.Odd.Keel.Low
