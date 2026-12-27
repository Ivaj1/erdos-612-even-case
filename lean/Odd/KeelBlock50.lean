import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s50 : Stream := keelInput% 50 50 ".lake/keel/50-50.bin"
theorem grid50 : grid 50 = true := by decide +kernel
theorem page50 : pages s50 50 50 = true := by decide +kernel
theorem cap50 : SharpR s50 50 50 := by unfold SharpR; decide +kernel
private theorem u50_7_0 : Slice9R s50 50 50 7 0 1296 := certify9R (by decide +kernel)
private theorem run50_7 : Slice9R s50 50 50 7 0 1296 := u50_7_0
private theorem u50_8_0 : Slice9R s50 50 50 8 0 1296 := certify9R (by decide +kernel)
private theorem run50_8 : Slice9R s50 50 50 8 0 1296 := u50_8_0
private theorem u50_9_0 : Slice9R s50 50 50 9 0 64 := certify9R (by decide +kernel)
private theorem u50_9_1 : Slice9R s50 50 50 9 64 1296 := certify9R (by decide +kernel)
private theorem run50_9 : Slice9R s50 50 50 9 0 1296 := (link9R u50_9_0 u50_9_1)
private theorem u50_10_0 : Slice9R s50 50 50 10 0 25 := certify9R (by decide +kernel)
private theorem u50_10_1 : Slice9R s50 50 50 10 25 55 := certify9R (by decide +kernel)
private theorem u50_10_2 : Slice9R s50 50 50 10 55 61 := certify9R (by decide +kernel)
private theorem u50_10_3 : Slice9R s50 50 50 10 61 93 := certify9R (by decide +kernel)
private theorem u50_10_4 : Slice9R s50 50 50 10 93 128 := certify9R (by decide +kernel)
private theorem u50_10_5 : Slice9R s50 50 50 10 128 687 := certify9R (by decide +kernel)
private theorem u50_10_6 : Slice9R s50 50 50 10 687 1296 := certify9R (by decide +kernel)
private theorem run50_10 : Slice9R s50 50 50 10 0 1296 := (link9R (link9R u50_10_0 (link9R u50_10_1 u50_10_2)) (link9R (link9R u50_10_3 u50_10_4) (link9R u50_10_5 u50_10_6)))
private theorem u50_11_0 : Slice9R s50 50 50 11 0 20 := certify9R (by decide +kernel)
private theorem u50_11_1 : Slice9R s50 50 50 11 20 24 := certify9R (by decide +kernel)
private theorem u50_11_2 : Slice9R s50 50 50 11 24 52 := certify9R (by decide +kernel)
private theorem u50_11_3 : Slice9R s50 50 50 11 52 56 := certify9R (by decide +kernel)
private theorem u50_11_4 : Slice9R s50 50 50 11 56 60 := certify9R (by decide +kernel)
private theorem u50_11_5 : Slice9R s50 50 50 11 60 90 := certify9R (by decide +kernel)
private theorem u50_11_6 : Slice9R s50 50 50 11 90 122 := certify9R (by decide +kernel)
private theorem u50_11_7 : Slice9R s50 50 50 11 122 156 := certify9R (by decide +kernel)
private theorem u50_11_8 : Slice9R s50 50 50 11 156 508 := certify9R (by decide +kernel)
private theorem u50_11_9 : Slice9R s50 50 50 11 508 721 := certify9R (by decide +kernel)
private theorem u50_11_10 : Slice9R s50 50 50 11 721 1296 := certify9R (by decide +kernel)
private theorem run50_11 : Slice9R s50 50 50 11 0 1296 := (link9R (link9R (link9R u50_11_0 u50_11_1) (link9R u50_11_2 (link9R u50_11_3 u50_11_4))) (link9R (link9R u50_11_5 (link9R u50_11_6 u50_11_7)) (link9R u50_11_8 (link9R u50_11_9 u50_11_10))))
private theorem u50_12_0 : Slice9R s50 50 50 12 0 18 := certify9R (by decide +kernel)
private theorem u50_12_1 : Slice9R s50 50 50 12 18 22 := certify9R (by decide +kernel)
private theorem u50_12_2 : Slice9R s50 50 50 12 22 50 := certify9R (by decide +kernel)
private theorem u50_12_3 : Slice9R s50 50 50 12 50 54 := certify9R (by decide +kernel)
private theorem u50_12_4 : Slice9R s50 50 50 12 54 84 := certify9R (by decide +kernel)
private theorem u50_12_5 : Slice9R s50 50 50 12 84 88 := certify9R (by decide +kernel)
private theorem u50_12_6 : Slice9R s50 50 50 12 88 119 := certify9R (by decide +kernel)
private theorem u50_12_7 : Slice9R s50 50 50 12 119 123 := certify9R (by decide +kernel)
private theorem u50_12_8 : Slice9R s50 50 50 12 123 156 := certify9R (by decide +kernel)
private theorem u50_12_9 : Slice9R s50 50 50 12 156 365 := certify9R (by decide +kernel)
private theorem u50_12_10 : Slice9R s50 50 50 12 365 578 := certify9R (by decide +kernel)
private theorem u50_12_11 : Slice9R s50 50 50 12 578 1296 := certify9R (by decide +kernel)
private theorem run50_12 : Slice9R s50 50 50 12 0 1296 := (link9R (link9R (link9R u50_12_0 (link9R u50_12_1 u50_12_2)) (link9R u50_12_3 (link9R u50_12_4 u50_12_5))) (link9R (link9R u50_12_6 (link9R u50_12_7 u50_12_8)) (link9R u50_12_9 (link9R u50_12_10 u50_12_11))))
private theorem u50_13_0 : Slice9R s50 50 50 13 0 16 := certify9R (by decide +kernel)
private theorem u50_13_1 : Slice9R s50 50 50 13 16 19 := certify9R (by decide +kernel)
private theorem u50_13_2 : Slice9R s50 50 50 13 19 22 := certify9R (by decide +kernel)
private theorem u50_13_3 : Slice9R s50 50 50 13 22 50 := certify9R (by decide +kernel)
private theorem u50_13_4 : Slice9R s50 50 50 13 50 53 := certify9R (by decide +kernel)
private theorem u50_13_5 : Slice9R s50 50 50 13 53 83 := certify9R (by decide +kernel)
private theorem u50_13_6 : Slice9R s50 50 50 13 83 86 := certify9R (by decide +kernel)
private theorem u50_13_7 : Slice9R s50 50 50 13 86 118 := certify9R (by decide +kernel)
private theorem u50_13_8 : Slice9R s50 50 50 13 118 121 := certify9R (by decide +kernel)
private theorem u50_13_9 : Slice9R s50 50 50 13 121 188 := certify9R (by decide +kernel)
private theorem u50_13_10 : Slice9R s50 50 50 13 188 363 := certify9R (by decide +kernel)
private theorem u50_13_11 : Slice9R s50 50 50 13 363 542 := certify9R (by decide +kernel)
private theorem u50_13_12 : Slice9R s50 50 50 13 542 1296 := certify9R (by decide +kernel)
private theorem run50_13 : Slice9R s50 50 50 13 0 1296 := (link9R (link9R (link9R u50_13_0 (link9R u50_13_1 u50_13_2)) (link9R u50_13_3 (link9R u50_13_4 u50_13_5))) (link9R (link9R u50_13_6 (link9R u50_13_7 u50_13_8)) (link9R (link9R u50_13_9 u50_13_10) (link9R u50_13_11 u50_13_12))))
private theorem u50_14_0 : Slice9R s50 50 50 14 0 13 := certify9R (by decide +kernel)
private theorem u50_14_1 : Slice9R s50 50 50 14 13 16 := certify9R (by decide +kernel)
private theorem u50_14_2 : Slice9R s50 50 50 14 16 19 := certify9R (by decide +kernel)
private theorem u50_14_3 : Slice9R s50 50 50 14 19 46 := certify9R (by decide +kernel)
private theorem u50_14_4 : Slice9R s50 50 50 14 46 49 := certify9R (by decide +kernel)
private theorem u50_14_5 : Slice9R s50 50 50 14 49 52 := certify9R (by decide +kernel)
private theorem u50_14_6 : Slice9R s50 50 50 14 52 81 := certify9R (by decide +kernel)
private theorem u50_14_7 : Slice9R s50 50 50 14 81 84 := certify9R (by decide +kernel)
private theorem u50_14_8 : Slice9R s50 50 50 14 84 114 := certify9R (by decide +kernel)
private theorem u50_14_9 : Slice9R s50 50 50 14 114 119 := certify9R (by decide +kernel)
private theorem u50_14_10 : Slice9R s50 50 50 14 119 152 := certify9R (by decide +kernel)
private theorem u50_14_11 : Slice9R s50 50 50 14 152 187 := certify9R (by decide +kernel)
private theorem u50_14_12 : Slice9R s50 50 50 14 187 257 := certify9R (by decide +kernel)
private theorem u50_14_13 : Slice9R s50 50 50 14 257 362 := certify9R (by decide +kernel)
private theorem u50_14_14 : Slice9R s50 50 50 14 362 506 := certify9R (by decide +kernel)
private theorem u50_14_15 : Slice9R s50 50 50 14 506 1296 := certify9R (by decide +kernel)
private theorem run50_14 : Slice9R s50 50 50 14 0 1296 := (link9R (link9R (link9R (link9R u50_14_0 u50_14_1) (link9R u50_14_2 u50_14_3)) (link9R (link9R u50_14_4 u50_14_5) (link9R u50_14_6 u50_14_7))) (link9R (link9R (link9R u50_14_8 u50_14_9) (link9R u50_14_10 u50_14_11)) (link9R (link9R u50_14_12 u50_14_13) (link9R u50_14_14 u50_14_15))))
private theorem u50_15_0 : Slice9R s50 50 50 15 0 11 := certify9R (by decide +kernel)
private theorem u50_15_1 : Slice9R s50 50 50 15 11 14 := certify9R (by decide +kernel)
private theorem u50_15_2 : Slice9R s50 50 50 15 14 17 := certify9R (by decide +kernel)
private theorem u50_15_3 : Slice9R s50 50 50 15 17 44 := certify9R (by decide +kernel)
private theorem u50_15_4 : Slice9R s50 50 50 15 44 48 := certify9R (by decide +kernel)
private theorem u50_15_5 : Slice9R s50 50 50 15 48 51 := certify9R (by decide +kernel)
private theorem u50_15_6 : Slice9R s50 50 50 15 51 81 := certify9R (by decide +kernel)
private theorem u50_15_7 : Slice9R s50 50 50 15 81 84 := certify9R (by decide +kernel)
private theorem u50_15_8 : Slice9R s50 50 50 15 84 115 := certify9R (by decide +kernel)
private theorem u50_15_9 : Slice9R s50 50 50 15 115 119 := certify9R (by decide +kernel)
private theorem u50_15_10 : Slice9R s50 50 50 15 119 152 := certify9R (by decide +kernel)
private theorem u50_15_11 : Slice9R s50 50 50 15 152 187 := certify9R (by decide +kernel)
private theorem u50_15_12 : Slice9R s50 50 50 15 187 257 := certify9R (by decide +kernel)
private theorem u50_15_13 : Slice9R s50 50 50 15 257 363 := certify9R (by decide +kernel)
private theorem u50_15_14 : Slice9R s50 50 50 15 363 1296 := certify9R (by decide +kernel)
private theorem run50_15 : Slice9R s50 50 50 15 0 1296 := (link9R (link9R (link9R u50_15_0 (link9R u50_15_1 u50_15_2)) (link9R (link9R u50_15_3 u50_15_4) (link9R u50_15_5 u50_15_6))) (link9R (link9R (link9R u50_15_7 u50_15_8) (link9R u50_15_9 u50_15_10)) (link9R (link9R u50_15_11 u50_15_12) (link9R u50_15_13 u50_15_14))))
private theorem u50_16_0 : Slice9R s50 50 50 16 0 10 := certify9R (by decide +kernel)
private theorem u50_16_1 : Slice9R s50 50 50 16 10 13 := certify9R (by decide +kernel)
private theorem u50_16_2 : Slice9R s50 50 50 16 13 16 := certify9R (by decide +kernel)
private theorem u50_16_3 : Slice9R s50 50 50 16 16 45 := certify9R (by decide +kernel)
private theorem u50_16_4 : Slice9R s50 50 50 16 45 48 := certify9R (by decide +kernel)
private theorem u50_16_5 : Slice9R s50 50 50 16 48 79 := certify9R (by decide +kernel)
private theorem u50_16_6 : Slice9R s50 50 50 16 79 83 := certify9R (by decide +kernel)
private theorem u50_16_7 : Slice9R s50 50 50 16 83 114 := certify9R (by decide +kernel)
private theorem u50_16_8 : Slice9R s50 50 50 16 114 118 := certify9R (by decide +kernel)
private theorem u50_16_9 : Slice9R s50 50 50 16 118 151 := certify9R (by decide +kernel)
private theorem u50_16_10 : Slice9R s50 50 50 16 151 186 := certify9R (by decide +kernel)
private theorem u50_16_11 : Slice9R s50 50 50 16 186 289 := certify9R (by decide +kernel)
private theorem u50_16_12 : Slice9R s50 50 50 16 289 398 := certify9R (by decide +kernel)
private theorem u50_16_13 : Slice9R s50 50 50 16 398 1296 := certify9R (by decide +kernel)
private theorem run50_16 : Slice9R s50 50 50 16 0 1296 := (link9R (link9R (link9R u50_16_0 (link9R u50_16_1 u50_16_2)) (link9R (link9R u50_16_3 u50_16_4) (link9R u50_16_5 u50_16_6))) (link9R (link9R u50_16_7 (link9R u50_16_8 u50_16_9)) (link9R (link9R u50_16_10 u50_16_11) (link9R u50_16_12 u50_16_13))))
private theorem u50_17_0 : Slice9R s50 50 50 17 0 10 := certify9R (by decide +kernel)
private theorem u50_17_1 : Slice9R s50 50 50 17 10 13 := certify9R (by decide +kernel)
private theorem u50_17_2 : Slice9R s50 50 50 17 13 42 := certify9R (by decide +kernel)
private theorem u50_17_3 : Slice9R s50 50 50 17 42 46 := certify9R (by decide +kernel)
private theorem u50_17_4 : Slice9R s50 50 50 17 46 49 := certify9R (by decide +kernel)
private theorem u50_17_5 : Slice9R s50 50 50 17 49 80 := certify9R (by decide +kernel)
private theorem u50_17_6 : Slice9R s50 50 50 17 80 83 := certify9R (by decide +kernel)
private theorem u50_17_7 : Slice9R s50 50 50 17 83 115 := certify9R (by decide +kernel)
private theorem u50_17_8 : Slice9R s50 50 50 17 115 149 := certify9R (by decide +kernel)
private theorem u50_17_9 : Slice9R s50 50 50 17 149 185 := certify9R (by decide +kernel)
private theorem u50_17_10 : Slice9R s50 50 50 17 185 290 := certify9R (by decide +kernel)
private theorem u50_17_11 : Slice9R s50 50 50 17 290 1296 := certify9R (by decide +kernel)
private theorem run50_17 : Slice9R s50 50 50 17 0 1296 := (link9R (link9R (link9R u50_17_0 (link9R u50_17_1 u50_17_2)) (link9R u50_17_3 (link9R u50_17_4 u50_17_5))) (link9R (link9R u50_17_6 (link9R u50_17_7 u50_17_8)) (link9R u50_17_9 (link9R u50_17_10 u50_17_11))))
private theorem u50_18_0 : Slice9R s50 50 50 18 0 9 := certify9R (by decide +kernel)
private theorem u50_18_1 : Slice9R s50 50 50 18 9 12 := certify9R (by decide +kernel)
private theorem u50_18_2 : Slice9R s50 50 50 18 12 42 := certify9R (by decide +kernel)
private theorem u50_18_3 : Slice9R s50 50 50 18 42 46 := certify9R (by decide +kernel)
private theorem u50_18_4 : Slice9R s50 50 50 18 46 74 := certify9R (by decide +kernel)
private theorem u50_18_5 : Slice9R s50 50 50 18 74 81 := certify9R (by decide +kernel)
private theorem u50_18_6 : Slice9R s50 50 50 18 81 114 := certify9R (by decide +kernel)
private theorem u50_18_7 : Slice9R s50 50 50 18 114 149 := certify9R (by decide +kernel)
private theorem u50_18_8 : Slice9R s50 50 50 18 149 220 := certify9R (by decide +kernel)
private theorem u50_18_9 : Slice9R s50 50 50 18 220 396 := certify9R (by decide +kernel)
private theorem u50_18_10 : Slice9R s50 50 50 18 396 1296 := certify9R (by decide +kernel)
private theorem run50_18 : Slice9R s50 50 50 18 0 1296 := (link9R (link9R (link9R u50_18_0 u50_18_1) (link9R u50_18_2 (link9R u50_18_3 u50_18_4))) (link9R (link9R u50_18_5 (link9R u50_18_6 u50_18_7)) (link9R u50_18_8 (link9R u50_18_9 u50_18_10))))
private theorem u50_19_0 : Slice9R s50 50 50 19 0 9 := certify9R (by decide +kernel)
private theorem u50_19_1 : Slice9R s50 50 50 19 9 12 := certify9R (by decide +kernel)
private theorem u50_19_2 : Slice9R s50 50 50 19 12 43 := certify9R (by decide +kernel)
private theorem u50_19_3 : Slice9R s50 50 50 19 43 46 := certify9R (by decide +kernel)
private theorem u50_19_4 : Slice9R s50 50 50 19 46 77 := certify9R (by decide +kernel)
private theorem u50_19_5 : Slice9R s50 50 50 19 77 81 := certify9R (by decide +kernel)
private theorem u50_19_6 : Slice9R s50 50 50 19 81 115 := certify9R (by decide +kernel)
private theorem u50_19_7 : Slice9R s50 50 50 19 115 184 := certify9R (by decide +kernel)
private theorem u50_19_8 : Slice9R s50 50 50 19 184 326 := certify9R (by decide +kernel)
private theorem u50_19_9 : Slice9R s50 50 50 19 326 1296 := certify9R (by decide +kernel)
private theorem run50_19 : Slice9R s50 50 50 19 0 1296 := (link9R (link9R (link9R u50_19_0 u50_19_1) (link9R u50_19_2 (link9R u50_19_3 u50_19_4))) (link9R (link9R u50_19_5 u50_19_6) (link9R u50_19_7 (link9R u50_19_8 u50_19_9))))
private theorem u50_20_0 : Slice9R s50 50 50 20 0 9 := certify9R (by decide +kernel)
private theorem u50_20_1 : Slice9R s50 50 50 20 9 39 := certify9R (by decide +kernel)
private theorem u50_20_2 : Slice9R s50 50 50 20 39 45 := certify9R (by decide +kernel)
private theorem u50_20_3 : Slice9R s50 50 50 20 45 77 := certify9R (by decide +kernel)
private theorem u50_20_4 : Slice9R s50 50 50 20 77 111 := certify9R (by decide +kernel)
private theorem u50_20_5 : Slice9R s50 50 50 20 111 182 := certify9R (by decide +kernel)
private theorem u50_20_6 : Slice9R s50 50 50 20 182 361 := certify9R (by decide +kernel)
private theorem u50_20_7 : Slice9R s50 50 50 20 361 1296 := certify9R (by decide +kernel)
private theorem run50_20 : Slice9R s50 50 50 20 0 1296 := (link9R (link9R (link9R u50_20_0 u50_20_1) (link9R u50_20_2 u50_20_3)) (link9R (link9R u50_20_4 u50_20_5) (link9R u50_20_6 u50_20_7)))
private theorem u50_21_0 : Slice9R s50 50 50 21 0 8 := certify9R (by decide +kernel)
private theorem u50_21_1 : Slice9R s50 50 50 21 8 11 := certify9R (by decide +kernel)
private theorem u50_21_2 : Slice9R s50 50 50 21 11 43 := certify9R (by decide +kernel)
private theorem u50_21_3 : Slice9R s50 50 50 21 43 75 := certify9R (by decide +kernel)
private theorem u50_21_4 : Slice9R s50 50 50 21 75 111 := certify9R (by decide +kernel)
private theorem u50_21_5 : Slice9R s50 50 50 21 111 218 := certify9R (by decide +kernel)
private theorem u50_21_6 : Slice9R s50 50 50 21 218 1296 := certify9R (by decide +kernel)
private theorem run50_21 : Slice9R s50 50 50 21 0 1296 := (link9R (link9R u50_21_0 (link9R u50_21_1 u50_21_2)) (link9R (link9R u50_21_3 u50_21_4) (link9R u50_21_5 u50_21_6)))
private theorem u50_22_0 : Slice9R s50 50 50 22 0 8 := certify9R (by decide +kernel)
private theorem u50_22_1 : Slice9R s50 50 50 22 8 39 := certify9R (by decide +kernel)
private theorem u50_22_2 : Slice9R s50 50 50 22 39 44 := certify9R (by decide +kernel)
private theorem u50_22_3 : Slice9R s50 50 50 22 44 108 := certify9R (by decide +kernel)
private theorem u50_22_4 : Slice9R s50 50 50 22 108 253 := certify9R (by decide +kernel)
private theorem u50_22_5 : Slice9R s50 50 50 22 253 1296 := certify9R (by decide +kernel)
private theorem run50_22 : Slice9R s50 50 50 22 0 1296 := (link9R (link9R u50_22_0 (link9R u50_22_1 u50_22_2)) (link9R u50_22_3 (link9R u50_22_4 u50_22_5)))
private theorem u50_23_0 : Slice9R s50 50 50 23 0 8 := certify9R (by decide +kernel)
private theorem u50_23_1 : Slice9R s50 50 50 23 8 41 := certify9R (by decide +kernel)
private theorem u50_23_2 : Slice9R s50 50 50 23 41 77 := certify9R (by decide +kernel)
private theorem u50_23_3 : Slice9R s50 50 50 23 77 1296 := certify9R (by decide +kernel)
private theorem run50_23 : Slice9R s50 50 50 23 0 1296 := (link9R (link9R u50_23_0 u50_23_1) (link9R u50_23_2 u50_23_3))
private theorem u50_24_0 : Slice9R s50 50 50 24 0 8 := certify9R (by decide +kernel)
private theorem u50_24_1 : Slice9R s50 50 50 24 8 72 := certify9R (by decide +kernel)
private theorem u50_24_2 : Slice9R s50 50 50 24 72 1296 := certify9R (by decide +kernel)
private theorem run50_24 : Slice9R s50 50 50 24 0 1296 := (link9R u50_24_0 (link9R u50_24_1 u50_24_2))
private theorem u50_25_0 : Slice9R s50 50 50 25 0 38 := certify9R (by decide +kernel)
private theorem u50_25_1 : Slice9R s50 50 50 25 38 216 := certify9R (by decide +kernel)
private theorem u50_25_2 : Slice9R s50 50 50 25 216 1296 := certify9R (by decide +kernel)
private theorem run50_25 : Slice9R s50 50 50 25 0 1296 := (link9R u50_25_0 (link9R u50_25_1 u50_25_2))
private theorem u50_26_0 : Slice9R s50 50 50 26 0 40 := certify9R (by decide +kernel)
private theorem u50_26_1 : Slice9R s50 50 50 26 40 1296 := certify9R (by decide +kernel)
private theorem run50_26 : Slice9R s50 50 50 26 0 1296 := (link9R u50_26_0 u50_26_1)
private theorem u50_27_0 : Slice9R s50 50 50 27 0 1296 := certify9R (by decide +kernel)
private theorem run50_27 : Slice9R s50 50 50 27 0 1296 := u50_27_0
private theorem u50_28_0 : Slice9R s50 50 50 28 0 1296 := certify9R (by decide +kernel)
private theorem run50_28 : Slice9R s50 50 50 28 0 1296 := u50_28_0
private theorem u50_29_0 : Slice9R s50 50 50 29 0 1296 := certify9R (by decide +kernel)
private theorem run50_29 : Slice9R s50 50 50 29 0 1296 := u50_29_0
private theorem u50_30_0 : Slice9R s50 50 50 30 0 1296 := certify9R (by decide +kernel)
private theorem run50_30 : Slice9R s50 50 50 30 0 1296 := u50_30_0
private theorem u50_31_0 : Slice9R s50 50 50 31 0 1296 := certify9R (by decide +kernel)
private theorem run50_31 : Slice9R s50 50 50 31 0 1296 := u50_31_0
private theorem u50_32_0 : Slice9R s50 50 50 32 0 1296 := certify9R (by decide +kernel)
private theorem run50_32 : Slice9R s50 50 50 32 0 1296 := u50_32_0
theorem full50 : Full9R s50 50 50 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run50_7
  by_cases e8 : q = 8
  · subst q; exact run50_8
  by_cases e9 : q = 9
  · subst q; exact run50_9
  by_cases e10 : q = 10
  · subst q; exact run50_10
  by_cases e11 : q = 11
  · subst q; exact run50_11
  by_cases e12 : q = 12
  · subst q; exact run50_12
  by_cases e13 : q = 13
  · subst q; exact run50_13
  by_cases e14 : q = 14
  · subst q; exact run50_14
  by_cases e15 : q = 15
  · subst q; exact run50_15
  by_cases e16 : q = 16
  · subst q; exact run50_16
  by_cases e17 : q = 17
  · subst q; exact run50_17
  by_cases e18 : q = 18
  · subst q; exact run50_18
  by_cases e19 : q = 19
  · subst q; exact run50_19
  by_cases e20 : q = 20
  · subst q; exact run50_20
  by_cases e21 : q = 21
  · subst q; exact run50_21
  by_cases e22 : q = 22
  · subst q; exact run50_22
  by_cases e23 : q = 23
  · subst q; exact run50_23
  by_cases e24 : q = 24
  · subst q; exact run50_24
  by_cases e25 : q = 25
  · subst q; exact run50_25
  by_cases e26 : q = 26
  · subst q; exact run50_26
  by_cases e27 : q = 27
  · subst q; exact run50_27
  by_cases e28 : q = 28
  · subst q; exact run50_28
  by_cases e29 : q = 29
  · subst q; exact run50_29
  by_cases e30 : q = 30
  · subst q; exact run50_30
  by_cases e31 : q = 31
  · subst q; exact run50_31
  by_cases e32 : q = 32
  · subst q; exact run50_32
  omega
end E612.Odd.Keel.Low
