import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s51 : Stream := keelInput% 51 51 ".lake/keel/51-51.bin"
theorem grid51 : grid 51 = true := by decide +kernel
theorem page51 : pages s51 51 51 = true := by decide +kernel
theorem cap51 : SharpR s51 51 51 := by unfold SharpR; decide +kernel
private theorem u51_7_0 : Slice9R s51 51 51 7 0 1296 := certify9R (by decide +kernel)
private theorem run51_7 : Slice9R s51 51 51 7 0 1296 := u51_7_0
private theorem u51_8_0 : Slice9R s51 51 51 8 0 1296 := certify9R (by decide +kernel)
private theorem run51_8 : Slice9R s51 51 51 8 0 1296 := u51_8_0
private theorem u51_9_0 : Slice9R s51 51 51 9 0 64 := certify9R (by decide +kernel)
private theorem u51_9_1 : Slice9R s51 51 51 9 64 1296 := certify9R (by decide +kernel)
private theorem run51_9 : Slice9R s51 51 51 9 0 1296 := (link9R u51_9_0 u51_9_1)
private theorem u51_10_0 : Slice9R s51 51 51 10 0 25 := certify9R (by decide +kernel)
private theorem u51_10_1 : Slice9R s51 51 51 10 25 55 := certify9R (by decide +kernel)
private theorem u51_10_2 : Slice9R s51 51 51 10 55 61 := certify9R (by decide +kernel)
private theorem u51_10_3 : Slice9R s51 51 51 10 61 93 := certify9R (by decide +kernel)
private theorem u51_10_4 : Slice9R s51 51 51 10 93 128 := certify9R (by decide +kernel)
private theorem u51_10_5 : Slice9R s51 51 51 10 128 687 := certify9R (by decide +kernel)
private theorem u51_10_6 : Slice9R s51 51 51 10 687 1296 := certify9R (by decide +kernel)
private theorem run51_10 : Slice9R s51 51 51 10 0 1296 := (link9R (link9R u51_10_0 (link9R u51_10_1 u51_10_2)) (link9R (link9R u51_10_3 u51_10_4) (link9R u51_10_5 u51_10_6)))
private theorem u51_11_0 : Slice9R s51 51 51 11 0 20 := certify9R (by decide +kernel)
private theorem u51_11_1 : Slice9R s51 51 51 11 20 24 := certify9R (by decide +kernel)
private theorem u51_11_2 : Slice9R s51 51 51 11 24 51 := certify9R (by decide +kernel)
private theorem u51_11_3 : Slice9R s51 51 51 11 51 56 := certify9R (by decide +kernel)
private theorem u51_11_4 : Slice9R s51 51 51 11 56 60 := certify9R (by decide +kernel)
private theorem u51_11_5 : Slice9R s51 51 51 11 60 90 := certify9R (by decide +kernel)
private theorem u51_11_6 : Slice9R s51 51 51 11 90 122 := certify9R (by decide +kernel)
private theorem u51_11_7 : Slice9R s51 51 51 11 122 156 := certify9R (by decide +kernel)
private theorem u51_11_8 : Slice9R s51 51 51 11 156 508 := certify9R (by decide +kernel)
private theorem u51_11_9 : Slice9R s51 51 51 11 508 721 := certify9R (by decide +kernel)
private theorem u51_11_10 : Slice9R s51 51 51 11 721 1296 := certify9R (by decide +kernel)
private theorem run51_11 : Slice9R s51 51 51 11 0 1296 := (link9R (link9R (link9R u51_11_0 u51_11_1) (link9R u51_11_2 (link9R u51_11_3 u51_11_4))) (link9R (link9R u51_11_5 (link9R u51_11_6 u51_11_7)) (link9R u51_11_8 (link9R u51_11_9 u51_11_10))))
private theorem u51_12_0 : Slice9R s51 51 51 12 0 18 := certify9R (by decide +kernel)
private theorem u51_12_1 : Slice9R s51 51 51 12 18 21 := certify9R (by decide +kernel)
private theorem u51_12_2 : Slice9R s51 51 51 12 21 24 := certify9R (by decide +kernel)
private theorem u51_12_3 : Slice9R s51 51 51 12 24 52 := certify9R (by decide +kernel)
private theorem u51_12_4 : Slice9R s51 51 51 12 52 55 := certify9R (by decide +kernel)
private theorem u51_12_5 : Slice9R s51 51 51 12 55 85 := certify9R (by decide +kernel)
private theorem u51_12_6 : Slice9R s51 51 51 12 85 89 := certify9R (by decide +kernel)
private theorem u51_12_7 : Slice9R s51 51 51 12 89 120 := certify9R (by decide +kernel)
private theorem u51_12_8 : Slice9R s51 51 51 12 120 124 := certify9R (by decide +kernel)
private theorem u51_12_9 : Slice9R s51 51 51 12 124 157 := certify9R (by decide +kernel)
private theorem u51_12_10 : Slice9R s51 51 51 12 157 469 := certify9R (by decide +kernel)
private theorem u51_12_11 : Slice9R s51 51 51 12 469 614 := certify9R (by decide +kernel)
private theorem u51_12_12 : Slice9R s51 51 51 12 614 1296 := certify9R (by decide +kernel)
private theorem run51_12 : Slice9R s51 51 51 12 0 1296 := (link9R (link9R (link9R u51_12_0 (link9R u51_12_1 u51_12_2)) (link9R u51_12_3 (link9R u51_12_4 u51_12_5))) (link9R (link9R u51_12_6 (link9R u51_12_7 u51_12_8)) (link9R (link9R u51_12_9 u51_12_10) (link9R u51_12_11 u51_12_12))))
private theorem u51_13_0 : Slice9R s51 51 51 13 0 16 := certify9R (by decide +kernel)
private theorem u51_13_1 : Slice9R s51 51 51 13 16 19 := certify9R (by decide +kernel)
private theorem u51_13_2 : Slice9R s51 51 51 13 19 22 := certify9R (by decide +kernel)
private theorem u51_13_3 : Slice9R s51 51 51 13 22 50 := certify9R (by decide +kernel)
private theorem u51_13_4 : Slice9R s51 51 51 13 50 53 := certify9R (by decide +kernel)
private theorem u51_13_5 : Slice9R s51 51 51 13 53 83 := certify9R (by decide +kernel)
private theorem u51_13_6 : Slice9R s51 51 51 13 83 86 := certify9R (by decide +kernel)
private theorem u51_13_7 : Slice9R s51 51 51 13 86 118 := certify9R (by decide +kernel)
private theorem u51_13_8 : Slice9R s51 51 51 13 118 121 := certify9R (by decide +kernel)
private theorem u51_13_9 : Slice9R s51 51 51 13 121 188 := certify9R (by decide +kernel)
private theorem u51_13_10 : Slice9R s51 51 51 13 188 363 := certify9R (by decide +kernel)
private theorem u51_13_11 : Slice9R s51 51 51 13 363 542 := certify9R (by decide +kernel)
private theorem u51_13_12 : Slice9R s51 51 51 13 542 1296 := certify9R (by decide +kernel)
private theorem run51_13 : Slice9R s51 51 51 13 0 1296 := (link9R (link9R (link9R u51_13_0 (link9R u51_13_1 u51_13_2)) (link9R u51_13_3 (link9R u51_13_4 u51_13_5))) (link9R (link9R u51_13_6 (link9R u51_13_7 u51_13_8)) (link9R (link9R u51_13_9 u51_13_10) (link9R u51_13_11 u51_13_12))))
private theorem u51_14_0 : Slice9R s51 51 51 14 0 13 := certify9R (by decide +kernel)
private theorem u51_14_1 : Slice9R s51 51 51 14 13 16 := certify9R (by decide +kernel)
private theorem u51_14_2 : Slice9R s51 51 51 14 16 19 := certify9R (by decide +kernel)
private theorem u51_14_3 : Slice9R s51 51 51 14 19 46 := certify9R (by decide +kernel)
private theorem u51_14_4 : Slice9R s51 51 51 14 46 49 := certify9R (by decide +kernel)
private theorem u51_14_5 : Slice9R s51 51 51 14 49 52 := certify9R (by decide +kernel)
private theorem u51_14_6 : Slice9R s51 51 51 14 52 81 := certify9R (by decide +kernel)
private theorem u51_14_7 : Slice9R s51 51 51 14 81 84 := certify9R (by decide +kernel)
private theorem u51_14_8 : Slice9R s51 51 51 14 84 113 := certify9R (by decide +kernel)
private theorem u51_14_9 : Slice9R s51 51 51 14 113 119 := certify9R (by decide +kernel)
private theorem u51_14_10 : Slice9R s51 51 51 14 119 152 := certify9R (by decide +kernel)
private theorem u51_14_11 : Slice9R s51 51 51 14 152 187 := certify9R (by decide +kernel)
private theorem u51_14_12 : Slice9R s51 51 51 14 187 257 := certify9R (by decide +kernel)
private theorem u51_14_13 : Slice9R s51 51 51 14 257 362 := certify9R (by decide +kernel)
private theorem u51_14_14 : Slice9R s51 51 51 14 362 506 := certify9R (by decide +kernel)
private theorem u51_14_15 : Slice9R s51 51 51 14 506 1296 := certify9R (by decide +kernel)
private theorem run51_14 : Slice9R s51 51 51 14 0 1296 := (link9R (link9R (link9R (link9R u51_14_0 u51_14_1) (link9R u51_14_2 u51_14_3)) (link9R (link9R u51_14_4 u51_14_5) (link9R u51_14_6 u51_14_7))) (link9R (link9R (link9R u51_14_8 u51_14_9) (link9R u51_14_10 u51_14_11)) (link9R (link9R u51_14_12 u51_14_13) (link9R u51_14_14 u51_14_15))))
private theorem u51_15_0 : Slice9R s51 51 51 15 0 11 := certify9R (by decide +kernel)
private theorem u51_15_1 : Slice9R s51 51 51 15 11 14 := certify9R (by decide +kernel)
private theorem u51_15_2 : Slice9R s51 51 51 15 14 17 := certify9R (by decide +kernel)
private theorem u51_15_3 : Slice9R s51 51 51 15 17 44 := certify9R (by decide +kernel)
private theorem u51_15_4 : Slice9R s51 51 51 15 44 48 := certify9R (by decide +kernel)
private theorem u51_15_5 : Slice9R s51 51 51 15 48 51 := certify9R (by decide +kernel)
private theorem u51_15_6 : Slice9R s51 51 51 15 51 81 := certify9R (by decide +kernel)
private theorem u51_15_7 : Slice9R s51 51 51 15 81 84 := certify9R (by decide +kernel)
private theorem u51_15_8 : Slice9R s51 51 51 15 84 115 := certify9R (by decide +kernel)
private theorem u51_15_9 : Slice9R s51 51 51 15 115 119 := certify9R (by decide +kernel)
private theorem u51_15_10 : Slice9R s51 51 51 15 119 152 := certify9R (by decide +kernel)
private theorem u51_15_11 : Slice9R s51 51 51 15 152 187 := certify9R (by decide +kernel)
private theorem u51_15_12 : Slice9R s51 51 51 15 187 257 := certify9R (by decide +kernel)
private theorem u51_15_13 : Slice9R s51 51 51 15 257 363 := certify9R (by decide +kernel)
private theorem u51_15_14 : Slice9R s51 51 51 15 363 1296 := certify9R (by decide +kernel)
private theorem run51_15 : Slice9R s51 51 51 15 0 1296 := (link9R (link9R (link9R u51_15_0 (link9R u51_15_1 u51_15_2)) (link9R (link9R u51_15_3 u51_15_4) (link9R u51_15_5 u51_15_6))) (link9R (link9R (link9R u51_15_7 u51_15_8) (link9R u51_15_9 u51_15_10)) (link9R (link9R u51_15_11 u51_15_12) (link9R u51_15_13 u51_15_14))))
private theorem u51_16_0 : Slice9R s51 51 51 16 0 10 := certify9R (by decide +kernel)
private theorem u51_16_1 : Slice9R s51 51 51 16 10 13 := certify9R (by decide +kernel)
private theorem u51_16_2 : Slice9R s51 51 51 16 13 16 := certify9R (by decide +kernel)
private theorem u51_16_3 : Slice9R s51 51 51 16 16 45 := certify9R (by decide +kernel)
private theorem u51_16_4 : Slice9R s51 51 51 16 45 48 := certify9R (by decide +kernel)
private theorem u51_16_5 : Slice9R s51 51 51 16 48 78 := certify9R (by decide +kernel)
private theorem u51_16_6 : Slice9R s51 51 51 16 78 82 := certify9R (by decide +kernel)
private theorem u51_16_7 : Slice9R s51 51 51 16 82 111 := certify9R (by decide +kernel)
private theorem u51_16_8 : Slice9R s51 51 51 16 111 117 := certify9R (by decide +kernel)
private theorem u51_16_9 : Slice9R s51 51 51 16 117 150 := certify9R (by decide +kernel)
private theorem u51_16_10 : Slice9R s51 51 51 16 150 185 := certify9R (by decide +kernel)
private theorem u51_16_11 : Slice9R s51 51 51 16 185 255 := certify9R (by decide +kernel)
private theorem u51_16_12 : Slice9R s51 51 51 16 255 362 := certify9R (by decide +kernel)
private theorem u51_16_13 : Slice9R s51 51 51 16 362 1296 := certify9R (by decide +kernel)
private theorem run51_16 : Slice9R s51 51 51 16 0 1296 := (link9R (link9R (link9R u51_16_0 (link9R u51_16_1 u51_16_2)) (link9R (link9R u51_16_3 u51_16_4) (link9R u51_16_5 u51_16_6))) (link9R (link9R u51_16_7 (link9R u51_16_8 u51_16_9)) (link9R (link9R u51_16_10 u51_16_11) (link9R u51_16_12 u51_16_13))))
private theorem u51_17_0 : Slice9R s51 51 51 17 0 10 := certify9R (by decide +kernel)
private theorem u51_17_1 : Slice9R s51 51 51 17 10 13 := certify9R (by decide +kernel)
private theorem u51_17_2 : Slice9R s51 51 51 17 13 42 := certify9R (by decide +kernel)
private theorem u51_17_3 : Slice9R s51 51 51 17 42 46 := certify9R (by decide +kernel)
private theorem u51_17_4 : Slice9R s51 51 51 17 46 49 := certify9R (by decide +kernel)
private theorem u51_17_5 : Slice9R s51 51 51 17 49 80 := certify9R (by decide +kernel)
private theorem u51_17_6 : Slice9R s51 51 51 17 80 83 := certify9R (by decide +kernel)
private theorem u51_17_7 : Slice9R s51 51 51 17 83 115 := certify9R (by decide +kernel)
private theorem u51_17_8 : Slice9R s51 51 51 17 115 148 := certify9R (by decide +kernel)
private theorem u51_17_9 : Slice9R s51 51 51 17 148 185 := certify9R (by decide +kernel)
private theorem u51_17_10 : Slice9R s51 51 51 17 185 290 := certify9R (by decide +kernel)
private theorem u51_17_11 : Slice9R s51 51 51 17 290 504 := certify9R (by decide +kernel)
private theorem u51_17_12 : Slice9R s51 51 51 17 504 1296 := certify9R (by decide +kernel)
private theorem run51_17 : Slice9R s51 51 51 17 0 1296 := (link9R (link9R (link9R u51_17_0 (link9R u51_17_1 u51_17_2)) (link9R u51_17_3 (link9R u51_17_4 u51_17_5))) (link9R (link9R u51_17_6 (link9R u51_17_7 u51_17_8)) (link9R (link9R u51_17_9 u51_17_10) (link9R u51_17_11 u51_17_12))))
private theorem u51_18_0 : Slice9R s51 51 51 18 0 9 := certify9R (by decide +kernel)
private theorem u51_18_1 : Slice9R s51 51 51 18 9 12 := certify9R (by decide +kernel)
private theorem u51_18_2 : Slice9R s51 51 51 18 12 42 := certify9R (by decide +kernel)
private theorem u51_18_3 : Slice9R s51 51 51 18 42 46 := certify9R (by decide +kernel)
private theorem u51_18_4 : Slice9R s51 51 51 18 46 74 := certify9R (by decide +kernel)
private theorem u51_18_5 : Slice9R s51 51 51 18 74 81 := certify9R (by decide +kernel)
private theorem u51_18_6 : Slice9R s51 51 51 18 81 113 := certify9R (by decide +kernel)
private theorem u51_18_7 : Slice9R s51 51 51 18 113 147 := certify9R (by decide +kernel)
private theorem u51_18_8 : Slice9R s51 51 51 18 147 218 := certify9R (by decide +kernel)
private theorem u51_18_9 : Slice9R s51 51 51 18 218 326 := certify9R (by decide +kernel)
private theorem u51_18_10 : Slice9R s51 51 51 18 326 1296 := certify9R (by decide +kernel)
private theorem run51_18 : Slice9R s51 51 51 18 0 1296 := (link9R (link9R (link9R u51_18_0 u51_18_1) (link9R u51_18_2 (link9R u51_18_3 u51_18_4))) (link9R (link9R u51_18_5 (link9R u51_18_6 u51_18_7)) (link9R u51_18_8 (link9R u51_18_9 u51_18_10))))
private theorem u51_19_0 : Slice9R s51 51 51 19 0 9 := certify9R (by decide +kernel)
private theorem u51_19_1 : Slice9R s51 51 51 19 9 12 := certify9R (by decide +kernel)
private theorem u51_19_2 : Slice9R s51 51 51 19 12 43 := certify9R (by decide +kernel)
private theorem u51_19_3 : Slice9R s51 51 51 19 43 46 := certify9R (by decide +kernel)
private theorem u51_19_4 : Slice9R s51 51 51 19 46 77 := certify9R (by decide +kernel)
private theorem u51_19_5 : Slice9R s51 51 51 19 77 81 := certify9R (by decide +kernel)
private theorem u51_19_6 : Slice9R s51 51 51 19 81 115 := certify9R (by decide +kernel)
private theorem u51_19_7 : Slice9R s51 51 51 19 115 184 := certify9R (by decide +kernel)
private theorem u51_19_8 : Slice9R s51 51 51 19 184 326 := certify9R (by decide +kernel)
private theorem u51_19_9 : Slice9R s51 51 51 19 326 1296 := certify9R (by decide +kernel)
private theorem run51_19 : Slice9R s51 51 51 19 0 1296 := (link9R (link9R (link9R u51_19_0 u51_19_1) (link9R u51_19_2 (link9R u51_19_3 u51_19_4))) (link9R (link9R u51_19_5 u51_19_6) (link9R u51_19_7 (link9R u51_19_8 u51_19_9))))
private theorem u51_20_0 : Slice9R s51 51 51 20 0 8 := certify9R (by decide +kernel)
private theorem u51_20_1 : Slice9R s51 51 51 20 8 11 := certify9R (by decide +kernel)
private theorem u51_20_2 : Slice9R s51 51 51 20 11 43 := certify9R (by decide +kernel)
private theorem u51_20_3 : Slice9R s51 51 51 20 43 46 := certify9R (by decide +kernel)
private theorem u51_20_4 : Slice9R s51 51 51 20 46 79 := certify9R (by decide +kernel)
private theorem u51_20_5 : Slice9R s51 51 51 20 79 113 := certify9R (by decide +kernel)
private theorem u51_20_6 : Slice9R s51 51 51 20 113 216 := certify9R (by decide +kernel)
private theorem u51_20_7 : Slice9R s51 51 51 20 216 1296 := certify9R (by decide +kernel)
private theorem run51_20 : Slice9R s51 51 51 20 0 1296 := (link9R (link9R (link9R u51_20_0 u51_20_1) (link9R u51_20_2 u51_20_3)) (link9R (link9R u51_20_4 u51_20_5) (link9R u51_20_6 u51_20_7)))
private theorem u51_21_0 : Slice9R s51 51 51 21 0 8 := certify9R (by decide +kernel)
private theorem u51_21_1 : Slice9R s51 51 51 21 8 11 := certify9R (by decide +kernel)
private theorem u51_21_2 : Slice9R s51 51 51 21 11 43 := certify9R (by decide +kernel)
private theorem u51_21_3 : Slice9R s51 51 51 21 43 75 := certify9R (by decide +kernel)
private theorem u51_21_4 : Slice9R s51 51 51 21 75 111 := certify9R (by decide +kernel)
private theorem u51_21_5 : Slice9R s51 51 51 21 111 218 := certify9R (by decide +kernel)
private theorem u51_21_6 : Slice9R s51 51 51 21 218 1296 := certify9R (by decide +kernel)
private theorem run51_21 : Slice9R s51 51 51 21 0 1296 := (link9R (link9R u51_21_0 (link9R u51_21_1 u51_21_2)) (link9R (link9R u51_21_3 u51_21_4) (link9R u51_21_5 u51_21_6)))
private theorem u51_22_0 : Slice9R s51 51 51 22 0 8 := certify9R (by decide +kernel)
private theorem u51_22_1 : Slice9R s51 51 51 22 8 38 := certify9R (by decide +kernel)
private theorem u51_22_2 : Slice9R s51 51 51 22 38 44 := certify9R (by decide +kernel)
private theorem u51_22_3 : Slice9R s51 51 51 22 44 78 := certify9R (by decide +kernel)
private theorem u51_22_4 : Slice9R s51 51 51 22 78 216 := certify9R (by decide +kernel)
private theorem u51_22_5 : Slice9R s51 51 51 22 216 1296 := certify9R (by decide +kernel)
private theorem run51_22 : Slice9R s51 51 51 22 0 1296 := (link9R (link9R u51_22_0 (link9R u51_22_1 u51_22_2)) (link9R u51_22_3 (link9R u51_22_4 u51_22_5)))
private theorem u51_23_0 : Slice9R s51 51 51 23 0 8 := certify9R (by decide +kernel)
private theorem u51_23_1 : Slice9R s51 51 51 23 8 41 := certify9R (by decide +kernel)
private theorem u51_23_2 : Slice9R s51 51 51 23 41 77 := certify9R (by decide +kernel)
private theorem u51_23_3 : Slice9R s51 51 51 23 77 1296 := certify9R (by decide +kernel)
private theorem run51_23 : Slice9R s51 51 51 23 0 1296 := (link9R (link9R u51_23_0 u51_23_1) (link9R u51_23_2 u51_23_3))
private theorem u51_24_0 : Slice9R s51 51 51 24 0 8 := certify9R (by decide +kernel)
private theorem u51_24_1 : Slice9R s51 51 51 24 8 42 := certify9R (by decide +kernel)
private theorem u51_24_2 : Slice9R s51 51 51 24 42 217 := certify9R (by decide +kernel)
private theorem u51_24_3 : Slice9R s51 51 51 24 217 1296 := certify9R (by decide +kernel)
private theorem run51_24 : Slice9R s51 51 51 24 0 1296 := (link9R (link9R u51_24_0 u51_24_1) (link9R u51_24_2 u51_24_3))
private theorem u51_25_0 : Slice9R s51 51 51 25 0 37 := certify9R (by decide +kernel)
private theorem u51_25_1 : Slice9R s51 51 51 25 37 181 := certify9R (by decide +kernel)
private theorem u51_25_2 : Slice9R s51 51 51 25 181 1296 := certify9R (by decide +kernel)
private theorem run51_25 : Slice9R s51 51 51 25 0 1296 := (link9R u51_25_0 (link9R u51_25_1 u51_25_2))
private theorem u51_26_0 : Slice9R s51 51 51 26 0 40 := certify9R (by decide +kernel)
private theorem u51_26_1 : Slice9R s51 51 51 26 40 1296 := certify9R (by decide +kernel)
private theorem run51_26 : Slice9R s51 51 51 26 0 1296 := (link9R u51_26_0 u51_26_1)
private theorem u51_27_0 : Slice9R s51 51 51 27 0 1296 := certify9R (by decide +kernel)
private theorem run51_27 : Slice9R s51 51 51 27 0 1296 := u51_27_0
private theorem u51_28_0 : Slice9R s51 51 51 28 0 1296 := certify9R (by decide +kernel)
private theorem run51_28 : Slice9R s51 51 51 28 0 1296 := u51_28_0
private theorem u51_29_0 : Slice9R s51 51 51 29 0 1296 := certify9R (by decide +kernel)
private theorem run51_29 : Slice9R s51 51 51 29 0 1296 := u51_29_0
private theorem u51_30_0 : Slice9R s51 51 51 30 0 1296 := certify9R (by decide +kernel)
private theorem run51_30 : Slice9R s51 51 51 30 0 1296 := u51_30_0
private theorem u51_31_0 : Slice9R s51 51 51 31 0 1296 := certify9R (by decide +kernel)
private theorem run51_31 : Slice9R s51 51 51 31 0 1296 := u51_31_0
private theorem u51_32_0 : Slice9R s51 51 51 32 0 1296 := certify9R (by decide +kernel)
private theorem run51_32 : Slice9R s51 51 51 32 0 1296 := u51_32_0
theorem full51 : Full9R s51 51 51 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run51_7
  by_cases e8 : q = 8
  · subst q; exact run51_8
  by_cases e9 : q = 9
  · subst q; exact run51_9
  by_cases e10 : q = 10
  · subst q; exact run51_10
  by_cases e11 : q = 11
  · subst q; exact run51_11
  by_cases e12 : q = 12
  · subst q; exact run51_12
  by_cases e13 : q = 13
  · subst q; exact run51_13
  by_cases e14 : q = 14
  · subst q; exact run51_14
  by_cases e15 : q = 15
  · subst q; exact run51_15
  by_cases e16 : q = 16
  · subst q; exact run51_16
  by_cases e17 : q = 17
  · subst q; exact run51_17
  by_cases e18 : q = 18
  · subst q; exact run51_18
  by_cases e19 : q = 19
  · subst q; exact run51_19
  by_cases e20 : q = 20
  · subst q; exact run51_20
  by_cases e21 : q = 21
  · subst q; exact run51_21
  by_cases e22 : q = 22
  · subst q; exact run51_22
  by_cases e23 : q = 23
  · subst q; exact run51_23
  by_cases e24 : q = 24
  · subst q; exact run51_24
  by_cases e25 : q = 25
  · subst q; exact run51_25
  by_cases e26 : q = 26
  · subst q; exact run51_26
  by_cases e27 : q = 27
  · subst q; exact run51_27
  by_cases e28 : q = 28
  · subst q; exact run51_28
  by_cases e29 : q = 29
  · subst q; exact run51_29
  by_cases e30 : q = 30
  · subst q; exact run51_30
  by_cases e31 : q = 31
  · subst q; exact run51_31
  by_cases e32 : q = 32
  · subst q; exact run51_32
  omega
end E612.Odd.Keel.Low
