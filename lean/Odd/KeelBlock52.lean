import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s52 : Stream := keelInput% 52 52 ".lake/keel/52-52.bin"
theorem grid52 : grid 52 = true := by decide +kernel
theorem page52 : pages s52 52 52 = true := by decide +kernel
theorem cap52 : SharpR s52 52 52 := by unfold SharpR; decide +kernel
private theorem u52_7_0 : Slice9R s52 52 52 7 0 1296 := certify9R (by decide +kernel)
private theorem run52_7 : Slice9R s52 52 52 7 0 1296 := u52_7_0
private theorem u52_8_0 : Slice9R s52 52 52 8 0 1296 := certify9R (by decide +kernel)
private theorem run52_8 : Slice9R s52 52 52 8 0 1296 := u52_8_0
private theorem u52_9_0 : Slice9R s52 52 52 9 0 63 := certify9R (by decide +kernel)
private theorem u52_9_1 : Slice9R s52 52 52 9 63 1009 := certify9R (by decide +kernel)
private theorem u52_9_2 : Slice9R s52 52 52 9 1009 1296 := certify9R (by decide +kernel)
private theorem run52_9 : Slice9R s52 52 52 9 0 1296 := (link9R u52_9_0 (link9R u52_9_1 u52_9_2))
private theorem u52_10_0 : Slice9R s52 52 52 10 0 25 := certify9R (by decide +kernel)
private theorem u52_10_1 : Slice9R s52 52 52 10 25 55 := certify9R (by decide +kernel)
private theorem u52_10_2 : Slice9R s52 52 52 10 55 61 := certify9R (by decide +kernel)
private theorem u52_10_3 : Slice9R s52 52 52 10 61 93 := certify9R (by decide +kernel)
private theorem u52_10_4 : Slice9R s52 52 52 10 93 128 := certify9R (by decide +kernel)
private theorem u52_10_5 : Slice9R s52 52 52 10 128 687 := certify9R (by decide +kernel)
private theorem u52_10_6 : Slice9R s52 52 52 10 687 1296 := certify9R (by decide +kernel)
private theorem run52_10 : Slice9R s52 52 52 10 0 1296 := (link9R (link9R u52_10_0 (link9R u52_10_1 u52_10_2)) (link9R (link9R u52_10_3 u52_10_4) (link9R u52_10_5 u52_10_6)))
private theorem u52_11_0 : Slice9R s52 52 52 11 0 20 := certify9R (by decide +kernel)
private theorem u52_11_1 : Slice9R s52 52 52 11 20 24 := certify9R (by decide +kernel)
private theorem u52_11_2 : Slice9R s52 52 52 11 24 51 := certify9R (by decide +kernel)
private theorem u52_11_3 : Slice9R s52 52 52 11 51 55 := certify9R (by decide +kernel)
private theorem u52_11_4 : Slice9R s52 52 52 11 55 59 := certify9R (by decide +kernel)
private theorem u52_11_5 : Slice9R s52 52 52 11 59 89 := certify9R (by decide +kernel)
private theorem u52_11_6 : Slice9R s52 52 52 11 89 93 := certify9R (by decide +kernel)
private theorem u52_11_7 : Slice9R s52 52 52 11 93 125 := certify9R (by decide +kernel)
private theorem u52_11_8 : Slice9R s52 52 52 11 125 159 := certify9R (by decide +kernel)
private theorem u52_11_9 : Slice9R s52 52 52 11 159 579 := certify9R (by decide +kernel)
private theorem u52_11_10 : Slice9R s52 52 52 11 579 758 := certify9R (by decide +kernel)
private theorem u52_11_11 : Slice9R s52 52 52 11 758 1296 := certify9R (by decide +kernel)
private theorem run52_11 : Slice9R s52 52 52 11 0 1296 := (link9R (link9R (link9R u52_11_0 (link9R u52_11_1 u52_11_2)) (link9R u52_11_3 (link9R u52_11_4 u52_11_5))) (link9R (link9R u52_11_6 (link9R u52_11_7 u52_11_8)) (link9R u52_11_9 (link9R u52_11_10 u52_11_11))))
private theorem u52_12_0 : Slice9R s52 52 52 12 0 17 := certify9R (by decide +kernel)
private theorem u52_12_1 : Slice9R s52 52 52 12 17 20 := certify9R (by decide +kernel)
private theorem u52_12_2 : Slice9R s52 52 52 12 20 23 := certify9R (by decide +kernel)
private theorem u52_12_3 : Slice9R s52 52 52 12 23 51 := certify9R (by decide +kernel)
private theorem u52_12_4 : Slice9R s52 52 52 12 51 54 := certify9R (by decide +kernel)
private theorem u52_12_5 : Slice9R s52 52 52 12 54 57 := certify9R (by decide +kernel)
private theorem u52_12_6 : Slice9R s52 52 52 12 57 87 := certify9R (by decide +kernel)
private theorem u52_12_7 : Slice9R s52 52 52 12 87 90 := certify9R (by decide +kernel)
private theorem u52_12_8 : Slice9R s52 52 52 12 90 121 := certify9R (by decide +kernel)
private theorem u52_12_9 : Slice9R s52 52 52 12 121 154 := certify9R (by decide +kernel)
private theorem u52_12_10 : Slice9R s52 52 52 12 154 190 := certify9R (by decide +kernel)
private theorem u52_12_11 : Slice9R s52 52 52 12 190 506 := certify9R (by decide +kernel)
private theorem u52_12_12 : Slice9R s52 52 52 12 506 686 := certify9R (by decide +kernel)
private theorem u52_12_13 : Slice9R s52 52 52 12 686 1296 := certify9R (by decide +kernel)
private theorem run52_12 : Slice9R s52 52 52 12 0 1296 := (link9R (link9R (link9R u52_12_0 (link9R u52_12_1 u52_12_2)) (link9R (link9R u52_12_3 u52_12_4) (link9R u52_12_5 u52_12_6))) (link9R (link9R u52_12_7 (link9R u52_12_8 u52_12_9)) (link9R (link9R u52_12_10 u52_12_11) (link9R u52_12_12 u52_12_13))))
private theorem u52_13_0 : Slice9R s52 52 52 13 0 16 := certify9R (by decide +kernel)
private theorem u52_13_1 : Slice9R s52 52 52 13 16 19 := certify9R (by decide +kernel)
private theorem u52_13_2 : Slice9R s52 52 52 13 19 22 := certify9R (by decide +kernel)
private theorem u52_13_3 : Slice9R s52 52 52 13 22 50 := certify9R (by decide +kernel)
private theorem u52_13_4 : Slice9R s52 52 52 13 50 53 := certify9R (by decide +kernel)
private theorem u52_13_5 : Slice9R s52 52 52 13 53 83 := certify9R (by decide +kernel)
private theorem u52_13_6 : Slice9R s52 52 52 13 83 86 := certify9R (by decide +kernel)
private theorem u52_13_7 : Slice9R s52 52 52 13 86 118 := certify9R (by decide +kernel)
private theorem u52_13_8 : Slice9R s52 52 52 13 118 121 := certify9R (by decide +kernel)
private theorem u52_13_9 : Slice9R s52 52 52 13 121 188 := certify9R (by decide +kernel)
private theorem u52_13_10 : Slice9R s52 52 52 13 188 329 := certify9R (by decide +kernel)
private theorem u52_13_11 : Slice9R s52 52 52 13 329 506 := certify9R (by decide +kernel)
private theorem u52_13_12 : Slice9R s52 52 52 13 506 1296 := certify9R (by decide +kernel)
private theorem run52_13 : Slice9R s52 52 52 13 0 1296 := (link9R (link9R (link9R u52_13_0 (link9R u52_13_1 u52_13_2)) (link9R u52_13_3 (link9R u52_13_4 u52_13_5))) (link9R (link9R u52_13_6 (link9R u52_13_7 u52_13_8)) (link9R (link9R u52_13_9 u52_13_10) (link9R u52_13_11 u52_13_12))))
private theorem u52_14_0 : Slice9R s52 52 52 14 0 13 := certify9R (by decide +kernel)
private theorem u52_14_1 : Slice9R s52 52 52 14 13 16 := certify9R (by decide +kernel)
private theorem u52_14_2 : Slice9R s52 52 52 14 16 19 := certify9R (by decide +kernel)
private theorem u52_14_3 : Slice9R s52 52 52 14 19 46 := certify9R (by decide +kernel)
private theorem u52_14_4 : Slice9R s52 52 52 14 46 49 := certify9R (by decide +kernel)
private theorem u52_14_5 : Slice9R s52 52 52 14 49 52 := certify9R (by decide +kernel)
private theorem u52_14_6 : Slice9R s52 52 52 14 52 81 := certify9R (by decide +kernel)
private theorem u52_14_7 : Slice9R s52 52 52 14 81 84 := certify9R (by decide +kernel)
private theorem u52_14_8 : Slice9R s52 52 52 14 84 113 := certify9R (by decide +kernel)
private theorem u52_14_9 : Slice9R s52 52 52 14 113 119 := certify9R (by decide +kernel)
private theorem u52_14_10 : Slice9R s52 52 52 14 119 152 := certify9R (by decide +kernel)
private theorem u52_14_11 : Slice9R s52 52 52 14 152 186 := certify9R (by decide +kernel)
private theorem u52_14_12 : Slice9R s52 52 52 14 186 254 := certify9R (by decide +kernel)
private theorem u52_14_13 : Slice9R s52 52 52 14 254 328 := certify9R (by decide +kernel)
private theorem u52_14_14 : Slice9R s52 52 52 14 328 469 := certify9R (by decide +kernel)
private theorem u52_14_15 : Slice9R s52 52 52 14 469 1296 := certify9R (by decide +kernel)
private theorem run52_14 : Slice9R s52 52 52 14 0 1296 := (link9R (link9R (link9R (link9R u52_14_0 u52_14_1) (link9R u52_14_2 u52_14_3)) (link9R (link9R u52_14_4 u52_14_5) (link9R u52_14_6 u52_14_7))) (link9R (link9R (link9R u52_14_8 u52_14_9) (link9R u52_14_10 u52_14_11)) (link9R (link9R u52_14_12 u52_14_13) (link9R u52_14_14 u52_14_15))))
private theorem u52_15_0 : Slice9R s52 52 52 15 0 11 := certify9R (by decide +kernel)
private theorem u52_15_1 : Slice9R s52 52 52 15 11 14 := certify9R (by decide +kernel)
private theorem u52_15_2 : Slice9R s52 52 52 15 14 17 := certify9R (by decide +kernel)
private theorem u52_15_3 : Slice9R s52 52 52 15 17 44 := certify9R (by decide +kernel)
private theorem u52_15_4 : Slice9R s52 52 52 15 44 48 := certify9R (by decide +kernel)
private theorem u52_15_5 : Slice9R s52 52 52 15 48 51 := certify9R (by decide +kernel)
private theorem u52_15_6 : Slice9R s52 52 52 15 51 81 := certify9R (by decide +kernel)
private theorem u52_15_7 : Slice9R s52 52 52 15 81 84 := certify9R (by decide +kernel)
private theorem u52_15_8 : Slice9R s52 52 52 15 84 115 := certify9R (by decide +kernel)
private theorem u52_15_9 : Slice9R s52 52 52 15 115 119 := certify9R (by decide +kernel)
private theorem u52_15_10 : Slice9R s52 52 52 15 119 152 := certify9R (by decide +kernel)
private theorem u52_15_11 : Slice9R s52 52 52 15 152 187 := certify9R (by decide +kernel)
private theorem u52_15_12 : Slice9R s52 52 52 15 187 257 := certify9R (by decide +kernel)
private theorem u52_15_13 : Slice9R s52 52 52 15 257 362 := certify9R (by decide +kernel)
private theorem u52_15_14 : Slice9R s52 52 52 15 362 1296 := certify9R (by decide +kernel)
private theorem run52_15 : Slice9R s52 52 52 15 0 1296 := (link9R (link9R (link9R u52_15_0 (link9R u52_15_1 u52_15_2)) (link9R (link9R u52_15_3 u52_15_4) (link9R u52_15_5 u52_15_6))) (link9R (link9R (link9R u52_15_7 u52_15_8) (link9R u52_15_9 u52_15_10)) (link9R (link9R u52_15_11 u52_15_12) (link9R u52_15_13 u52_15_14))))
private theorem u52_16_0 : Slice9R s52 52 52 16 0 10 := certify9R (by decide +kernel)
private theorem u52_16_1 : Slice9R s52 52 52 16 10 13 := certify9R (by decide +kernel)
private theorem u52_16_2 : Slice9R s52 52 52 16 13 16 := certify9R (by decide +kernel)
private theorem u52_16_3 : Slice9R s52 52 52 16 16 45 := certify9R (by decide +kernel)
private theorem u52_16_4 : Slice9R s52 52 52 16 45 48 := certify9R (by decide +kernel)
private theorem u52_16_5 : Slice9R s52 52 52 16 48 78 := certify9R (by decide +kernel)
private theorem u52_16_6 : Slice9R s52 52 52 16 78 82 := certify9R (by decide +kernel)
private theorem u52_16_7 : Slice9R s52 52 52 16 82 110 := certify9R (by decide +kernel)
private theorem u52_16_8 : Slice9R s52 52 52 16 110 117 := certify9R (by decide +kernel)
private theorem u52_16_9 : Slice9R s52 52 52 16 117 150 := certify9R (by decide +kernel)
private theorem u52_16_10 : Slice9R s52 52 52 16 150 185 := certify9R (by decide +kernel)
private theorem u52_16_11 : Slice9R s52 52 52 16 185 255 := certify9R (by decide +kernel)
private theorem u52_16_12 : Slice9R s52 52 52 16 255 362 := certify9R (by decide +kernel)
private theorem u52_16_13 : Slice9R s52 52 52 16 362 1296 := certify9R (by decide +kernel)
private theorem run52_16 : Slice9R s52 52 52 16 0 1296 := (link9R (link9R (link9R u52_16_0 (link9R u52_16_1 u52_16_2)) (link9R (link9R u52_16_3 u52_16_4) (link9R u52_16_5 u52_16_6))) (link9R (link9R u52_16_7 (link9R u52_16_8 u52_16_9)) (link9R (link9R u52_16_10 u52_16_11) (link9R u52_16_12 u52_16_13))))
private theorem u52_17_0 : Slice9R s52 52 52 17 0 10 := certify9R (by decide +kernel)
private theorem u52_17_1 : Slice9R s52 52 52 17 10 13 := certify9R (by decide +kernel)
private theorem u52_17_2 : Slice9R s52 52 52 17 13 42 := certify9R (by decide +kernel)
private theorem u52_17_3 : Slice9R s52 52 52 17 42 46 := certify9R (by decide +kernel)
private theorem u52_17_4 : Slice9R s52 52 52 17 46 49 := certify9R (by decide +kernel)
private theorem u52_17_5 : Slice9R s52 52 52 17 49 79 := certify9R (by decide +kernel)
private theorem u52_17_6 : Slice9R s52 52 52 17 79 82 := certify9R (by decide +kernel)
private theorem u52_17_7 : Slice9R s52 52 52 17 82 113 := certify9R (by decide +kernel)
private theorem u52_17_8 : Slice9R s52 52 52 17 113 117 := certify9R (by decide +kernel)
private theorem u52_17_9 : Slice9R s52 52 52 17 117 151 := certify9R (by decide +kernel)
private theorem u52_17_10 : Slice9R s52 52 52 17 151 220 := certify9R (by decide +kernel)
private theorem u52_17_11 : Slice9R s52 52 52 17 220 327 := certify9R (by decide +kernel)
private theorem u52_17_12 : Slice9R s52 52 52 17 327 1296 := certify9R (by decide +kernel)
private theorem run52_17 : Slice9R s52 52 52 17 0 1296 := (link9R (link9R (link9R u52_17_0 (link9R u52_17_1 u52_17_2)) (link9R u52_17_3 (link9R u52_17_4 u52_17_5))) (link9R (link9R u52_17_6 (link9R u52_17_7 u52_17_8)) (link9R (link9R u52_17_9 u52_17_10) (link9R u52_17_11 u52_17_12))))
private theorem u52_18_0 : Slice9R s52 52 52 18 0 9 := certify9R (by decide +kernel)
private theorem u52_18_1 : Slice9R s52 52 52 18 9 12 := certify9R (by decide +kernel)
private theorem u52_18_2 : Slice9R s52 52 52 18 12 42 := certify9R (by decide +kernel)
private theorem u52_18_3 : Slice9R s52 52 52 18 42 46 := certify9R (by decide +kernel)
private theorem u52_18_4 : Slice9R s52 52 52 18 46 73 := certify9R (by decide +kernel)
private theorem u52_18_5 : Slice9R s52 52 52 18 73 80 := certify9R (by decide +kernel)
private theorem u52_18_6 : Slice9R s52 52 52 18 80 111 := certify9R (by decide +kernel)
private theorem u52_18_7 : Slice9R s52 52 52 18 111 116 := certify9R (by decide +kernel)
private theorem u52_18_8 : Slice9R s52 52 52 18 116 182 := certify9R (by decide +kernel)
private theorem u52_18_9 : Slice9R s52 52 52 18 182 289 := certify9R (by decide +kernel)
private theorem u52_18_10 : Slice9R s52 52 52 18 289 1296 := certify9R (by decide +kernel)
private theorem run52_18 : Slice9R s52 52 52 18 0 1296 := (link9R (link9R (link9R u52_18_0 u52_18_1) (link9R u52_18_2 (link9R u52_18_3 u52_18_4))) (link9R (link9R u52_18_5 (link9R u52_18_6 u52_18_7)) (link9R u52_18_8 (link9R u52_18_9 u52_18_10))))
private theorem u52_19_0 : Slice9R s52 52 52 19 0 9 := certify9R (by decide +kernel)
private theorem u52_19_1 : Slice9R s52 52 52 19 9 12 := certify9R (by decide +kernel)
private theorem u52_19_2 : Slice9R s52 52 52 19 12 43 := certify9R (by decide +kernel)
private theorem u52_19_3 : Slice9R s52 52 52 19 43 46 := certify9R (by decide +kernel)
private theorem u52_19_4 : Slice9R s52 52 52 19 46 77 := certify9R (by decide +kernel)
private theorem u52_19_5 : Slice9R s52 52 52 19 77 81 := certify9R (by decide +kernel)
private theorem u52_19_6 : Slice9R s52 52 52 19 81 115 := certify9R (by decide +kernel)
private theorem u52_19_7 : Slice9R s52 52 52 19 115 184 := certify9R (by decide +kernel)
private theorem u52_19_8 : Slice9R s52 52 52 19 184 326 := certify9R (by decide +kernel)
private theorem u52_19_9 : Slice9R s52 52 52 19 326 1296 := certify9R (by decide +kernel)
private theorem run52_19 : Slice9R s52 52 52 19 0 1296 := (link9R (link9R (link9R u52_19_0 u52_19_1) (link9R u52_19_2 (link9R u52_19_3 u52_19_4))) (link9R (link9R u52_19_5 u52_19_6) (link9R u52_19_7 (link9R u52_19_8 u52_19_9))))
private theorem u52_20_0 : Slice9R s52 52 52 20 0 8 := certify9R (by decide +kernel)
private theorem u52_20_1 : Slice9R s52 52 52 20 8 11 := certify9R (by decide +kernel)
private theorem u52_20_2 : Slice9R s52 52 52 20 11 43 := certify9R (by decide +kernel)
private theorem u52_20_3 : Slice9R s52 52 52 20 43 46 := certify9R (by decide +kernel)
private theorem u52_20_4 : Slice9R s52 52 52 20 46 79 := certify9R (by decide +kernel)
private theorem u52_20_5 : Slice9R s52 52 52 20 79 113 := certify9R (by decide +kernel)
private theorem u52_20_6 : Slice9R s52 52 52 20 113 183 := certify9R (by decide +kernel)
private theorem u52_20_7 : Slice9R s52 52 52 20 183 361 := certify9R (by decide +kernel)
private theorem u52_20_8 : Slice9R s52 52 52 20 361 1296 := certify9R (by decide +kernel)
private theorem run52_20 : Slice9R s52 52 52 20 0 1296 := (link9R (link9R (link9R u52_20_0 u52_20_1) (link9R u52_20_2 u52_20_3)) (link9R (link9R u52_20_4 u52_20_5) (link9R u52_20_6 (link9R u52_20_7 u52_20_8))))
private theorem u52_21_0 : Slice9R s52 52 52 21 0 8 := certify9R (by decide +kernel)
private theorem u52_21_1 : Slice9R s52 52 52 21 8 11 := certify9R (by decide +kernel)
private theorem u52_21_2 : Slice9R s52 52 52 21 11 43 := certify9R (by decide +kernel)
private theorem u52_21_3 : Slice9R s52 52 52 21 43 75 := certify9R (by decide +kernel)
private theorem u52_21_4 : Slice9R s52 52 52 21 75 111 := certify9R (by decide +kernel)
private theorem u52_21_5 : Slice9R s52 52 52 21 111 218 := certify9R (by decide +kernel)
private theorem u52_21_6 : Slice9R s52 52 52 21 218 1296 := certify9R (by decide +kernel)
private theorem run52_21 : Slice9R s52 52 52 21 0 1296 := (link9R (link9R u52_21_0 (link9R u52_21_1 u52_21_2)) (link9R (link9R u52_21_3 u52_21_4) (link9R u52_21_5 u52_21_6)))
private theorem u52_22_0 : Slice9R s52 52 52 22 0 8 := certify9R (by decide +kernel)
private theorem u52_22_1 : Slice9R s52 52 52 22 8 38 := certify9R (by decide +kernel)
private theorem u52_22_2 : Slice9R s52 52 52 22 38 44 := certify9R (by decide +kernel)
private theorem u52_22_3 : Slice9R s52 52 52 22 44 78 := certify9R (by decide +kernel)
private theorem u52_22_4 : Slice9R s52 52 52 22 78 182 := certify9R (by decide +kernel)
private theorem u52_22_5 : Slice9R s52 52 52 22 182 1296 := certify9R (by decide +kernel)
private theorem run52_22 : Slice9R s52 52 52 22 0 1296 := (link9R (link9R u52_22_0 (link9R u52_22_1 u52_22_2)) (link9R u52_22_3 (link9R u52_22_4 u52_22_5)))
private theorem u52_23_0 : Slice9R s52 52 52 23 0 8 := certify9R (by decide +kernel)
private theorem u52_23_1 : Slice9R s52 52 52 23 8 41 := certify9R (by decide +kernel)
private theorem u52_23_2 : Slice9R s52 52 52 23 41 76 := certify9R (by decide +kernel)
private theorem u52_23_3 : Slice9R s52 52 52 23 76 253 := certify9R (by decide +kernel)
private theorem u52_23_4 : Slice9R s52 52 52 23 253 1296 := certify9R (by decide +kernel)
private theorem run52_23 : Slice9R s52 52 52 23 0 1296 := (link9R (link9R u52_23_0 u52_23_1) (link9R u52_23_2 (link9R u52_23_3 u52_23_4)))
private theorem u52_24_0 : Slice9R s52 52 52 24 0 8 := certify9R (by decide +kernel)
private theorem u52_24_1 : Slice9R s52 52 52 24 8 42 := certify9R (by decide +kernel)
private theorem u52_24_2 : Slice9R s52 52 52 24 42 217 := certify9R (by decide +kernel)
private theorem u52_24_3 : Slice9R s52 52 52 24 217 1296 := certify9R (by decide +kernel)
private theorem run52_24 : Slice9R s52 52 52 24 0 1296 := (link9R (link9R u52_24_0 u52_24_1) (link9R u52_24_2 u52_24_3))
private theorem u52_25_0 : Slice9R s52 52 52 25 0 37 := certify9R (by decide +kernel)
private theorem u52_25_1 : Slice9R s52 52 52 25 37 180 := certify9R (by decide +kernel)
private theorem u52_25_2 : Slice9R s52 52 52 25 180 1296 := certify9R (by decide +kernel)
private theorem run52_25 : Slice9R s52 52 52 25 0 1296 := (link9R u52_25_0 (link9R u52_25_1 u52_25_2))
private theorem u52_26_0 : Slice9R s52 52 52 26 0 40 := certify9R (by decide +kernel)
private theorem u52_26_1 : Slice9R s52 52 52 26 40 1296 := certify9R (by decide +kernel)
private theorem run52_26 : Slice9R s52 52 52 26 0 1296 := (link9R u52_26_0 u52_26_1)
private theorem u52_27_0 : Slice9R s52 52 52 27 0 1296 := certify9R (by decide +kernel)
private theorem run52_27 : Slice9R s52 52 52 27 0 1296 := u52_27_0
private theorem u52_28_0 : Slice9R s52 52 52 28 0 1296 := certify9R (by decide +kernel)
private theorem run52_28 : Slice9R s52 52 52 28 0 1296 := u52_28_0
private theorem u52_29_0 : Slice9R s52 52 52 29 0 1296 := certify9R (by decide +kernel)
private theorem run52_29 : Slice9R s52 52 52 29 0 1296 := u52_29_0
private theorem u52_30_0 : Slice9R s52 52 52 30 0 1296 := certify9R (by decide +kernel)
private theorem run52_30 : Slice9R s52 52 52 30 0 1296 := u52_30_0
private theorem u52_31_0 : Slice9R s52 52 52 31 0 1296 := certify9R (by decide +kernel)
private theorem run52_31 : Slice9R s52 52 52 31 0 1296 := u52_31_0
private theorem u52_32_0 : Slice9R s52 52 52 32 0 1296 := certify9R (by decide +kernel)
private theorem run52_32 : Slice9R s52 52 52 32 0 1296 := u52_32_0
theorem full52 : Full9R s52 52 52 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run52_7
  by_cases e8 : q = 8
  · subst q; exact run52_8
  by_cases e9 : q = 9
  · subst q; exact run52_9
  by_cases e10 : q = 10
  · subst q; exact run52_10
  by_cases e11 : q = 11
  · subst q; exact run52_11
  by_cases e12 : q = 12
  · subst q; exact run52_12
  by_cases e13 : q = 13
  · subst q; exact run52_13
  by_cases e14 : q = 14
  · subst q; exact run52_14
  by_cases e15 : q = 15
  · subst q; exact run52_15
  by_cases e16 : q = 16
  · subst q; exact run52_16
  by_cases e17 : q = 17
  · subst q; exact run52_17
  by_cases e18 : q = 18
  · subst q; exact run52_18
  by_cases e19 : q = 19
  · subst q; exact run52_19
  by_cases e20 : q = 20
  · subst q; exact run52_20
  by_cases e21 : q = 21
  · subst q; exact run52_21
  by_cases e22 : q = 22
  · subst q; exact run52_22
  by_cases e23 : q = 23
  · subst q; exact run52_23
  by_cases e24 : q = 24
  · subst q; exact run52_24
  by_cases e25 : q = 25
  · subst q; exact run52_25
  by_cases e26 : q = 26
  · subst q; exact run52_26
  by_cases e27 : q = 27
  · subst q; exact run52_27
  by_cases e28 : q = 28
  · subst q; exact run52_28
  by_cases e29 : q = 29
  · subst q; exact run52_29
  by_cases e30 : q = 30
  · subst q; exact run52_30
  by_cases e31 : q = 31
  · subst q; exact run52_31
  by_cases e32 : q = 32
  · subst q; exact run52_32
  omega
end E612.Odd.Keel.Low
