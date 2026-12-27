import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s54 : Stream := keelInput% 54 54 ".lake/keel/54-54.bin"
theorem grid54 : grid 54 = true := by decide +kernel
theorem page54 : pages s54 54 54 = true := by decide +kernel
theorem cap54 : SharpR s54 54 54 := by unfold SharpR; decide +kernel
private theorem u54_7_0 : Slice9R s54 54 54 7 0 1296 := certify9R (by decide +kernel)
private theorem run54_7 : Slice9R s54 54 54 7 0 1296 := u54_7_0
private theorem u54_8_0 : Slice9R s54 54 54 8 0 1296 := certify9R (by decide +kernel)
private theorem run54_8 : Slice9R s54 54 54 8 0 1296 := u54_8_0
private theorem u54_9_0 : Slice9R s54 54 54 9 0 61 := certify9R (by decide +kernel)
private theorem u54_9_1 : Slice9R s54 54 54 9 61 902 := certify9R (by decide +kernel)
private theorem u54_9_2 : Slice9R s54 54 54 9 902 1296 := certify9R (by decide +kernel)
private theorem run54_9 : Slice9R s54 54 54 9 0 1296 := (link9R u54_9_0 (link9R u54_9_1 u54_9_2))
private theorem u54_10_0 : Slice9R s54 54 54 10 0 24 := certify9R (by decide +kernel)
private theorem u54_10_1 : Slice9R s54 54 54 10 24 29 := certify9R (by decide +kernel)
private theorem u54_10_2 : Slice9R s54 54 54 10 29 59 := certify9R (by decide +kernel)
private theorem u54_10_3 : Slice9R s54 54 54 10 59 91 := certify9R (by decide +kernel)
private theorem u54_10_4 : Slice9R s54 54 54 10 91 125 := certify9R (by decide +kernel)
private theorem u54_10_5 : Slice9R s54 54 54 10 125 580 := certify9R (by decide +kernel)
private theorem u54_10_6 : Slice9R s54 54 54 10 580 830 := certify9R (by decide +kernel)
private theorem u54_10_7 : Slice9R s54 54 54 10 830 1296 := certify9R (by decide +kernel)
private theorem run54_10 : Slice9R s54 54 54 10 0 1296 := (link9R (link9R (link9R u54_10_0 u54_10_1) (link9R u54_10_2 u54_10_3)) (link9R (link9R u54_10_4 u54_10_5) (link9R u54_10_6 u54_10_7)))
private theorem u54_11_0 : Slice9R s54 54 54 11 0 20 := certify9R (by decide +kernel)
private theorem u54_11_1 : Slice9R s54 54 54 11 20 24 := certify9R (by decide +kernel)
private theorem u54_11_2 : Slice9R s54 54 54 11 24 51 := certify9R (by decide +kernel)
private theorem u54_11_3 : Slice9R s54 54 54 11 51 55 := certify9R (by decide +kernel)
private theorem u54_11_4 : Slice9R s54 54 54 11 55 59 := certify9R (by decide +kernel)
private theorem u54_11_5 : Slice9R s54 54 54 11 59 89 := certify9R (by decide +kernel)
private theorem u54_11_6 : Slice9R s54 54 54 11 89 93 := certify9R (by decide +kernel)
private theorem u54_11_7 : Slice9R s54 54 54 11 93 125 := certify9R (by decide +kernel)
private theorem u54_11_8 : Slice9R s54 54 54 11 125 159 := certify9R (by decide +kernel)
private theorem u54_11_9 : Slice9R s54 54 54 11 159 578 := certify9R (by decide +kernel)
private theorem u54_11_10 : Slice9R s54 54 54 11 578 758 := certify9R (by decide +kernel)
private theorem u54_11_11 : Slice9R s54 54 54 11 758 1296 := certify9R (by decide +kernel)
private theorem run54_11 : Slice9R s54 54 54 11 0 1296 := (link9R (link9R (link9R u54_11_0 (link9R u54_11_1 u54_11_2)) (link9R u54_11_3 (link9R u54_11_4 u54_11_5))) (link9R (link9R u54_11_6 (link9R u54_11_7 u54_11_8)) (link9R u54_11_9 (link9R u54_11_10 u54_11_11))))
private theorem u54_12_0 : Slice9R s54 54 54 12 0 17 := certify9R (by decide +kernel)
private theorem u54_12_1 : Slice9R s54 54 54 12 17 20 := certify9R (by decide +kernel)
private theorem u54_12_2 : Slice9R s54 54 54 12 20 23 := certify9R (by decide +kernel)
private theorem u54_12_3 : Slice9R s54 54 54 12 23 50 := certify9R (by decide +kernel)
private theorem u54_12_4 : Slice9R s54 54 54 12 50 53 := certify9R (by decide +kernel)
private theorem u54_12_5 : Slice9R s54 54 54 12 53 56 := certify9R (by decide +kernel)
private theorem u54_12_6 : Slice9R s54 54 54 12 56 86 := certify9R (by decide +kernel)
private theorem u54_12_7 : Slice9R s54 54 54 12 86 89 := certify9R (by decide +kernel)
private theorem u54_12_8 : Slice9R s54 54 54 12 89 120 := certify9R (by decide +kernel)
private theorem u54_12_9 : Slice9R s54 54 54 12 120 124 := certify9R (by decide +kernel)
private theorem u54_12_10 : Slice9R s54 54 54 12 124 157 := certify9R (by decide +kernel)
private theorem u54_12_11 : Slice9R s54 54 54 12 157 435 := certify9R (by decide +kernel)
private theorem u54_12_12 : Slice9R s54 54 54 12 435 579 := certify9R (by decide +kernel)
private theorem u54_12_13 : Slice9R s54 54 54 12 579 1296 := certify9R (by decide +kernel)
private theorem run54_12 : Slice9R s54 54 54 12 0 1296 := (link9R (link9R (link9R u54_12_0 (link9R u54_12_1 u54_12_2)) (link9R (link9R u54_12_3 u54_12_4) (link9R u54_12_5 u54_12_6))) (link9R (link9R u54_12_7 (link9R u54_12_8 u54_12_9)) (link9R (link9R u54_12_10 u54_12_11) (link9R u54_12_12 u54_12_13))))
private theorem u54_13_0 : Slice9R s54 54 54 13 0 16 := certify9R (by decide +kernel)
private theorem u54_13_1 : Slice9R s54 54 54 13 16 19 := certify9R (by decide +kernel)
private theorem u54_13_2 : Slice9R s54 54 54 13 19 22 := certify9R (by decide +kernel)
private theorem u54_13_3 : Slice9R s54 54 54 13 22 50 := certify9R (by decide +kernel)
private theorem u54_13_4 : Slice9R s54 54 54 13 50 53 := certify9R (by decide +kernel)
private theorem u54_13_5 : Slice9R s54 54 54 13 53 83 := certify9R (by decide +kernel)
private theorem u54_13_6 : Slice9R s54 54 54 13 83 86 := certify9R (by decide +kernel)
private theorem u54_13_7 : Slice9R s54 54 54 13 86 118 := certify9R (by decide +kernel)
private theorem u54_13_8 : Slice9R s54 54 54 13 118 121 := certify9R (by decide +kernel)
private theorem u54_13_9 : Slice9R s54 54 54 13 121 155 := certify9R (by decide +kernel)
private theorem u54_13_10 : Slice9R s54 54 54 13 155 293 := certify9R (by decide +kernel)
private theorem u54_13_11 : Slice9R s54 54 54 13 293 471 := certify9R (by decide +kernel)
private theorem u54_13_12 : Slice9R s54 54 54 13 471 1296 := certify9R (by decide +kernel)
private theorem run54_13 : Slice9R s54 54 54 13 0 1296 := (link9R (link9R (link9R u54_13_0 (link9R u54_13_1 u54_13_2)) (link9R u54_13_3 (link9R u54_13_4 u54_13_5))) (link9R (link9R u54_13_6 (link9R u54_13_7 u54_13_8)) (link9R (link9R u54_13_9 u54_13_10) (link9R u54_13_11 u54_13_12))))
private theorem u54_14_0 : Slice9R s54 54 54 14 0 13 := certify9R (by decide +kernel)
private theorem u54_14_1 : Slice9R s54 54 54 14 13 15 := certify9R (by decide +kernel)
private theorem u54_14_2 : Slice9R s54 54 54 14 15 17 := certify9R (by decide +kernel)
private theorem u54_14_3 : Slice9R s54 54 54 14 17 19 := certify9R (by decide +kernel)
private theorem u54_14_4 : Slice9R s54 54 54 14 19 46 := certify9R (by decide +kernel)
private theorem u54_14_5 : Slice9R s54 54 54 14 46 49 := certify9R (by decide +kernel)
private theorem u54_14_6 : Slice9R s54 54 54 14 49 51 := certify9R (by decide +kernel)
private theorem u54_14_7 : Slice9R s54 54 54 14 51 53 := certify9R (by decide +kernel)
private theorem u54_14_8 : Slice9R s54 54 54 14 53 82 := certify9R (by decide +kernel)
private theorem u54_14_9 : Slice9R s54 54 54 14 82 85 := certify9R (by decide +kernel)
private theorem u54_14_10 : Slice9R s54 54 54 14 85 116 := certify9R (by decide +kernel)
private theorem u54_14_11 : Slice9R s54 54 54 14 116 119 := certify9R (by decide +kernel)
private theorem u54_14_12 : Slice9R s54 54 54 14 119 152 := certify9R (by decide +kernel)
private theorem u54_14_13 : Slice9R s54 54 54 14 152 186 := certify9R (by decide +kernel)
private theorem u54_14_14 : Slice9R s54 54 54 14 186 253 := certify9R (by decide +kernel)
private theorem u54_14_15 : Slice9R s54 54 54 14 253 328 := certify9R (by decide +kernel)
private theorem u54_14_16 : Slice9R s54 54 54 14 328 468 := certify9R (by decide +kernel)
private theorem u54_14_17 : Slice9R s54 54 54 14 468 1296 := certify9R (by decide +kernel)
private theorem run54_14 : Slice9R s54 54 54 14 0 1296 := (link9R (link9R (link9R (link9R u54_14_0 u54_14_1) (link9R u54_14_2 u54_14_3)) (link9R (link9R u54_14_4 u54_14_5) (link9R u54_14_6 (link9R u54_14_7 u54_14_8)))) (link9R (link9R (link9R u54_14_9 u54_14_10) (link9R u54_14_11 u54_14_12)) (link9R (link9R u54_14_13 u54_14_14) (link9R u54_14_15 (link9R u54_14_16 u54_14_17)))))
private theorem u54_15_0 : Slice9R s54 54 54 15 0 11 := certify9R (by decide +kernel)
private theorem u54_15_1 : Slice9R s54 54 54 15 11 14 := certify9R (by decide +kernel)
private theorem u54_15_2 : Slice9R s54 54 54 15 14 16 := certify9R (by decide +kernel)
private theorem u54_15_3 : Slice9R s54 54 54 15 16 18 := certify9R (by decide +kernel)
private theorem u54_15_4 : Slice9R s54 54 54 15 18 45 := certify9R (by decide +kernel)
private theorem u54_15_5 : Slice9R s54 54 54 15 45 48 := certify9R (by decide +kernel)
private theorem u54_15_6 : Slice9R s54 54 54 15 48 50 := certify9R (by decide +kernel)
private theorem u54_15_7 : Slice9R s54 54 54 15 50 79 := certify9R (by decide +kernel)
private theorem u54_15_8 : Slice9R s54 54 54 15 79 83 := certify9R (by decide +kernel)
private theorem u54_15_9 : Slice9R s54 54 54 15 83 108 := certify9R (by decide +kernel)
private theorem u54_15_10 : Slice9R s54 54 54 15 108 117 := certify9R (by decide +kernel)
private theorem u54_15_11 : Slice9R s54 54 54 15 117 148 := certify9R (by decide +kernel)
private theorem u54_15_12 : Slice9R s54 54 54 15 148 153 := certify9R (by decide +kernel)
private theorem u54_15_13 : Slice9R s54 54 54 15 153 187 := certify9R (by decide +kernel)
private theorem u54_15_14 : Slice9R s54 54 54 15 187 257 := certify9R (by decide +kernel)
private theorem u54_15_15 : Slice9R s54 54 54 15 257 362 := certify9R (by decide +kernel)
private theorem u54_15_16 : Slice9R s54 54 54 15 362 648 := certify9R (by decide +kernel)
private theorem u54_15_17 : Slice9R s54 54 54 15 648 1296 := certify9R (by decide +kernel)
private theorem run54_15 : Slice9R s54 54 54 15 0 1296 := (link9R (link9R (link9R (link9R u54_15_0 u54_15_1) (link9R u54_15_2 u54_15_3)) (link9R (link9R u54_15_4 u54_15_5) (link9R u54_15_6 (link9R u54_15_7 u54_15_8)))) (link9R (link9R (link9R u54_15_9 u54_15_10) (link9R u54_15_11 u54_15_12)) (link9R (link9R u54_15_13 u54_15_14) (link9R u54_15_15 (link9R u54_15_16 u54_15_17)))))
private theorem u54_16_0 : Slice9R s54 54 54 16 0 10 := certify9R (by decide +kernel)
private theorem u54_16_1 : Slice9R s54 54 54 16 10 13 := certify9R (by decide +kernel)
private theorem u54_16_2 : Slice9R s54 54 54 16 13 15 := certify9R (by decide +kernel)
private theorem u54_16_3 : Slice9R s54 54 54 16 15 42 := certify9R (by decide +kernel)
private theorem u54_16_4 : Slice9R s54 54 54 16 42 46 := certify9R (by decide +kernel)
private theorem u54_16_5 : Slice9R s54 54 54 16 46 49 := certify9R (by decide +kernel)
private theorem u54_16_6 : Slice9R s54 54 54 16 49 80 := certify9R (by decide +kernel)
private theorem u54_16_7 : Slice9R s54 54 54 16 80 83 := certify9R (by decide +kernel)
private theorem u54_16_8 : Slice9R s54 54 54 16 83 114 := certify9R (by decide +kernel)
private theorem u54_16_9 : Slice9R s54 54 54 16 114 118 := certify9R (by decide +kernel)
private theorem u54_16_10 : Slice9R s54 54 54 16 118 151 := certify9R (by decide +kernel)
private theorem u54_16_11 : Slice9R s54 54 54 16 151 186 := certify9R (by decide +kernel)
private theorem u54_16_12 : Slice9R s54 54 54 16 186 256 := certify9R (by decide +kernel)
private theorem u54_16_13 : Slice9R s54 54 54 16 256 363 := certify9R (by decide +kernel)
private theorem u54_16_14 : Slice9R s54 54 54 16 363 1296 := certify9R (by decide +kernel)
private theorem run54_16 : Slice9R s54 54 54 16 0 1296 := (link9R (link9R (link9R u54_16_0 (link9R u54_16_1 u54_16_2)) (link9R (link9R u54_16_3 u54_16_4) (link9R u54_16_5 u54_16_6))) (link9R (link9R (link9R u54_16_7 u54_16_8) (link9R u54_16_9 u54_16_10)) (link9R (link9R u54_16_11 u54_16_12) (link9R u54_16_13 u54_16_14))))
private theorem u54_17_0 : Slice9R s54 54 54 17 0 9 := certify9R (by decide +kernel)
private theorem u54_17_1 : Slice9R s54 54 54 17 9 12 := certify9R (by decide +kernel)
private theorem u54_17_2 : Slice9R s54 54 54 17 12 14 := certify9R (by decide +kernel)
private theorem u54_17_3 : Slice9R s54 54 54 17 14 44 := certify9R (by decide +kernel)
private theorem u54_17_4 : Slice9R s54 54 54 17 44 47 := certify9R (by decide +kernel)
private theorem u54_17_5 : Slice9R s54 54 54 17 47 77 := certify9R (by decide +kernel)
private theorem u54_17_6 : Slice9R s54 54 54 17 77 81 := certify9R (by decide +kernel)
private theorem u54_17_7 : Slice9R s54 54 54 17 81 110 := certify9R (by decide +kernel)
private theorem u54_17_8 : Slice9R s54 54 54 17 110 116 := certify9R (by decide +kernel)
private theorem u54_17_9 : Slice9R s54 54 54 17 116 149 := certify9R (by decide +kernel)
private theorem u54_17_10 : Slice9R s54 54 54 17 149 185 := certify9R (by decide +kernel)
private theorem u54_17_11 : Slice9R s54 54 54 17 185 289 := certify9R (by decide +kernel)
private theorem u54_17_12 : Slice9R s54 54 54 17 289 433 := certify9R (by decide +kernel)
private theorem u54_17_13 : Slice9R s54 54 54 17 433 1296 := certify9R (by decide +kernel)
private theorem run54_17 : Slice9R s54 54 54 17 0 1296 := (link9R (link9R (link9R u54_17_0 (link9R u54_17_1 u54_17_2)) (link9R (link9R u54_17_3 u54_17_4) (link9R u54_17_5 u54_17_6))) (link9R (link9R u54_17_7 (link9R u54_17_8 u54_17_9)) (link9R (link9R u54_17_10 u54_17_11) (link9R u54_17_12 u54_17_13))))
private theorem u54_18_0 : Slice9R s54 54 54 18 0 9 := certify9R (by decide +kernel)
private theorem u54_18_1 : Slice9R s54 54 54 18 9 12 := certify9R (by decide +kernel)
private theorem u54_18_2 : Slice9R s54 54 54 18 12 41 := certify9R (by decide +kernel)
private theorem u54_18_3 : Slice9R s54 54 54 18 41 45 := certify9R (by decide +kernel)
private theorem u54_18_4 : Slice9R s54 54 54 18 45 48 := certify9R (by decide +kernel)
private theorem u54_18_5 : Slice9R s54 54 54 18 48 79 := certify9R (by decide +kernel)
private theorem u54_18_6 : Slice9R s54 54 54 18 79 82 := certify9R (by decide +kernel)
private theorem u54_18_7 : Slice9R s54 54 54 18 82 115 := certify9R (by decide +kernel)
private theorem u54_18_8 : Slice9R s54 54 54 18 115 149 := certify9R (by decide +kernel)
private theorem u54_18_9 : Slice9R s54 54 54 18 149 219 := certify9R (by decide +kernel)
private theorem u54_18_10 : Slice9R s54 54 54 18 219 326 := certify9R (by decide +kernel)
private theorem u54_18_11 : Slice9R s54 54 54 18 326 1296 := certify9R (by decide +kernel)
private theorem run54_18 : Slice9R s54 54 54 18 0 1296 := (link9R (link9R (link9R u54_18_0 (link9R u54_18_1 u54_18_2)) (link9R u54_18_3 (link9R u54_18_4 u54_18_5))) (link9R (link9R u54_18_6 (link9R u54_18_7 u54_18_8)) (link9R u54_18_9 (link9R u54_18_10 u54_18_11))))
private theorem u54_19_0 : Slice9R s54 54 54 19 0 9 := certify9R (by decide +kernel)
private theorem u54_19_1 : Slice9R s54 54 54 19 9 12 := certify9R (by decide +kernel)
private theorem u54_19_2 : Slice9R s54 54 54 19 12 43 := certify9R (by decide +kernel)
private theorem u54_19_3 : Slice9R s54 54 54 19 43 46 := certify9R (by decide +kernel)
private theorem u54_19_4 : Slice9R s54 54 54 19 46 77 := certify9R (by decide +kernel)
private theorem u54_19_5 : Slice9R s54 54 54 19 77 81 := certify9R (by decide +kernel)
private theorem u54_19_6 : Slice9R s54 54 54 19 81 114 := certify9R (by decide +kernel)
private theorem u54_19_7 : Slice9R s54 54 54 19 114 149 := certify9R (by decide +kernel)
private theorem u54_19_8 : Slice9R s54 54 54 19 149 254 := certify9R (by decide +kernel)
private theorem u54_19_9 : Slice9R s54 54 54 19 254 1296 := certify9R (by decide +kernel)
private theorem run54_19 : Slice9R s54 54 54 19 0 1296 := (link9R (link9R (link9R u54_19_0 u54_19_1) (link9R u54_19_2 (link9R u54_19_3 u54_19_4))) (link9R (link9R u54_19_5 u54_19_6) (link9R u54_19_7 (link9R u54_19_8 u54_19_9))))
private theorem u54_20_0 : Slice9R s54 54 54 20 0 8 := certify9R (by decide +kernel)
private theorem u54_20_1 : Slice9R s54 54 54 20 8 11 := certify9R (by decide +kernel)
private theorem u54_20_2 : Slice9R s54 54 54 20 11 43 := certify9R (by decide +kernel)
private theorem u54_20_3 : Slice9R s54 54 54 20 43 46 := certify9R (by decide +kernel)
private theorem u54_20_4 : Slice9R s54 54 54 20 46 78 := certify9R (by decide +kernel)
private theorem u54_20_5 : Slice9R s54 54 54 20 78 112 := certify9R (by decide +kernel)
private theorem u54_20_6 : Slice9R s54 54 54 20 112 182 := certify9R (by decide +kernel)
private theorem u54_20_7 : Slice9R s54 54 54 20 182 360 := certify9R (by decide +kernel)
private theorem u54_20_8 : Slice9R s54 54 54 20 360 1296 := certify9R (by decide +kernel)
private theorem run54_20 : Slice9R s54 54 54 20 0 1296 := (link9R (link9R (link9R u54_20_0 u54_20_1) (link9R u54_20_2 u54_20_3)) (link9R (link9R u54_20_4 u54_20_5) (link9R u54_20_6 (link9R u54_20_7 u54_20_8))))
private theorem u54_21_0 : Slice9R s54 54 54 21 0 8 := certify9R (by decide +kernel)
private theorem u54_21_1 : Slice9R s54 54 54 21 8 11 := certify9R (by decide +kernel)
private theorem u54_21_2 : Slice9R s54 54 54 21 11 42 := certify9R (by decide +kernel)
private theorem u54_21_3 : Slice9R s54 54 54 21 42 45 := certify9R (by decide +kernel)
private theorem u54_21_4 : Slice9R s54 54 54 21 45 78 := certify9R (by decide +kernel)
private theorem u54_21_5 : Slice9R s54 54 54 21 78 113 := certify9R (by decide +kernel)
private theorem u54_21_6 : Slice9R s54 54 54 21 113 254 := certify9R (by decide +kernel)
private theorem u54_21_7 : Slice9R s54 54 54 21 254 1296 := certify9R (by decide +kernel)
private theorem run54_21 : Slice9R s54 54 54 21 0 1296 := (link9R (link9R (link9R u54_21_0 u54_21_1) (link9R u54_21_2 u54_21_3)) (link9R (link9R u54_21_4 u54_21_5) (link9R u54_21_6 u54_21_7)))
private theorem u54_22_0 : Slice9R s54 54 54 22 0 8 := certify9R (by decide +kernel)
private theorem u54_22_1 : Slice9R s54 54 54 22 8 37 := certify9R (by decide +kernel)
private theorem u54_22_2 : Slice9R s54 54 54 22 37 44 := certify9R (by decide +kernel)
private theorem u54_22_3 : Slice9R s54 54 54 22 44 78 := certify9R (by decide +kernel)
private theorem u54_22_4 : Slice9R s54 54 54 22 78 182 := certify9R (by decide +kernel)
private theorem u54_22_5 : Slice9R s54 54 54 22 182 1296 := certify9R (by decide +kernel)
private theorem run54_22 : Slice9R s54 54 54 22 0 1296 := (link9R (link9R u54_22_0 (link9R u54_22_1 u54_22_2)) (link9R u54_22_3 (link9R u54_22_4 u54_22_5)))
private theorem u54_23_0 : Slice9R s54 54 54 23 0 8 := certify9R (by decide +kernel)
private theorem u54_23_1 : Slice9R s54 54 54 23 8 41 := certify9R (by decide +kernel)
private theorem u54_23_2 : Slice9R s54 54 54 23 41 76 := certify9R (by decide +kernel)
private theorem u54_23_3 : Slice9R s54 54 54 23 76 252 := certify9R (by decide +kernel)
private theorem u54_23_4 : Slice9R s54 54 54 23 252 1296 := certify9R (by decide +kernel)
private theorem run54_23 : Slice9R s54 54 54 23 0 1296 := (link9R (link9R u54_23_0 u54_23_1) (link9R u54_23_2 (link9R u54_23_3 u54_23_4)))
private theorem u54_24_0 : Slice9R s54 54 54 24 0 8 := certify9R (by decide +kernel)
private theorem u54_24_1 : Slice9R s54 54 54 24 8 42 := certify9R (by decide +kernel)
private theorem u54_24_2 : Slice9R s54 54 54 24 42 181 := certify9R (by decide +kernel)
private theorem u54_24_3 : Slice9R s54 54 54 24 181 1296 := certify9R (by decide +kernel)
private theorem run54_24 : Slice9R s54 54 54 24 0 1296 := (link9R (link9R u54_24_0 u54_24_1) (link9R u54_24_2 u54_24_3))
private theorem u54_25_0 : Slice9R s54 54 54 25 0 7 := certify9R (by decide +kernel)
private theorem u54_25_1 : Slice9R s54 54 54 25 7 75 := certify9R (by decide +kernel)
private theorem u54_25_2 : Slice9R s54 54 54 25 75 1296 := certify9R (by decide +kernel)
private theorem run54_25 : Slice9R s54 54 54 25 0 1296 := (link9R u54_25_0 (link9R u54_25_1 u54_25_2))
private theorem u54_26_0 : Slice9R s54 54 54 26 0 39 := certify9R (by decide +kernel)
private theorem u54_26_1 : Slice9R s54 54 54 26 39 1296 := certify9R (by decide +kernel)
private theorem run54_26 : Slice9R s54 54 54 26 0 1296 := (link9R u54_26_0 u54_26_1)
private theorem u54_27_0 : Slice9R s54 54 54 27 0 180 := certify9R (by decide +kernel)
private theorem u54_27_1 : Slice9R s54 54 54 27 180 1296 := certify9R (by decide +kernel)
private theorem run54_27 : Slice9R s54 54 54 27 0 1296 := (link9R u54_27_0 u54_27_1)
private theorem u54_28_0 : Slice9R s54 54 54 28 0 1296 := certify9R (by decide +kernel)
private theorem run54_28 : Slice9R s54 54 54 28 0 1296 := u54_28_0
private theorem u54_29_0 : Slice9R s54 54 54 29 0 1296 := certify9R (by decide +kernel)
private theorem run54_29 : Slice9R s54 54 54 29 0 1296 := u54_29_0
private theorem u54_30_0 : Slice9R s54 54 54 30 0 1296 := certify9R (by decide +kernel)
private theorem run54_30 : Slice9R s54 54 54 30 0 1296 := u54_30_0
private theorem u54_31_0 : Slice9R s54 54 54 31 0 1296 := certify9R (by decide +kernel)
private theorem run54_31 : Slice9R s54 54 54 31 0 1296 := u54_31_0
private theorem u54_32_0 : Slice9R s54 54 54 32 0 1296 := certify9R (by decide +kernel)
private theorem run54_32 : Slice9R s54 54 54 32 0 1296 := u54_32_0
theorem full54 : Full9R s54 54 54 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run54_7
  by_cases e8 : q = 8
  · subst q; exact run54_8
  by_cases e9 : q = 9
  · subst q; exact run54_9
  by_cases e10 : q = 10
  · subst q; exact run54_10
  by_cases e11 : q = 11
  · subst q; exact run54_11
  by_cases e12 : q = 12
  · subst q; exact run54_12
  by_cases e13 : q = 13
  · subst q; exact run54_13
  by_cases e14 : q = 14
  · subst q; exact run54_14
  by_cases e15 : q = 15
  · subst q; exact run54_15
  by_cases e16 : q = 16
  · subst q; exact run54_16
  by_cases e17 : q = 17
  · subst q; exact run54_17
  by_cases e18 : q = 18
  · subst q; exact run54_18
  by_cases e19 : q = 19
  · subst q; exact run54_19
  by_cases e20 : q = 20
  · subst q; exact run54_20
  by_cases e21 : q = 21
  · subst q; exact run54_21
  by_cases e22 : q = 22
  · subst q; exact run54_22
  by_cases e23 : q = 23
  · subst q; exact run54_23
  by_cases e24 : q = 24
  · subst q; exact run54_24
  by_cases e25 : q = 25
  · subst q; exact run54_25
  by_cases e26 : q = 26
  · subst q; exact run54_26
  by_cases e27 : q = 27
  · subst q; exact run54_27
  by_cases e28 : q = 28
  · subst q; exact run54_28
  by_cases e29 : q = 29
  · subst q; exact run54_29
  by_cases e30 : q = 30
  · subst q; exact run54_30
  by_cases e31 : q = 31
  · subst q; exact run54_31
  by_cases e32 : q = 32
  · subst q; exact run54_32
  omega
end E612.Odd.Keel.Low
