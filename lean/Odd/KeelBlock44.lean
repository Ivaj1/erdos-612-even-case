import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s44 : Stream := keelInput% 44 44 ".lake/keel/44-44.bin"
theorem grid44 : grid 44 = true := by decide +kernel
theorem page44 : pages s44 44 44 = true := by decide +kernel
theorem cap44 : SharpR s44 44 44 := by unfold SharpR; decide +kernel
private theorem u44_7_0 : Slice9R s44 44 44 7 0 1296 := certify9R (by decide +kernel)
private theorem run44_7 : Slice9R s44 44 44 7 0 1296 := u44_7_0
private theorem u44_8_0 : Slice9R s44 44 44 8 0 1296 := certify9R (by decide +kernel)
private theorem run44_8 : Slice9R s44 44 44 8 0 1296 := u44_8_0
private theorem u44_9_0 : Slice9R s44 44 44 9 0 97 := certify9R (by decide +kernel)
private theorem u44_9_1 : Slice9R s44 44 44 9 97 1296 := certify9R (by decide +kernel)
private theorem run44_9 : Slice9R s44 44 44 9 0 1296 := (link9R u44_9_0 u44_9_1)
private theorem u44_10_0 : Slice9R s44 44 44 10 0 26 := certify9R (by decide +kernel)
private theorem u44_10_1 : Slice9R s44 44 44 10 26 57 := certify9R (by decide +kernel)
private theorem u44_10_2 : Slice9R s44 44 44 10 57 90 := certify9R (by decide +kernel)
private theorem u44_10_3 : Slice9R s44 44 44 10 90 126 := certify9R (by decide +kernel)
private theorem u44_10_4 : Slice9R s44 44 44 10 126 651 := certify9R (by decide +kernel)
private theorem u44_10_5 : Slice9R s44 44 44 10 651 1008 := certify9R (by decide +kernel)
private theorem u44_10_6 : Slice9R s44 44 44 10 1008 1296 := certify9R (by decide +kernel)
private theorem run44_10 : Slice9R s44 44 44 10 0 1296 := (link9R (link9R u44_10_0 (link9R u44_10_1 u44_10_2)) (link9R (link9R u44_10_3 u44_10_4) (link9R u44_10_5 u44_10_6)))
private theorem u44_11_0 : Slice9R s44 44 44 11 0 21 := certify9R (by decide +kernel)
private theorem u44_11_1 : Slice9R s44 44 44 11 21 26 := certify9R (by decide +kernel)
private theorem u44_11_2 : Slice9R s44 44 44 11 26 54 := certify9R (by decide +kernel)
private theorem u44_11_3 : Slice9R s44 44 44 11 54 59 := certify9R (by decide +kernel)
private theorem u44_11_4 : Slice9R s44 44 44 11 59 90 := certify9R (by decide +kernel)
private theorem u44_11_5 : Slice9R s44 44 44 11 90 123 := certify9R (by decide +kernel)
private theorem u44_11_6 : Slice9R s44 44 44 11 123 158 := certify9R (by decide +kernel)
private theorem u44_11_7 : Slice9R s44 44 44 11 158 578 := certify9R (by decide +kernel)
private theorem u44_11_8 : Slice9R s44 44 44 11 578 829 := certify9R (by decide +kernel)
private theorem u44_11_9 : Slice9R s44 44 44 11 829 1296 := certify9R (by decide +kernel)
private theorem run44_11 : Slice9R s44 44 44 11 0 1296 := (link9R (link9R (link9R u44_11_0 u44_11_1) (link9R u44_11_2 (link9R u44_11_3 u44_11_4))) (link9R (link9R u44_11_5 u44_11_6) (link9R u44_11_7 (link9R u44_11_8 u44_11_9))))
private theorem u44_12_0 : Slice9R s44 44 44 12 0 18 := certify9R (by decide +kernel)
private theorem u44_12_1 : Slice9R s44 44 44 12 18 22 := certify9R (by decide +kernel)
private theorem u44_12_2 : Slice9R s44 44 44 12 22 50 := certify9R (by decide +kernel)
private theorem u44_12_3 : Slice9R s44 44 44 12 50 54 := certify9R (by decide +kernel)
private theorem u44_12_4 : Slice9R s44 44 44 12 54 84 := certify9R (by decide +kernel)
private theorem u44_12_5 : Slice9R s44 44 44 12 84 88 := certify9R (by decide +kernel)
private theorem u44_12_6 : Slice9R s44 44 44 12 88 119 := certify9R (by decide +kernel)
private theorem u44_12_7 : Slice9R s44 44 44 12 119 124 := certify9R (by decide +kernel)
private theorem u44_12_8 : Slice9R s44 44 44 12 124 190 := certify9R (by decide +kernel)
private theorem u44_12_9 : Slice9R s44 44 44 12 190 540 := certify9R (by decide +kernel)
private theorem u44_12_10 : Slice9R s44 44 44 12 540 864 := certify9R (by decide +kernel)
private theorem u44_12_11 : Slice9R s44 44 44 12 864 1296 := certify9R (by decide +kernel)
private theorem run44_12 : Slice9R s44 44 44 12 0 1296 := (link9R (link9R (link9R u44_12_0 (link9R u44_12_1 u44_12_2)) (link9R u44_12_3 (link9R u44_12_4 u44_12_5))) (link9R (link9R u44_12_6 (link9R u44_12_7 u44_12_8)) (link9R u44_12_9 (link9R u44_12_10 u44_12_11))))
private theorem u44_13_0 : Slice9R s44 44 44 13 0 16 := certify9R (by decide +kernel)
private theorem u44_13_1 : Slice9R s44 44 44 13 16 19 := certify9R (by decide +kernel)
private theorem u44_13_2 : Slice9R s44 44 44 13 19 22 := certify9R (by decide +kernel)
private theorem u44_13_3 : Slice9R s44 44 44 13 22 51 := certify9R (by decide +kernel)
private theorem u44_13_4 : Slice9R s44 44 44 13 51 54 := certify9R (by decide +kernel)
private theorem u44_13_5 : Slice9R s44 44 44 13 54 85 := certify9R (by decide +kernel)
private theorem u44_13_6 : Slice9R s44 44 44 13 85 88 := certify9R (by decide +kernel)
private theorem u44_13_7 : Slice9R s44 44 44 13 88 121 := certify9R (by decide +kernel)
private theorem u44_13_8 : Slice9R s44 44 44 13 121 189 := certify9R (by decide +kernel)
private theorem u44_13_9 : Slice9R s44 44 44 13 189 433 := certify9R (by decide +kernel)
private theorem u44_13_10 : Slice9R s44 44 44 13 433 649 := certify9R (by decide +kernel)
private theorem u44_13_11 : Slice9R s44 44 44 13 649 1296 := certify9R (by decide +kernel)
private theorem run44_13 : Slice9R s44 44 44 13 0 1296 := (link9R (link9R (link9R u44_13_0 (link9R u44_13_1 u44_13_2)) (link9R u44_13_3 (link9R u44_13_4 u44_13_5))) (link9R (link9R u44_13_6 (link9R u44_13_7 u44_13_8)) (link9R u44_13_9 (link9R u44_13_10 u44_13_11))))
private theorem u44_14_0 : Slice9R s44 44 44 14 0 14 := certify9R (by decide +kernel)
private theorem u44_14_1 : Slice9R s44 44 44 14 14 17 := certify9R (by decide +kernel)
private theorem u44_14_2 : Slice9R s44 44 44 14 17 20 := certify9R (by decide +kernel)
private theorem u44_14_3 : Slice9R s44 44 44 14 20 48 := certify9R (by decide +kernel)
private theorem u44_14_4 : Slice9R s44 44 44 14 48 51 := certify9R (by decide +kernel)
private theorem u44_14_5 : Slice9R s44 44 44 14 51 80 := certify9R (by decide +kernel)
private theorem u44_14_6 : Slice9R s44 44 44 14 80 85 := certify9R (by decide +kernel)
private theorem u44_14_7 : Slice9R s44 44 44 14 85 117 := certify9R (by decide +kernel)
private theorem u44_14_8 : Slice9R s44 44 44 14 117 149 := certify9R (by decide +kernel)
private theorem u44_14_9 : Slice9R s44 44 44 14 149 186 := certify9R (by decide +kernel)
private theorem u44_14_10 : Slice9R s44 44 44 14 186 256 := certify9R (by decide +kernel)
private theorem u44_14_11 : Slice9R s44 44 44 14 256 362 := certify9R (by decide +kernel)
private theorem u44_14_12 : Slice9R s44 44 44 14 362 506 := certify9R (by decide +kernel)
private theorem u44_14_13 : Slice9R s44 44 44 14 506 1296 := certify9R (by decide +kernel)
private theorem run44_14 : Slice9R s44 44 44 14 0 1296 := (link9R (link9R (link9R u44_14_0 (link9R u44_14_1 u44_14_2)) (link9R (link9R u44_14_3 u44_14_4) (link9R u44_14_5 u44_14_6))) (link9R (link9R u44_14_7 (link9R u44_14_8 u44_14_9)) (link9R (link9R u44_14_10 u44_14_11) (link9R u44_14_12 u44_14_13))))
private theorem u44_15_0 : Slice9R s44 44 44 15 0 12 := certify9R (by decide +kernel)
private theorem u44_15_1 : Slice9R s44 44 44 15 12 15 := certify9R (by decide +kernel)
private theorem u44_15_2 : Slice9R s44 44 44 15 15 18 := certify9R (by decide +kernel)
private theorem u44_15_3 : Slice9R s44 44 44 15 18 46 := certify9R (by decide +kernel)
private theorem u44_15_4 : Slice9R s44 44 44 15 46 49 := certify9R (by decide +kernel)
private theorem u44_15_5 : Slice9R s44 44 44 15 49 78 := certify9R (by decide +kernel)
private theorem u44_15_6 : Slice9R s44 44 44 15 78 83 := certify9R (by decide +kernel)
private theorem u44_15_7 : Slice9R s44 44 44 15 83 114 := certify9R (by decide +kernel)
private theorem u44_15_8 : Slice9R s44 44 44 15 114 119 := certify9R (by decide +kernel)
private theorem u44_15_9 : Slice9R s44 44 44 15 119 153 := certify9R (by decide +kernel)
private theorem u44_15_10 : Slice9R s44 44 44 15 153 220 := certify9R (by decide +kernel)
private theorem u44_15_11 : Slice9R s44 44 44 15 220 326 := certify9R (by decide +kernel)
private theorem u44_15_12 : Slice9R s44 44 44 15 326 470 := certify9R (by decide +kernel)
private theorem u44_15_13 : Slice9R s44 44 44 15 470 1296 := certify9R (by decide +kernel)
private theorem run44_15 : Slice9R s44 44 44 15 0 1296 := (link9R (link9R (link9R u44_15_0 (link9R u44_15_1 u44_15_2)) (link9R (link9R u44_15_3 u44_15_4) (link9R u44_15_5 u44_15_6))) (link9R (link9R u44_15_7 (link9R u44_15_8 u44_15_9)) (link9R (link9R u44_15_10 u44_15_11) (link9R u44_15_12 u44_15_13))))
private theorem u44_16_0 : Slice9R s44 44 44 16 0 11 := certify9R (by decide +kernel)
private theorem u44_16_1 : Slice9R s44 44 44 16 11 14 := certify9R (by decide +kernel)
private theorem u44_16_2 : Slice9R s44 44 44 16 14 42 := certify9R (by decide +kernel)
private theorem u44_16_3 : Slice9R s44 44 44 16 42 47 := certify9R (by decide +kernel)
private theorem u44_16_4 : Slice9R s44 44 44 16 47 77 := certify9R (by decide +kernel)
private theorem u44_16_5 : Slice9R s44 44 44 16 77 82 := certify9R (by decide +kernel)
private theorem u44_16_6 : Slice9R s44 44 44 16 82 113 := certify9R (by decide +kernel)
private theorem u44_16_7 : Slice9R s44 44 44 16 113 118 := certify9R (by decide +kernel)
private theorem u44_16_8 : Slice9R s44 44 44 16 118 152 := certify9R (by decide +kernel)
private theorem u44_16_9 : Slice9R s44 44 44 16 152 221 := certify9R (by decide +kernel)
private theorem u44_16_10 : Slice9R s44 44 44 16 221 327 := certify9R (by decide +kernel)
private theorem u44_16_11 : Slice9R s44 44 44 16 327 1296 := certify9R (by decide +kernel)
private theorem run44_16 : Slice9R s44 44 44 16 0 1296 := (link9R (link9R (link9R u44_16_0 (link9R u44_16_1 u44_16_2)) (link9R u44_16_3 (link9R u44_16_4 u44_16_5))) (link9R (link9R u44_16_6 (link9R u44_16_7 u44_16_8)) (link9R u44_16_9 (link9R u44_16_10 u44_16_11))))
private theorem u44_17_0 : Slice9R s44 44 44 17 0 10 := certify9R (by decide +kernel)
private theorem u44_17_1 : Slice9R s44 44 44 17 10 13 := certify9R (by decide +kernel)
private theorem u44_17_2 : Slice9R s44 44 44 17 13 43 := certify9R (by decide +kernel)
private theorem u44_17_3 : Slice9R s44 44 44 17 43 47 := certify9R (by decide +kernel)
private theorem u44_17_4 : Slice9R s44 44 44 17 47 77 := certify9R (by decide +kernel)
private theorem u44_17_5 : Slice9R s44 44 44 17 77 82 := certify9R (by decide +kernel)
private theorem u44_17_6 : Slice9R s44 44 44 17 82 115 := certify9R (by decide +kernel)
private theorem u44_17_7 : Slice9R s44 44 44 17 115 150 := certify9R (by decide +kernel)
private theorem u44_17_8 : Slice9R s44 44 44 17 150 220 := certify9R (by decide +kernel)
private theorem u44_17_9 : Slice9R s44 44 44 17 220 361 := certify9R (by decide +kernel)
private theorem u44_17_10 : Slice9R s44 44 44 17 361 1296 := certify9R (by decide +kernel)
private theorem run44_17 : Slice9R s44 44 44 17 0 1296 := (link9R (link9R (link9R u44_17_0 u44_17_1) (link9R u44_17_2 (link9R u44_17_3 u44_17_4))) (link9R (link9R u44_17_5 (link9R u44_17_6 u44_17_7)) (link9R u44_17_8 (link9R u44_17_9 u44_17_10))))
private theorem u44_18_0 : Slice9R s44 44 44 18 0 10 := certify9R (by decide +kernel)
private theorem u44_18_1 : Slice9R s44 44 44 18 10 13 := certify9R (by decide +kernel)
private theorem u44_18_2 : Slice9R s44 44 44 18 13 44 := certify9R (by decide +kernel)
private theorem u44_18_3 : Slice9R s44 44 44 18 44 47 := certify9R (by decide +kernel)
private theorem u44_18_4 : Slice9R s44 44 44 18 47 78 := certify9R (by decide +kernel)
private theorem u44_18_5 : Slice9R s44 44 44 18 78 82 := certify9R (by decide +kernel)
private theorem u44_18_6 : Slice9R s44 44 44 18 82 116 := certify9R (by decide +kernel)
private theorem u44_18_7 : Slice9R s44 44 44 18 116 184 := certify9R (by decide +kernel)
private theorem u44_18_8 : Slice9R s44 44 44 18 184 325 := certify9R (by decide +kernel)
private theorem u44_18_9 : Slice9R s44 44 44 18 325 1296 := certify9R (by decide +kernel)
private theorem run44_18 : Slice9R s44 44 44 18 0 1296 := (link9R (link9R (link9R u44_18_0 u44_18_1) (link9R u44_18_2 (link9R u44_18_3 u44_18_4))) (link9R (link9R u44_18_5 u44_18_6) (link9R u44_18_7 (link9R u44_18_8 u44_18_9))))
private theorem u44_19_0 : Slice9R s44 44 44 19 0 9 := certify9R (by decide +kernel)
private theorem u44_19_1 : Slice9R s44 44 44 19 9 12 := certify9R (by decide +kernel)
private theorem u44_19_2 : Slice9R s44 44 44 19 12 44 := certify9R (by decide +kernel)
private theorem u44_19_3 : Slice9R s44 44 44 19 44 47 := certify9R (by decide +kernel)
private theorem u44_19_4 : Slice9R s44 44 44 19 47 80 := certify9R (by decide +kernel)
private theorem u44_19_5 : Slice9R s44 44 44 19 80 114 := certify9R (by decide +kernel)
private theorem u44_19_6 : Slice9R s44 44 44 19 114 183 := certify9R (by decide +kernel)
private theorem u44_19_7 : Slice9R s44 44 44 19 183 360 := certify9R (by decide +kernel)
private theorem u44_19_8 : Slice9R s44 44 44 19 360 1296 := certify9R (by decide +kernel)
private theorem run44_19 : Slice9R s44 44 44 19 0 1296 := (link9R (link9R (link9R u44_19_0 u44_19_1) (link9R u44_19_2 u44_19_3)) (link9R (link9R u44_19_4 u44_19_5) (link9R u44_19_6 (link9R u44_19_7 u44_19_8))))
private theorem u44_20_0 : Slice9R s44 44 44 20 0 9 := certify9R (by decide +kernel)
private theorem u44_20_1 : Slice9R s44 44 44 20 9 12 := certify9R (by decide +kernel)
private theorem u44_20_2 : Slice9R s44 44 44 20 12 44 := certify9R (by decide +kernel)
private theorem u44_20_3 : Slice9R s44 44 44 20 44 76 := certify9R (by decide +kernel)
private theorem u44_20_4 : Slice9R s44 44 44 20 76 111 := certify9R (by decide +kernel)
private theorem u44_20_5 : Slice9R s44 44 44 20 111 183 := certify9R (by decide +kernel)
private theorem u44_20_6 : Slice9R s44 44 44 20 183 1296 := certify9R (by decide +kernel)
private theorem run44_20 : Slice9R s44 44 44 20 0 1296 := (link9R (link9R u44_20_0 (link9R u44_20_1 u44_20_2)) (link9R (link9R u44_20_3 u44_20_4) (link9R u44_20_5 u44_20_6)))
private theorem u44_21_0 : Slice9R s44 44 44 21 0 9 := certify9R (by decide +kernel)
private theorem u44_21_1 : Slice9R s44 44 44 21 9 40 := certify9R (by decide +kernel)
private theorem u44_21_2 : Slice9R s44 44 44 21 40 45 := certify9R (by decide +kernel)
private theorem u44_21_3 : Slice9R s44 44 44 21 45 79 := certify9R (by decide +kernel)
private theorem u44_21_4 : Slice9R s44 44 44 21 79 182 := certify9R (by decide +kernel)
private theorem u44_21_5 : Slice9R s44 44 44 21 182 1296 := certify9R (by decide +kernel)
private theorem run44_21 : Slice9R s44 44 44 21 0 1296 := (link9R (link9R u44_21_0 (link9R u44_21_1 u44_21_2)) (link9R u44_21_3 (link9R u44_21_4 u44_21_5)))
private theorem u44_22_0 : Slice9R s44 44 44 22 0 9 := certify9R (by decide +kernel)
private theorem u44_22_1 : Slice9R s44 44 44 22 9 42 := certify9R (by decide +kernel)
private theorem u44_22_2 : Slice9R s44 44 44 22 42 77 := certify9R (by decide +kernel)
private theorem u44_22_3 : Slice9R s44 44 44 22 77 182 := certify9R (by decide +kernel)
private theorem u44_22_4 : Slice9R s44 44 44 22 182 1296 := certify9R (by decide +kernel)
private theorem run44_22 : Slice9R s44 44 44 22 0 1296 := (link9R (link9R u44_22_0 u44_22_1) (link9R u44_22_2 (link9R u44_22_3 u44_22_4)))
private theorem u44_23_0 : Slice9R s44 44 44 23 0 9 := certify9R (by decide +kernel)
private theorem u44_23_1 : Slice9R s44 44 44 23 9 43 := certify9R (by decide +kernel)
private theorem u44_23_2 : Slice9R s44 44 44 23 43 146 := certify9R (by decide +kernel)
private theorem u44_23_3 : Slice9R s44 44 44 23 146 1296 := certify9R (by decide +kernel)
private theorem run44_23 : Slice9R s44 44 44 23 0 1296 := (link9R (link9R u44_23_0 u44_23_1) (link9R u44_23_2 u44_23_3))
private theorem u44_24_0 : Slice9R s44 44 44 24 0 8 := certify9R (by decide +kernel)
private theorem u44_24_1 : Slice9R s44 44 44 24 8 75 := certify9R (by decide +kernel)
private theorem u44_24_2 : Slice9R s44 44 44 24 75 1296 := certify9R (by decide +kernel)
private theorem run44_24 : Slice9R s44 44 44 24 0 1296 := (link9R u44_24_0 (link9R u44_24_1 u44_24_2))
private theorem u44_25_0 : Slice9R s44 44 44 25 0 40 := certify9R (by decide +kernel)
private theorem u44_25_1 : Slice9R s44 44 44 25 40 1296 := certify9R (by decide +kernel)
private theorem run44_25 : Slice9R s44 44 44 25 0 1296 := (link9R u44_25_0 u44_25_1)
private theorem u44_26_0 : Slice9R s44 44 44 26 0 72 := certify9R (by decide +kernel)
private theorem u44_26_1 : Slice9R s44 44 44 26 72 1296 := certify9R (by decide +kernel)
private theorem run44_26 : Slice9R s44 44 44 26 0 1296 := (link9R u44_26_0 u44_26_1)
private theorem u44_27_0 : Slice9R s44 44 44 27 0 1296 := certify9R (by decide +kernel)
private theorem run44_27 : Slice9R s44 44 44 27 0 1296 := u44_27_0
private theorem u44_28_0 : Slice9R s44 44 44 28 0 1296 := certify9R (by decide +kernel)
private theorem run44_28 : Slice9R s44 44 44 28 0 1296 := u44_28_0
private theorem u44_29_0 : Slice9R s44 44 44 29 0 1296 := certify9R (by decide +kernel)
private theorem run44_29 : Slice9R s44 44 44 29 0 1296 := u44_29_0
private theorem u44_30_0 : Slice9R s44 44 44 30 0 1296 := certify9R (by decide +kernel)
private theorem run44_30 : Slice9R s44 44 44 30 0 1296 := u44_30_0
private theorem u44_31_0 : Slice9R s44 44 44 31 0 1296 := certify9R (by decide +kernel)
private theorem run44_31 : Slice9R s44 44 44 31 0 1296 := u44_31_0
private theorem u44_32_0 : Slice9R s44 44 44 32 0 1296 := certify9R (by decide +kernel)
private theorem run44_32 : Slice9R s44 44 44 32 0 1296 := u44_32_0
theorem full44 : Full9R s44 44 44 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run44_7
  by_cases e8 : q = 8
  · subst q; exact run44_8
  by_cases e9 : q = 9
  · subst q; exact run44_9
  by_cases e10 : q = 10
  · subst q; exact run44_10
  by_cases e11 : q = 11
  · subst q; exact run44_11
  by_cases e12 : q = 12
  · subst q; exact run44_12
  by_cases e13 : q = 13
  · subst q; exact run44_13
  by_cases e14 : q = 14
  · subst q; exact run44_14
  by_cases e15 : q = 15
  · subst q; exact run44_15
  by_cases e16 : q = 16
  · subst q; exact run44_16
  by_cases e17 : q = 17
  · subst q; exact run44_17
  by_cases e18 : q = 18
  · subst q; exact run44_18
  by_cases e19 : q = 19
  · subst q; exact run44_19
  by_cases e20 : q = 20
  · subst q; exact run44_20
  by_cases e21 : q = 21
  · subst q; exact run44_21
  by_cases e22 : q = 22
  · subst q; exact run44_22
  by_cases e23 : q = 23
  · subst q; exact run44_23
  by_cases e24 : q = 24
  · subst q; exact run44_24
  by_cases e25 : q = 25
  · subst q; exact run44_25
  by_cases e26 : q = 26
  · subst q; exact run44_26
  by_cases e27 : q = 27
  · subst q; exact run44_27
  by_cases e28 : q = 28
  · subst q; exact run44_28
  by_cases e29 : q = 29
  · subst q; exact run44_29
  by_cases e30 : q = 30
  · subst q; exact run44_30
  by_cases e31 : q = 31
  · subst q; exact run44_31
  by_cases e32 : q = 32
  · subst q; exact run44_32
  omega
end E612.Odd.Keel.Low
