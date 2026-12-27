import Odd.KeelLow

namespace E612.Odd.Keel.Low
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 4096
noncomputable def s64 : Stream := keelInput% 64 64 ".lake/keel/64-64.bin"
theorem grid64 : grid 64 = true := by decide +kernel
theorem page64 : pages s64 64 64 = true := by decide +kernel
theorem cap64 : SharpR s64 64 64 := by unfold SharpR; decide +kernel
private theorem u64_7_0 : Slice9R s64 64 64 7 0 1296 := certify9R (by decide +kernel)
private theorem run64_7 : Slice9R s64 64 64 7 0 1296 := u64_7_0
private theorem u64_8_0 : Slice9R s64 64 64 8 0 1296 := certify9R (by decide +kernel)
private theorem run64_8 : Slice9R s64 64 64 8 0 1296 := u64_8_0
private theorem u64_9_0 : Slice9R s64 64 64 9 0 60 := certify9R (by decide +kernel)
private theorem u64_9_1 : Slice9R s64 64 64 9 60 130 := certify9R (by decide +kernel)
private theorem u64_9_2 : Slice9R s64 64 64 9 130 1296 := certify9R (by decide +kernel)
private theorem run64_9 : Slice9R s64 64 64 9 0 1296 := (link9R u64_9_0 (link9R u64_9_1 u64_9_2))
private theorem u64_10_0 : Slice9R s64 64 64 10 0 24 := certify9R (by decide +kernel)
private theorem u64_10_1 : Slice9R s64 64 64 10 24 28 := certify9R (by decide +kernel)
private theorem u64_10_2 : Slice9R s64 64 64 10 28 57 := certify9R (by decide +kernel)
private theorem u64_10_3 : Slice9R s64 64 64 10 57 61 := certify9R (by decide +kernel)
private theorem u64_10_4 : Slice9R s64 64 64 10 61 92 := certify9R (by decide +kernel)
private theorem u64_10_5 : Slice9R s64 64 64 10 92 125 := certify9R (by decide +kernel)
private theorem u64_10_6 : Slice9R s64 64 64 10 125 161 := certify9R (by decide +kernel)
private theorem u64_10_7 : Slice9R s64 64 64 10 161 723 := certify9R (by decide +kernel)
private theorem u64_10_8 : Slice9R s64 64 64 10 723 1296 := certify9R (by decide +kernel)
private theorem run64_10 : Slice9R s64 64 64 10 0 1296 := (link9R (link9R (link9R u64_10_0 u64_10_1) (link9R u64_10_2 u64_10_3)) (link9R (link9R u64_10_4 u64_10_5) (link9R u64_10_6 (link9R u64_10_7 u64_10_8))))
private theorem u64_11_0 : Slice9R s64 64 64 11 0 19 := certify9R (by decide +kernel)
private theorem u64_11_1 : Slice9R s64 64 64 11 19 22 := certify9R (by decide +kernel)
private theorem u64_11_2 : Slice9R s64 64 64 11 22 25 := certify9R (by decide +kernel)
private theorem u64_11_3 : Slice9R s64 64 64 11 25 51 := certify9R (by decide +kernel)
private theorem u64_11_4 : Slice9R s64 64 64 11 51 55 := certify9R (by decide +kernel)
private theorem u64_11_5 : Slice9R s64 64 64 11 55 58 := certify9R (by decide +kernel)
private theorem u64_11_6 : Slice9R s64 64 64 11 58 87 := certify9R (by decide +kernel)
private theorem u64_11_7 : Slice9R s64 64 64 11 87 91 := certify9R (by decide +kernel)
private theorem u64_11_8 : Slice9R s64 64 64 11 91 122 := certify9R (by decide +kernel)
private theorem u64_11_9 : Slice9R s64 64 64 11 122 126 := certify9R (by decide +kernel)
private theorem u64_11_10 : Slice9R s64 64 64 11 126 159 := certify9R (by decide +kernel)
private theorem u64_11_11 : Slice9R s64 64 64 11 159 544 := certify9R (by decide +kernel)
private theorem u64_11_12 : Slice9R s64 64 64 11 544 721 := certify9R (by decide +kernel)
private theorem u64_11_13 : Slice9R s64 64 64 11 721 1296 := certify9R (by decide +kernel)
private theorem run64_11 : Slice9R s64 64 64 11 0 1296 := (link9R (link9R (link9R u64_11_0 (link9R u64_11_1 u64_11_2)) (link9R (link9R u64_11_3 u64_11_4) (link9R u64_11_5 u64_11_6))) (link9R (link9R u64_11_7 (link9R u64_11_8 u64_11_9)) (link9R (link9R u64_11_10 u64_11_11) (link9R u64_11_12 u64_11_13))))
private theorem u64_12_0 : Slice9R s64 64 64 12 0 17 := certify9R (by decide +kernel)
private theorem u64_12_1 : Slice9R s64 64 64 12 17 20 := certify9R (by decide +kernel)
private theorem u64_12_2 : Slice9R s64 64 64 12 20 23 := certify9R (by decide +kernel)
private theorem u64_12_3 : Slice9R s64 64 64 12 23 50 := certify9R (by decide +kernel)
private theorem u64_12_4 : Slice9R s64 64 64 12 50 53 := certify9R (by decide +kernel)
private theorem u64_12_5 : Slice9R s64 64 64 12 53 56 := certify9R (by decide +kernel)
private theorem u64_12_6 : Slice9R s64 64 64 12 56 85 := certify9R (by decide +kernel)
private theorem u64_12_7 : Slice9R s64 64 64 12 85 88 := certify9R (by decide +kernel)
private theorem u64_12_8 : Slice9R s64 64 64 12 88 119 := certify9R (by decide +kernel)
private theorem u64_12_9 : Slice9R s64 64 64 12 119 122 := certify9R (by decide +kernel)
private theorem u64_12_10 : Slice9R s64 64 64 12 122 154 := certify9R (by decide +kernel)
private theorem u64_12_11 : Slice9R s64 64 64 12 154 189 := certify9R (by decide +kernel)
private theorem u64_12_12 : Slice9R s64 64 64 12 189 470 := certify9R (by decide +kernel)
private theorem u64_12_13 : Slice9R s64 64 64 12 470 613 := certify9R (by decide +kernel)
private theorem u64_12_14 : Slice9R s64 64 64 12 613 1296 := certify9R (by decide +kernel)
private theorem run64_12 : Slice9R s64 64 64 12 0 1296 := (link9R (link9R (link9R u64_12_0 (link9R u64_12_1 u64_12_2)) (link9R (link9R u64_12_3 u64_12_4) (link9R u64_12_5 u64_12_6))) (link9R (link9R (link9R u64_12_7 u64_12_8) (link9R u64_12_9 u64_12_10)) (link9R (link9R u64_12_11 u64_12_12) (link9R u64_12_13 u64_12_14))))
private theorem u64_13_0 : Slice9R s64 64 64 13 0 15 := certify9R (by decide +kernel)
private theorem u64_13_1 : Slice9R s64 64 64 13 15 17 := certify9R (by decide +kernel)
private theorem u64_13_2 : Slice9R s64 64 64 13 17 19 := certify9R (by decide +kernel)
private theorem u64_13_3 : Slice9R s64 64 64 13 19 21 := certify9R (by decide +kernel)
private theorem u64_13_4 : Slice9R s64 64 64 13 21 48 := certify9R (by decide +kernel)
private theorem u64_13_5 : Slice9R s64 64 64 13 48 50 := certify9R (by decide +kernel)
private theorem u64_13_6 : Slice9R s64 64 64 13 50 52 := certify9R (by decide +kernel)
private theorem u64_13_7 : Slice9R s64 64 64 13 52 54 := certify9R (by decide +kernel)
private theorem u64_13_8 : Slice9R s64 64 64 13 54 83 := certify9R (by decide +kernel)
private theorem u64_13_9 : Slice9R s64 64 64 13 83 85 := certify9R (by decide +kernel)
private theorem u64_13_10 : Slice9R s64 64 64 13 85 87 := certify9R (by decide +kernel)
private theorem u64_13_11 : Slice9R s64 64 64 13 87 118 := certify9R (by decide +kernel)
private theorem u64_13_12 : Slice9R s64 64 64 13 118 121 := certify9R (by decide +kernel)
private theorem u64_13_13 : Slice9R s64 64 64 13 121 155 := certify9R (by decide +kernel)
private theorem u64_13_14 : Slice9R s64 64 64 13 155 258 := certify9R (by decide +kernel)
private theorem u64_13_15 : Slice9R s64 64 64 13 258 400 := certify9R (by decide +kernel)
private theorem u64_13_16 : Slice9R s64 64 64 13 400 576 := certify9R (by decide +kernel)
private theorem u64_13_17 : Slice9R s64 64 64 13 576 1296 := certify9R (by decide +kernel)
private theorem run64_13 : Slice9R s64 64 64 13 0 1296 := (link9R (link9R (link9R (link9R u64_13_0 u64_13_1) (link9R u64_13_2 u64_13_3)) (link9R (link9R u64_13_4 u64_13_5) (link9R u64_13_6 (link9R u64_13_7 u64_13_8)))) (link9R (link9R (link9R u64_13_9 u64_13_10) (link9R u64_13_11 u64_13_12)) (link9R (link9R u64_13_13 u64_13_14) (link9R u64_13_15 (link9R u64_13_16 u64_13_17)))))
private theorem u64_14_0 : Slice9R s64 64 64 14 0 12 := certify9R (by decide +kernel)
private theorem u64_14_1 : Slice9R s64 64 64 14 12 14 := certify9R (by decide +kernel)
private theorem u64_14_2 : Slice9R s64 64 64 14 14 16 := certify9R (by decide +kernel)
private theorem u64_14_3 : Slice9R s64 64 64 14 16 18 := certify9R (by decide +kernel)
private theorem u64_14_4 : Slice9R s64 64 64 14 18 20 := certify9R (by decide +kernel)
private theorem u64_14_5 : Slice9R s64 64 64 14 20 46 := certify9R (by decide +kernel)
private theorem u64_14_6 : Slice9R s64 64 64 14 46 48 := certify9R (by decide +kernel)
private theorem u64_14_7 : Slice9R s64 64 64 14 48 50 := certify9R (by decide +kernel)
private theorem u64_14_8 : Slice9R s64 64 64 14 50 52 := certify9R (by decide +kernel)
private theorem u64_14_9 : Slice9R s64 64 64 14 52 80 := certify9R (by decide +kernel)
private theorem u64_14_10 : Slice9R s64 64 64 14 80 83 := certify9R (by decide +kernel)
private theorem u64_14_11 : Slice9R s64 64 64 14 83 85 := certify9R (by decide +kernel)
private theorem u64_14_12 : Slice9R s64 64 64 14 85 115 := certify9R (by decide +kernel)
private theorem u64_14_13 : Slice9R s64 64 64 14 115 119 := certify9R (by decide +kernel)
private theorem u64_14_14 : Slice9R s64 64 64 14 119 151 := certify9R (by decide +kernel)
private theorem u64_14_15 : Slice9R s64 64 64 14 151 154 := certify9R (by decide +kernel)
private theorem u64_14_16 : Slice9R s64 64 64 14 154 188 := certify9R (by decide +kernel)
private theorem u64_14_17 : Slice9R s64 64 64 14 188 256 := certify9R (by decide +kernel)
private theorem u64_14_18 : Slice9R s64 64 64 14 256 327 := certify9R (by decide +kernel)
private theorem u64_14_19 : Slice9R s64 64 64 14 327 399 := certify9R (by decide +kernel)
private theorem u64_14_20 : Slice9R s64 64 64 14 399 577 := certify9R (by decide +kernel)
private theorem u64_14_21 : Slice9R s64 64 64 14 577 1296 := certify9R (by decide +kernel)
private theorem run64_14 : Slice9R s64 64 64 14 0 1296 := (link9R (link9R (link9R (link9R u64_14_0 u64_14_1) (link9R u64_14_2 (link9R u64_14_3 u64_14_4))) (link9R (link9R u64_14_5 (link9R u64_14_6 u64_14_7)) (link9R u64_14_8 (link9R u64_14_9 u64_14_10)))) (link9R (link9R (link9R u64_14_11 u64_14_12) (link9R u64_14_13 (link9R u64_14_14 u64_14_15))) (link9R (link9R u64_14_16 (link9R u64_14_17 u64_14_18)) (link9R u64_14_19 (link9R u64_14_20 u64_14_21)))))
private theorem u64_15_0 : Slice9R s64 64 64 15 0 11 := certify9R (by decide +kernel)
private theorem u64_15_1 : Slice9R s64 64 64 15 11 13 := certify9R (by decide +kernel)
private theorem u64_15_2 : Slice9R s64 64 64 15 13 15 := certify9R (by decide +kernel)
private theorem u64_15_3 : Slice9R s64 64 64 15 15 17 := certify9R (by decide +kernel)
private theorem u64_15_4 : Slice9R s64 64 64 15 17 42 := certify9R (by decide +kernel)
private theorem u64_15_5 : Slice9R s64 64 64 15 42 46 := certify9R (by decide +kernel)
private theorem u64_15_6 : Slice9R s64 64 64 15 46 48 := certify9R (by decide +kernel)
private theorem u64_15_7 : Slice9R s64 64 64 15 48 50 := certify9R (by decide +kernel)
private theorem u64_15_8 : Slice9R s64 64 64 15 50 77 := certify9R (by decide +kernel)
private theorem u64_15_9 : Slice9R s64 64 64 15 77 82 := certify9R (by decide +kernel)
private theorem u64_15_10 : Slice9R s64 64 64 15 82 84 := certify9R (by decide +kernel)
private theorem u64_15_11 : Slice9R s64 64 64 15 84 113 := certify9R (by decide +kernel)
private theorem u64_15_12 : Slice9R s64 64 64 15 113 117 := certify9R (by decide +kernel)
private theorem u64_15_13 : Slice9R s64 64 64 15 117 119 := certify9R (by decide +kernel)
private theorem u64_15_14 : Slice9R s64 64 64 15 119 151 := certify9R (by decide +kernel)
private theorem u64_15_15 : Slice9R s64 64 64 15 151 184 := certify9R (by decide +kernel)
private theorem u64_15_16 : Slice9R s64 64 64 15 184 220 := certify9R (by decide +kernel)
private theorem u64_15_17 : Slice9R s64 64 64 15 220 290 := certify9R (by decide +kernel)
private theorem u64_15_18 : Slice9R s64 64 64 15 290 362 := certify9R (by decide +kernel)
private theorem u64_15_19 : Slice9R s64 64 64 15 362 505 := certify9R (by decide +kernel)
private theorem u64_15_20 : Slice9R s64 64 64 15 505 1296 := certify9R (by decide +kernel)
private theorem run64_15 : Slice9R s64 64 64 15 0 1296 := (link9R (link9R (link9R (link9R u64_15_0 u64_15_1) (link9R u64_15_2 (link9R u64_15_3 u64_15_4))) (link9R (link9R u64_15_5 u64_15_6) (link9R u64_15_7 (link9R u64_15_8 u64_15_9)))) (link9R (link9R (link9R u64_15_10 u64_15_11) (link9R u64_15_12 (link9R u64_15_13 u64_15_14))) (link9R (link9R u64_15_15 (link9R u64_15_16 u64_15_17)) (link9R u64_15_18 (link9R u64_15_19 u64_15_20)))))
private theorem u64_16_0 : Slice9R s64 64 64 16 0 10 := certify9R (by decide +kernel)
private theorem u64_16_1 : Slice9R s64 64 64 16 10 12 := certify9R (by decide +kernel)
private theorem u64_16_2 : Slice9R s64 64 64 16 12 14 := certify9R (by decide +kernel)
private theorem u64_16_3 : Slice9R s64 64 64 16 14 16 := certify9R (by decide +kernel)
private theorem u64_16_4 : Slice9R s64 64 64 16 16 44 := certify9R (by decide +kernel)
private theorem u64_16_5 : Slice9R s64 64 64 16 44 47 := certify9R (by decide +kernel)
private theorem u64_16_6 : Slice9R s64 64 64 16 47 49 := certify9R (by decide +kernel)
private theorem u64_16_7 : Slice9R s64 64 64 16 49 79 := certify9R (by decide +kernel)
private theorem u64_16_8 : Slice9R s64 64 64 16 79 82 := certify9R (by decide +kernel)
private theorem u64_16_9 : Slice9R s64 64 64 16 82 84 := certify9R (by decide +kernel)
private theorem u64_16_10 : Slice9R s64 64 64 16 84 115 := certify9R (by decide +kernel)
private theorem u64_16_11 : Slice9R s64 64 64 16 115 118 := certify9R (by decide +kernel)
private theorem u64_16_12 : Slice9R s64 64 64 16 118 150 := certify9R (by decide +kernel)
private theorem u64_16_13 : Slice9R s64 64 64 16 150 184 := certify9R (by decide +kernel)
private theorem u64_16_14 : Slice9R s64 64 64 16 184 221 := certify9R (by decide +kernel)
private theorem u64_16_15 : Slice9R s64 64 64 16 221 292 := certify9R (by decide +kernel)
private theorem u64_16_16 : Slice9R s64 64 64 16 292 398 := certify9R (by decide +kernel)
private theorem u64_16_17 : Slice9R s64 64 64 16 398 1296 := certify9R (by decide +kernel)
private theorem run64_16 : Slice9R s64 64 64 16 0 1296 := (link9R (link9R (link9R (link9R u64_16_0 u64_16_1) (link9R u64_16_2 u64_16_3)) (link9R (link9R u64_16_4 u64_16_5) (link9R u64_16_6 (link9R u64_16_7 u64_16_8)))) (link9R (link9R (link9R u64_16_9 u64_16_10) (link9R u64_16_11 u64_16_12)) (link9R (link9R u64_16_13 u64_16_14) (link9R u64_16_15 (link9R u64_16_16 u64_16_17)))))
private theorem u64_17_0 : Slice9R s64 64 64 17 0 9 := certify9R (by decide +kernel)
private theorem u64_17_1 : Slice9R s64 64 64 17 9 11 := certify9R (by decide +kernel)
private theorem u64_17_2 : Slice9R s64 64 64 17 11 13 := certify9R (by decide +kernel)
private theorem u64_17_3 : Slice9R s64 64 64 17 13 40 := certify9R (by decide +kernel)
private theorem u64_17_4 : Slice9R s64 64 64 17 40 45 := certify9R (by decide +kernel)
private theorem u64_17_5 : Slice9R s64 64 64 17 45 47 := certify9R (by decide +kernel)
private theorem u64_17_6 : Slice9R s64 64 64 17 47 76 := certify9R (by decide +kernel)
private theorem u64_17_7 : Slice9R s64 64 64 17 76 80 := certify9R (by decide +kernel)
private theorem u64_17_8 : Slice9R s64 64 64 17 80 82 := certify9R (by decide +kernel)
private theorem u64_17_9 : Slice9R s64 64 64 17 82 112 := certify9R (by decide +kernel)
private theorem u64_17_10 : Slice9R s64 64 64 17 112 116 := certify9R (by decide +kernel)
private theorem u64_17_11 : Slice9R s64 64 64 17 116 148 := certify9R (by decide +kernel)
private theorem u64_17_12 : Slice9R s64 64 64 17 148 183 := certify9R (by decide +kernel)
private theorem u64_17_13 : Slice9R s64 64 64 17 183 254 := certify9R (by decide +kernel)
private theorem u64_17_14 : Slice9R s64 64 64 17 254 327 := certify9R (by decide +kernel)
private theorem u64_17_15 : Slice9R s64 64 64 17 327 1296 := certify9R (by decide +kernel)
private theorem run64_17 : Slice9R s64 64 64 17 0 1296 := (link9R (link9R (link9R (link9R u64_17_0 u64_17_1) (link9R u64_17_2 u64_17_3)) (link9R (link9R u64_17_4 u64_17_5) (link9R u64_17_6 u64_17_7))) (link9R (link9R (link9R u64_17_8 u64_17_9) (link9R u64_17_10 u64_17_11)) (link9R (link9R u64_17_12 u64_17_13) (link9R u64_17_14 u64_17_15))))
private theorem u64_18_0 : Slice9R s64 64 64 18 0 8 := certify9R (by decide +kernel)
private theorem u64_18_1 : Slice9R s64 64 64 18 8 10 := certify9R (by decide +kernel)
private theorem u64_18_2 : Slice9R s64 64 64 18 10 12 := certify9R (by decide +kernel)
private theorem u64_18_3 : Slice9R s64 64 64 18 12 40 := certify9R (by decide +kernel)
private theorem u64_18_4 : Slice9R s64 64 64 18 40 44 := certify9R (by decide +kernel)
private theorem u64_18_5 : Slice9R s64 64 64 18 44 46 := certify9R (by decide +kernel)
private theorem u64_18_6 : Slice9R s64 64 64 18 46 48 := certify9R (by decide +kernel)
private theorem u64_18_7 : Slice9R s64 64 64 18 48 78 := certify9R (by decide +kernel)
private theorem u64_18_8 : Slice9R s64 64 64 18 78 81 := certify9R (by decide +kernel)
private theorem u64_18_9 : Slice9R s64 64 64 18 81 112 := certify9R (by decide +kernel)
private theorem u64_18_10 : Slice9R s64 64 64 18 112 116 := certify9R (by decide +kernel)
private theorem u64_18_11 : Slice9R s64 64 64 18 116 150 := certify9R (by decide +kernel)
private theorem u64_18_12 : Slice9R s64 64 64 18 150 219 := certify9R (by decide +kernel)
private theorem u64_18_13 : Slice9R s64 64 64 18 219 291 := certify9R (by decide +kernel)
private theorem u64_18_14 : Slice9R s64 64 64 18 291 1296 := certify9R (by decide +kernel)
private theorem run64_18 : Slice9R s64 64 64 18 0 1296 := (link9R (link9R (link9R u64_18_0 (link9R u64_18_1 u64_18_2)) (link9R (link9R u64_18_3 u64_18_4) (link9R u64_18_5 u64_18_6))) (link9R (link9R (link9R u64_18_7 u64_18_8) (link9R u64_18_9 u64_18_10)) (link9R (link9R u64_18_11 u64_18_12) (link9R u64_18_13 u64_18_14))))
private theorem u64_19_0 : Slice9R s64 64 64 19 0 8 := certify9R (by decide +kernel)
private theorem u64_19_1 : Slice9R s64 64 64 19 8 10 := certify9R (by decide +kernel)
private theorem u64_19_2 : Slice9R s64 64 64 19 10 12 := certify9R (by decide +kernel)
private theorem u64_19_3 : Slice9R s64 64 64 19 12 42 := certify9R (by decide +kernel)
private theorem u64_19_4 : Slice9R s64 64 64 19 42 45 := certify9R (by decide +kernel)
private theorem u64_19_5 : Slice9R s64 64 64 19 45 47 := certify9R (by decide +kernel)
private theorem u64_19_6 : Slice9R s64 64 64 19 47 78 := certify9R (by decide +kernel)
private theorem u64_19_7 : Slice9R s64 64 64 19 78 81 := certify9R (by decide +kernel)
private theorem u64_19_8 : Slice9R s64 64 64 19 81 114 := certify9R (by decide +kernel)
private theorem u64_19_9 : Slice9R s64 64 64 19 114 149 := certify9R (by decide +kernel)
private theorem u64_19_10 : Slice9R s64 64 64 19 149 219 := certify9R (by decide +kernel)
private theorem u64_19_11 : Slice9R s64 64 64 19 219 361 := certify9R (by decide +kernel)
private theorem u64_19_12 : Slice9R s64 64 64 19 361 1296 := certify9R (by decide +kernel)
private theorem run64_19 : Slice9R s64 64 64 19 0 1296 := (link9R (link9R (link9R u64_19_0 (link9R u64_19_1 u64_19_2)) (link9R u64_19_3 (link9R u64_19_4 u64_19_5))) (link9R (link9R u64_19_6 (link9R u64_19_7 u64_19_8)) (link9R (link9R u64_19_9 u64_19_10) (link9R u64_19_11 u64_19_12))))
private theorem u64_20_0 : Slice9R s64 64 64 20 0 8 := certify9R (by decide +kernel)
private theorem u64_20_1 : Slice9R s64 64 64 20 8 10 := certify9R (by decide +kernel)
private theorem u64_20_2 : Slice9R s64 64 64 20 10 39 := certify9R (by decide +kernel)
private theorem u64_20_3 : Slice9R s64 64 64 20 39 44 := certify9R (by decide +kernel)
private theorem u64_20_4 : Slice9R s64 64 64 20 44 46 := certify9R (by decide +kernel)
private theorem u64_20_5 : Slice9R s64 64 64 20 46 78 := certify9R (by decide +kernel)
private theorem u64_20_6 : Slice9R s64 64 64 20 78 110 := certify9R (by decide +kernel)
private theorem u64_20_7 : Slice9R s64 64 64 20 110 147 := certify9R (by decide +kernel)
private theorem u64_20_8 : Slice9R s64 64 64 20 147 253 := certify9R (by decide +kernel)
private theorem u64_20_9 : Slice9R s64 64 64 20 253 1296 := certify9R (by decide +kernel)
private theorem run64_20 : Slice9R s64 64 64 20 0 1296 := (link9R (link9R (link9R u64_20_0 u64_20_1) (link9R u64_20_2 (link9R u64_20_3 u64_20_4))) (link9R (link9R u64_20_5 u64_20_6) (link9R u64_20_7 (link9R u64_20_8 u64_20_9))))
private theorem u64_21_0 : Slice9R s64 64 64 21 0 7 := certify9R (by decide +kernel)
private theorem u64_21_1 : Slice9R s64 64 64 21 7 9 := certify9R (by decide +kernel)
private theorem u64_21_2 : Slice9R s64 64 64 21 9 39 := certify9R (by decide +kernel)
private theorem u64_21_3 : Slice9R s64 64 64 21 39 44 := certify9R (by decide +kernel)
private theorem u64_21_4 : Slice9R s64 64 64 21 44 76 := certify9R (by decide +kernel)
private theorem u64_21_5 : Slice9R s64 64 64 21 76 109 := certify9R (by decide +kernel)
private theorem u64_21_6 : Slice9R s64 64 64 21 109 181 := certify9R (by decide +kernel)
private theorem u64_21_7 : Slice9R s64 64 64 21 181 360 := certify9R (by decide +kernel)
private theorem u64_21_8 : Slice9R s64 64 64 21 360 1296 := certify9R (by decide +kernel)
private theorem run64_21 : Slice9R s64 64 64 21 0 1296 := (link9R (link9R (link9R u64_21_0 u64_21_1) (link9R u64_21_2 u64_21_3)) (link9R (link9R u64_21_4 u64_21_5) (link9R u64_21_6 (link9R u64_21_7 u64_21_8))))
private theorem u64_22_0 : Slice9R s64 64 64 22 0 7 := certify9R (by decide +kernel)
private theorem u64_22_1 : Slice9R s64 64 64 22 7 9 := certify9R (by decide +kernel)
private theorem u64_22_2 : Slice9R s64 64 64 22 9 39 := certify9R (by decide +kernel)
private theorem u64_22_3 : Slice9R s64 64 64 22 39 43 := certify9R (by decide +kernel)
private theorem u64_22_4 : Slice9R s64 64 64 22 43 76 := certify9R (by decide +kernel)
private theorem u64_22_5 : Slice9R s64 64 64 22 76 112 := certify9R (by decide +kernel)
private theorem u64_22_6 : Slice9R s64 64 64 22 112 253 := certify9R (by decide +kernel)
private theorem u64_22_7 : Slice9R s64 64 64 22 253 1296 := certify9R (by decide +kernel)
private theorem run64_22 : Slice9R s64 64 64 22 0 1296 := (link9R (link9R (link9R u64_22_0 u64_22_1) (link9R u64_22_2 u64_22_3)) (link9R (link9R u64_22_4 u64_22_5) (link9R u64_22_6 u64_22_7)))
private theorem u64_23_0 : Slice9R s64 64 64 23 0 7 := certify9R (by decide +kernel)
private theorem u64_23_1 : Slice9R s64 64 64 23 7 9 := certify9R (by decide +kernel)
private theorem u64_23_2 : Slice9R s64 64 64 23 9 41 := certify9R (by decide +kernel)
private theorem u64_23_3 : Slice9R s64 64 64 23 41 75 := certify9R (by decide +kernel)
private theorem u64_23_4 : Slice9R s64 64 64 23 75 146 := certify9R (by decide +kernel)
private theorem u64_23_5 : Slice9R s64 64 64 23 146 1296 := certify9R (by decide +kernel)
private theorem run64_23 : Slice9R s64 64 64 23 0 1296 := (link9R (link9R u64_23_0 (link9R u64_23_1 u64_23_2)) (link9R u64_23_3 (link9R u64_23_4 u64_23_5)))
private theorem u64_24_0 : Slice9R s64 64 64 24 0 7 := certify9R (by decide +kernel)
private theorem u64_24_1 : Slice9R s64 64 64 24 7 40 := certify9R (by decide +kernel)
private theorem u64_24_2 : Slice9R s64 64 64 24 40 76 := certify9R (by decide +kernel)
private theorem u64_24_3 : Slice9R s64 64 64 24 76 1296 := certify9R (by decide +kernel)
private theorem run64_24 : Slice9R s64 64 64 24 0 1296 := (link9R (link9R u64_24_0 u64_24_1) (link9R u64_24_2 u64_24_3))
private theorem u64_25_0 : Slice9R s64 64 64 25 0 7 := certify9R (by decide +kernel)
private theorem u64_25_1 : Slice9R s64 64 64 25 7 41 := certify9R (by decide +kernel)
private theorem u64_25_2 : Slice9R s64 64 64 25 41 252 := certify9R (by decide +kernel)
private theorem u64_25_3 : Slice9R s64 64 64 25 252 1296 := certify9R (by decide +kernel)
private theorem run64_25 : Slice9R s64 64 64 25 0 1296 := (link9R (link9R u64_25_0 u64_25_1) (link9R u64_25_2 u64_25_3))
private theorem u64_26_0 : Slice9R s64 64 64 26 0 37 := certify9R (by decide +kernel)
private theorem u64_26_1 : Slice9R s64 64 64 26 37 1296 := certify9R (by decide +kernel)
private theorem run64_26 : Slice9R s64 64 64 26 0 1296 := (link9R u64_26_0 u64_26_1)
private theorem u64_27_0 : Slice9R s64 64 64 27 0 72 := certify9R (by decide +kernel)
private theorem u64_27_1 : Slice9R s64 64 64 27 72 1296 := certify9R (by decide +kernel)
private theorem run64_27 : Slice9R s64 64 64 27 0 1296 := (link9R u64_27_0 u64_27_1)
private theorem u64_28_0 : Slice9R s64 64 64 28 0 1296 := certify9R (by decide +kernel)
private theorem run64_28 : Slice9R s64 64 64 28 0 1296 := u64_28_0
private theorem u64_29_0 : Slice9R s64 64 64 29 0 1296 := certify9R (by decide +kernel)
private theorem run64_29 : Slice9R s64 64 64 29 0 1296 := u64_29_0
private theorem u64_30_0 : Slice9R s64 64 64 30 0 1296 := certify9R (by decide +kernel)
private theorem run64_30 : Slice9R s64 64 64 30 0 1296 := u64_30_0
private theorem u64_31_0 : Slice9R s64 64 64 31 0 1296 := certify9R (by decide +kernel)
private theorem run64_31 : Slice9R s64 64 64 31 0 1296 := u64_31_0
private theorem u64_32_0 : Slice9R s64 64 64 32 0 1296 := certify9R (by decide +kernel)
private theorem run64_32 : Slice9R s64 64 64 32 0 1296 := u64_32_0
theorem full64 : Full9R s64 64 64 := by
  intro q l h
  by_cases e7 : q = 7
  · subst q; exact run64_7
  by_cases e8 : q = 8
  · subst q; exact run64_8
  by_cases e9 : q = 9
  · subst q; exact run64_9
  by_cases e10 : q = 10
  · subst q; exact run64_10
  by_cases e11 : q = 11
  · subst q; exact run64_11
  by_cases e12 : q = 12
  · subst q; exact run64_12
  by_cases e13 : q = 13
  · subst q; exact run64_13
  by_cases e14 : q = 14
  · subst q; exact run64_14
  by_cases e15 : q = 15
  · subst q; exact run64_15
  by_cases e16 : q = 16
  · subst q; exact run64_16
  by_cases e17 : q = 17
  · subst q; exact run64_17
  by_cases e18 : q = 18
  · subst q; exact run64_18
  by_cases e19 : q = 19
  · subst q; exact run64_19
  by_cases e20 : q = 20
  · subst q; exact run64_20
  by_cases e21 : q = 21
  · subst q; exact run64_21
  by_cases e22 : q = 22
  · subst q; exact run64_22
  by_cases e23 : q = 23
  · subst q; exact run64_23
  by_cases e24 : q = 24
  · subst q; exact run64_24
  by_cases e25 : q = 25
  · subst q; exact run64_25
  by_cases e26 : q = 26
  · subst q; exact run64_26
  by_cases e27 : q = 27
  · subst q; exact run64_27
  by_cases e28 : q = 28
  · subst q; exact run64_28
  by_cases e29 : q = 29
  · subst q; exact run64_29
  by_cases e30 : q = 30
  · subst q; exact run64_30
  by_cases e31 : q = 31
  · subst q; exact run64_31
  by_cases e32 : q = 32
  · subst q; exact run64_32
  omega
end E612.Odd.Keel.Low
