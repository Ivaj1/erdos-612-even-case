import Odd.PulseT8Part0
import Odd.PulseT8Part1
import Odd.PulseT8Part2
import Odd.PulseT8Part3
import Odd.PulseT8Part4
import Odd.PulseT8Part5
import Odd.PulseT8Part6
import Odd.PulseT8Part7
import Odd.PulseT8Part8
import Odd.PulseT8Part9
import Odd.PulseT8Part10
import Odd.PulseT8Part11
import Odd.PulseT8Part12
import Odd.PulseT8Part13
import Odd.PulseT8Part14
import Odd.PulseT8Part15
import Odd.PulseT8Part16
import Odd.PulseT8Part17
import Odd.PulseT8Part18
import Odd.PulseT8Part19

namespace E612.Odd.Pulse.T8
open E612.Odd.Adaptive (loop anchors)
set_option maxHeartbeats 230000000
set_option maxRecDepth 32000
set_option Elab.async false
theorem slopeRow0 : Span cfg vals 0 0 178 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_0_0 tiles_0_25) tiles_0_50) tiles_0_75) tiles_0_91) tiles_0_96) tiles_0_100) tiles_0_105) tiles_0_110) tiles_0_115) tiles_0_119) tiles_0_123) tiles_0_127) tiles_0_131) tiles_0_135) tiles_0_139) tiles_0_143) tiles_0_147) tiles_0_151) tiles_0_155) tiles_0_159) tiles_0_163) tiles_0_167) tiles_0_171) tiles_0_175)

theorem slopeRow1 : Span cfg vals 1 0 175 := (join (join (join (join (join (join (join (join (join (join (join tiles_1_0 tiles_1_25) tiles_1_50) tiles_1_75) tiles_1_85) tiles_1_89) tiles_1_93) tiles_1_101) tiles_1_117) tiles_1_135) tiles_1_153) tiles_1_171)

theorem slopeRow2 : Span cfg vals 2 0 172 := (join (join (join (join (join (join (join (join (join tiles_2_0 tiles_2_25) tiles_2_50) tiles_2_74) tiles_2_79) tiles_2_83) tiles_2_88) tiles_2_104) tiles_2_129) tiles_2_154)

theorem slopeRow3 : Span cfg vals 3 0 169 := (join (join (join (join (join (join (join (join (join (join tiles_3_0 tiles_3_25) tiles_3_50) tiles_3_67) tiles_3_71) tiles_3_75) tiles_3_79) tiles_3_85) tiles_3_98) tiles_3_123) tiles_3_148)

theorem slopeRow4 : Span cfg vals 4 0 166 := (join (join (join (join (join (join (join (join (join (join tiles_4_0 tiles_4_25) tiles_4_50) tiles_4_62) tiles_4_66) tiles_4_71) tiles_4_81) tiles_4_95) tiles_4_113) tiles_4_138) tiles_4_163)

theorem slopeRow5 : Span cfg vals 5 0 163 := (join (join (join (join (join (join (join (join (join tiles_5_0 tiles_5_25) tiles_5_50) tiles_5_55) tiles_5_59) tiles_5_66) tiles_5_83) tiles_5_102) tiles_5_127) tiles_5_148)

theorem slopeRow6 : Span cfg vals 6 0 160 := (join (join (join (join (join (join (join (join (join tiles_6_0 tiles_6_25) tiles_6_47) tiles_6_51) tiles_6_55) tiles_6_60) tiles_6_84) tiles_6_109) tiles_6_134) tiles_6_152)

theorem slopeRow7 : Span cfg vals 7 0 157 := (join (join (join (join (join (join (join (join (join tiles_7_0 tiles_7_25) tiles_7_43) tiles_7_47) tiles_7_51) tiles_7_55) tiles_7_74) tiles_7_99) tiles_7_124) tiles_7_149)

theorem slopeRow8 : Span cfg vals 8 0 154 := (join (join (join (join (join (join (join (join tiles_8_0 tiles_8_25) tiles_8_39) tiles_8_43) tiles_8_48) tiles_8_61) tiles_8_82) tiles_8_107) tiles_8_132)

theorem slopeRow9 : Span cfg vals 9 0 151 := (join (join (join (join (join (join (join tiles_9_0 tiles_9_25) tiles_9_35) tiles_9_39) tiles_9_57) tiles_9_82) tiles_9_107) tiles_9_132)

theorem slopeRow10 : Span cfg vals 10 0 148 := (join (join (join (join (join (join (join tiles_10_0 tiles_10_25) tiles_10_31) tiles_10_36) tiles_10_58) tiles_10_83) tiles_10_108) tiles_10_133)

theorem slopeRow11 : Span cfg vals 11 0 145 := (join (join (join (join (join (join (join tiles_11_0 tiles_11_24) tiles_11_28) tiles_11_37) tiles_11_62) tiles_11_87) tiles_11_112) tiles_11_137)

theorem slopeRow12 : Span cfg vals 12 0 142 := (join (join (join (join (join (join (join tiles_12_0 tiles_12_20) tiles_12_25) tiles_12_40) tiles_12_65) tiles_12_90) tiles_12_115) tiles_12_140)

theorem slopeRow13 : Span cfg vals 13 0 139 := (join (join (join (join (join (join tiles_13_0 tiles_13_16) tiles_13_23) tiles_13_48) tiles_13_73) tiles_13_98) tiles_13_123)

theorem slopeRow14 : Span cfg vals 14 0 136 := (join (join (join (join (join (join tiles_14_0 tiles_14_12) tiles_14_17) tiles_14_39) tiles_14_64) tiles_14_89) tiles_14_114)

theorem slopeRow15 : Span cfg vals 15 0 133 := (join (join (join (join (join (join tiles_15_0 tiles_15_9) tiles_15_23) tiles_15_48) tiles_15_73) tiles_15_98) tiles_15_123)

theorem slopeRow16 : Span cfg vals 16 0 130 := (join (join (join (join (join (join tiles_16_0 tiles_16_6) tiles_16_27) tiles_16_52) tiles_16_77) tiles_16_102) tiles_16_127)

theorem slopeRow17 : Span cfg vals 17 0 127 := (join (join (join (join (join tiles_17_0 tiles_17_16) tiles_17_41) tiles_17_66) tiles_17_91) tiles_17_116)

theorem slopeRow18 : Span cfg vals 18 0 124 := (join (join (join (join tiles_18_0 tiles_18_25) tiles_18_50) tiles_18_75) tiles_18_100)

theorem slopeRow19 : Span cfg vals 19 0 121 := (join (join (join (join tiles_19_0 tiles_19_25) tiles_19_50) tiles_19_75) tiles_19_100)

theorem slopeRow20 : Span cfg vals 20 0 118 := (join (join (join (join tiles_20_0 tiles_20_25) tiles_20_50) tiles_20_75) tiles_20_100)

theorem slopeRow21 : Span cfg vals 21 0 115 := (join (join (join (join tiles_21_0 tiles_21_25) tiles_21_50) tiles_21_75) tiles_21_100)

theorem slopeRow22 : Span cfg vals 22 0 112 := (join (join (join (join tiles_22_0 tiles_22_25) tiles_22_50) tiles_22_75) tiles_22_100)

theorem slopeRow23 : Span cfg vals 23 0 109 := (join (join (join (join tiles_23_0 tiles_23_25) tiles_23_50) tiles_23_75) tiles_23_100)

theorem slopeRow24 : Span cfg vals 24 0 106 := (join (join (join (join tiles_24_0 tiles_24_25) tiles_24_50) tiles_24_75) tiles_24_100)

theorem slopeRow25 : Span cfg vals 25 0 103 := (join (join (join (join tiles_25_0 tiles_25_25) tiles_25_50) tiles_25_75) tiles_25_100)

theorem slopeRow26 : Span cfg vals 26 0 100 := (join (join (join tiles_26_0 tiles_26_25) tiles_26_50) tiles_26_75)

theorem slopeRow27 : Span cfg vals 27 0 97 := (join (join (join tiles_27_0 tiles_27_25) tiles_27_50) tiles_27_75)

theorem slopeRow28 : Span cfg vals 28 0 94 := (join (join (join tiles_28_0 tiles_28_25) tiles_28_50) tiles_28_75)

theorem slopeRow29 : Span cfg vals 29 0 91 := (join (join (join tiles_29_0 tiles_29_25) tiles_29_50) tiles_29_75)

theorem slopeRow30 : Span cfg vals 30 0 88 := (join (join (join tiles_30_0 tiles_30_25) tiles_30_50) tiles_30_75)

theorem slopeRow31 : Span cfg vals 31 0 85 := (join (join (join tiles_31_0 tiles_31_25) tiles_31_50) tiles_31_75)

theorem slopeRow32 : Span cfg vals 32 0 82 := (join (join (join tiles_32_0 tiles_32_25) tiles_32_50) tiles_32_75)

theorem slopeRow33 : Span cfg vals 33 0 79 := (join (join (join tiles_33_0 tiles_33_25) tiles_33_50) tiles_33_75)

theorem slopeRow34 : Span cfg vals 34 0 76 := (join (join (join tiles_34_0 tiles_34_25) tiles_34_50) tiles_34_75)

theorem slopeRow35 : Span cfg vals 35 0 73 := (join (join tiles_35_0 tiles_35_25) tiles_35_50)

theorem slopeRow36 : Span cfg vals 36 0 70 := (join (join tiles_36_0 tiles_36_25) tiles_36_50)

theorem slopeRow37 : Span cfg vals 37 0 67 := (join (join tiles_37_0 tiles_37_25) tiles_37_50)

theorem slopeRow38 : Span cfg vals 38 0 64 := (join (join tiles_38_0 tiles_38_25) tiles_38_50)

theorem slopeRow39 : Span cfg vals 39 0 61 := (join (join tiles_39_0 tiles_39_25) tiles_39_50)

theorem slopeRow40 : Span cfg vals 40 0 58 := (join (join tiles_40_0 tiles_40_25) tiles_40_50)

theorem slopeRow41 : Span cfg vals 41 0 55 := (join (join tiles_41_0 tiles_41_25) tiles_41_50)

theorem slopeRow42 : Span cfg vals 42 0 52 := (join (join tiles_42_0 tiles_42_25) tiles_42_50)

theorem slopeRow43 : Span cfg vals 43 0 49 := (join tiles_43_0 tiles_43_25)

theorem slopeRow44 : Span cfg vals 44 0 46 := (join tiles_44_0 tiles_44_25)

theorem slopeRow45 : Span cfg vals 45 0 43 := (join tiles_45_0 tiles_45_25)

theorem slopeRow46 : Span cfg vals 46 0 40 := (join tiles_46_0 tiles_46_25)

theorem slopeRow47 : Span cfg vals 47 0 37 := (join tiles_47_0 tiles_47_25)

theorem slopeRow48 : Span cfg vals 48 0 34 := (join tiles_48_0 tiles_48_25)

theorem slopeRow49 : Span cfg vals 49 0 31 := (join tiles_49_0 tiles_49_25)

theorem slopeRow50 : Span cfg vals 50 0 28 := (join tiles_50_0 tiles_50_25)

theorem slopeRow51 : Span cfg vals 51 0 25 := tiles_51_0

theorem slopeRow52 : Span cfg vals 52 0 22 := tiles_52_0

theorem slopeRow53 : Span cfg vals 53 0 19 := tiles_53_0

theorem slopeRow54 : Span cfg vals 54 0 16 := tiles_54_0

theorem slopeRow55 : Span cfg vals 55 0 13 := tiles_55_0

theorem slopeRow56 : Span cfg vals 56 0 10 := tiles_56_0

theorem slopeRow57 : Span cfg vals 57 0 7 := tiles_57_0

theorem slopeRow58 : Span cfg vals 58 0 4 := tiles_58_0

theorem slopeRow59 : Span cfg vals 59 0 1 := tiles_59_0

theorem allRows : Rows cfg vals 60 := (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (append (empty cfg vals) slopeRow0) slopeRow1) slopeRow2) slopeRow3) slopeRow4) slopeRow5) slopeRow6) slopeRow7) slopeRow8) slopeRow9) slopeRow10) slopeRow11) slopeRow12) slopeRow13) slopeRow14) slopeRow15) slopeRow16) slopeRow17) slopeRow18) slopeRow19) slopeRow20) slopeRow21) slopeRow22) slopeRow23) slopeRow24) slopeRow25) slopeRow26) slopeRow27) slopeRow28) slopeRow29) slopeRow30) slopeRow31) slopeRow32) slopeRow33) slopeRow34) slopeRow35) slopeRow36) slopeRow37) slopeRow38) slopeRow39) slopeRow40) slopeRow41) slopeRow42) slopeRow43) slopeRow44) slopeRow45) slopeRow46) slopeRow47) slopeRow48) slopeRow49) slopeRow50) slopeRow51) slopeRow52) slopeRow53) slopeRow54) slopeRow55) slopeRow56) slopeRow57) slopeRow58) slopeRow59)
end E612.Odd.Pulse.T8
