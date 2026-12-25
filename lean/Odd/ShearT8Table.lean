import Odd.ShearT8Part0
import Odd.ShearT8Part1
import Odd.ShearT8Part2
import Odd.ShearT8Part3
import Odd.ShearT8Part4
import Odd.ShearT8Part5
import Odd.ShearT8Part6
import Odd.ShearT8Part7
import Odd.ShearT8Part8
import Odd.ShearT8Part9
import Odd.ShearT8Part10
import Odd.ShearT8Part11
import Odd.ShearT8Part12
import Odd.ShearT8Part13
import Odd.ShearT8Part14
import Odd.ShearT8Part15
import Odd.ShearT8Part16
import Odd.ShearT8Part17
import Odd.ShearT8Part18
import Odd.ShearT8Part19
import Odd.ShearT8Part20
import Odd.ShearT8Part21
import Odd.ShearT8Part22
import Odd.ShearT8Part23
import Odd.ShearT8Part24
import Odd.ShearT8Part25
import Odd.ShearT8Part26
import Odd.ShearT8Part27
import Odd.ShearT8Part28
import Odd.ShearT8Part29
import Odd.ShearT8Part30
import Odd.ShearT8Part31
import Odd.ShearT8Part32
import Odd.ShearT8Part33
import Odd.ShearT8Part34
import Odd.ShearT8Part35
import Odd.ShearT8Part36
import Odd.ShearT8Part37
import Odd.ShearT8Part38
import Odd.ShearT8Part39

namespace E612.Odd.Shear.T8
open E612.Odd.Adaptive (loop anchors)
set_option maxHeartbeats 230000000
set_option maxRecDepth 32000
set_option Elab.async false
theorem slopeRow0 : Span cfg vals 0 0 178 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_0_0 tiles_0_25) tiles_0_50) tiles_0_75) tiles_0_88) tiles_0_90) tiles_0_91) tiles_0_92) tiles_0_93) tiles_0_94) tiles_0_95) tiles_0_96) tiles_0_97) tiles_0_98) tiles_0_99) tiles_0_100) tiles_0_102) tiles_0_103) tiles_0_104) tiles_0_105) tiles_0_106) tiles_0_108) tiles_0_110) tiles_0_112) tiles_0_114) tiles_0_116) tiles_0_118) tiles_0_120) tiles_0_122) tiles_0_124) tiles_0_126) tiles_0_128) tiles_0_130) tiles_0_132) tiles_0_134) tiles_0_136) tiles_0_138) tiles_0_140) tiles_0_142) tiles_0_144) tiles_0_146) tiles_0_148) tiles_0_150) tiles_0_152) tiles_0_154) tiles_0_156) tiles_0_158) tiles_0_160) tiles_0_162) tiles_0_164) tiles_0_166) tiles_0_168) tiles_0_170) tiles_0_172) tiles_0_174) tiles_0_176)

theorem slopeRow1 : Span cfg vals 1 0 175 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_1_0 tiles_1_25) tiles_1_50) tiles_1_75) tiles_1_81) tiles_1_83) tiles_1_84) tiles_1_85) tiles_1_86) tiles_1_87) tiles_1_88) tiles_1_89) tiles_1_90) tiles_1_91) tiles_1_92) tiles_1_93) tiles_1_94) tiles_1_95) tiles_1_98) tiles_1_100) tiles_1_102) tiles_1_117) tiles_1_135) tiles_1_153) tiles_1_171)

theorem slopeRow2 : Span cfg vals 2 0 172 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_2_0 tiles_2_25) tiles_2_50) tiles_2_73) tiles_2_74) tiles_2_75) tiles_2_76) tiles_2_77) tiles_2_78) tiles_2_79) tiles_2_80) tiles_2_81) tiles_2_82) tiles_2_83) tiles_2_84) tiles_2_85) tiles_2_86) tiles_2_87) tiles_2_89) tiles_2_93) tiles_2_104) tiles_2_129) tiles_2_154)

theorem slopeRow3 : Span cfg vals 3 0 169 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_3_0 tiles_3_25) tiles_3_50) tiles_3_65) tiles_3_66) tiles_3_67) tiles_3_68) tiles_3_69) tiles_3_70) tiles_3_71) tiles_3_72) tiles_3_73) tiles_3_74) tiles_3_75) tiles_3_76) tiles_3_77) tiles_3_78) tiles_3_79) tiles_3_80) tiles_3_81) tiles_3_82) tiles_3_84) tiles_3_87) tiles_3_99) tiles_3_124) tiles_3_149)

theorem slopeRow4 : Span cfg vals 4 0 166 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_4_0 tiles_4_25) tiles_4_50) tiles_4_59) tiles_4_60) tiles_4_61) tiles_4_62) tiles_4_63) tiles_4_64) tiles_4_65) tiles_4_66) tiles_4_67) tiles_4_68) tiles_4_69) tiles_4_70) tiles_4_72) tiles_4_76) tiles_4_79) tiles_4_90) tiles_4_108) tiles_4_133) tiles_4_157)

theorem slopeRow5 : Span cfg vals 5 0 163 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_5_0 tiles_5_25) tiles_5_50) tiles_5_52) tiles_5_53) tiles_5_54) tiles_5_55) tiles_5_56) tiles_5_57) tiles_5_58) tiles_5_59) tiles_5_60) tiles_5_61) tiles_5_62) tiles_5_63) tiles_5_65) tiles_5_69) tiles_5_84) tiles_5_103) tiles_5_128) tiles_5_149)

theorem slopeRow6 : Span cfg vals 6 0 160 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_6_0 tiles_6_25) tiles_6_45) tiles_6_46) tiles_6_47) tiles_6_48) tiles_6_49) tiles_6_50) tiles_6_51) tiles_6_52) tiles_6_53) tiles_6_54) tiles_6_55) tiles_6_56) tiles_6_57) tiles_6_58) tiles_6_60) tiles_6_70) tiles_6_93) tiles_6_118) tiles_6_143)

theorem slopeRow7 : Span cfg vals 7 0 157 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_7_0 tiles_7_25) tiles_7_40) tiles_7_41) tiles_7_42) tiles_7_43) tiles_7_44) tiles_7_45) tiles_7_46) tiles_7_47) tiles_7_48) tiles_7_49) tiles_7_50) tiles_7_51) tiles_7_52) tiles_7_53) tiles_7_54) tiles_7_55) tiles_7_58) tiles_7_76) tiles_7_101) tiles_7_126) tiles_7_151)

theorem slopeRow8 : Span cfg vals 8 0 154 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_8_0 tiles_8_25) tiles_8_36) tiles_8_37) tiles_8_38) tiles_8_39) tiles_8_40) tiles_8_41) tiles_8_42) tiles_8_43) tiles_8_44) tiles_8_45) tiles_8_47) tiles_8_48) tiles_8_49) tiles_8_51) tiles_8_67) tiles_8_92) tiles_8_117) tiles_8_142)

theorem slopeRow9 : Span cfg vals 9 0 151 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_9_0 tiles_9_25) tiles_9_32) tiles_9_33) tiles_9_34) tiles_9_35) tiles_9_36) tiles_9_37) tiles_9_38) tiles_9_39) tiles_9_40) tiles_9_42) tiles_9_58) tiles_9_83) tiles_9_108) tiles_9_133)

theorem slopeRow10 : Span cfg vals 10 0 148 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_10_0 tiles_10_25) tiles_10_28) tiles_10_29) tiles_10_30) tiles_10_31) tiles_10_32) tiles_10_33) tiles_10_34) tiles_10_35) tiles_10_36) tiles_10_49) tiles_10_74) tiles_10_99) tiles_10_124)

theorem slopeRow11 : Span cfg vals 11 0 145 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_11_0 tiles_11_22) tiles_11_23) tiles_11_24) tiles_11_25) tiles_11_26) tiles_11_27) tiles_11_28) tiles_11_29) tiles_11_30) tiles_11_31) tiles_11_34) tiles_11_59) tiles_11_84) tiles_11_109) tiles_11_134)

theorem slopeRow12 : Span cfg vals 12 0 142 := (join (join (join (join (join (join (join (join (join (join (join (join (join (join tiles_12_0 tiles_12_18) tiles_12_19) tiles_12_20) tiles_12_21) tiles_12_22) tiles_12_23) tiles_12_24) tiles_12_26) tiles_12_27) tiles_12_34) tiles_12_59) tiles_12_84) tiles_12_109) tiles_12_134)

theorem slopeRow13 : Span cfg vals 13 0 139 := (join (join (join (join (join (join (join (join (join (join (join (join tiles_13_0 tiles_13_14) tiles_13_15) tiles_13_16) tiles_13_17) tiles_13_18) tiles_13_19) tiles_13_21) tiles_13_33) tiles_13_58) tiles_13_83) tiles_13_108) tiles_13_133)

theorem slopeRow14 : Span cfg vals 14 0 136 := (join (join (join (join (join (join (join (join (join (join (join (join tiles_14_0 tiles_14_9) tiles_14_11) tiles_14_12) tiles_14_13) tiles_14_15) tiles_14_16) tiles_14_17) tiles_14_27) tiles_14_52) tiles_14_77) tiles_14_102) tiles_14_127)

theorem slopeRow15 : Span cfg vals 15 0 133 := (join (join (join (join (join (join (join (join (join (join tiles_15_0 tiles_15_6) tiles_15_7) tiles_15_8) tiles_15_9) tiles_15_12) tiles_15_15) tiles_15_40) tiles_15_65) tiles_15_90) tiles_15_115)

theorem slopeRow16 : Span cfg vals 16 0 130 := (join (join (join (join (join (join (join (join (join tiles_16_0 tiles_16_3) tiles_16_4) tiles_16_5) tiles_16_7) tiles_16_11) tiles_16_36) tiles_16_61) tiles_16_86) tiles_16_111)

theorem slopeRow17 : Span cfg vals 17 0 127 := (join (join (join (join (join (join tiles_17_0 tiles_17_3) tiles_17_15) tiles_17_40) tiles_17_65) tiles_17_90) tiles_17_115)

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
end E612.Odd.Shear.T8
