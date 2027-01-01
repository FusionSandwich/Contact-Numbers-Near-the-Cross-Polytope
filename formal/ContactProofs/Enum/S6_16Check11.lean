/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 11. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e10_7_3 : Bool := Fast.both (kills 6 10 q10_7_3.flatten) (parts m10_7_3.flatten l10_7_3.flatten q10_7_3.flatten)
checked f10_7_3 : e10_7_3

def b12_15_3_3_1 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_1
checked k12_15_3_3_1 : b12_15_3_3_1
theorem c12_15_3_3_1 : ∀ e ∈ d12_15_3_3_1, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_1

def b12_15_3_3_3 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_3
checked k12_15_3_3_3 : b12_15_3_3_3
theorem c12_15_3_3_3 : ∀ e ∈ d12_15_3_3_3, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_3

def b12_15_3_3_5 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_5
checked k12_15_3_3_5 : b12_15_3_3_5
theorem c12_15_3_3_5 : ∀ e ∈ d12_15_3_3_5, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_5

def b12_15_3_3_8 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_8
checked k12_15_3_3_8 : b12_15_3_3_8
theorem c12_15_3_3_8 : ∀ e ∈ d12_15_3_3_8, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_8

def b12_15_3_3_11 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_11
checked k12_15_3_3_11 : b12_15_3_3_11
theorem c12_15_3_3_11 : ∀ e ∈ d12_15_3_3_11, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_11

def b12_15_3_3_14 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_14
checked k12_15_3_3_14 : b12_15_3_3_14
theorem c12_15_3_3_14 : ∀ e ∈ d12_15_3_3_14, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_14

def b12_15_3_3_20 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_20
checked k12_15_3_3_20 : b12_15_3_3_20
theorem c12_15_3_3_20 : ∀ e ∈ d12_15_3_3_20, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_20

def b12_15_3_3_26 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_26
checked k12_15_3_3_26 : b12_15_3_3_26
theorem c12_15_3_3_26 : ∀ e ∈ d12_15_3_3_26, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_26

def b12_15_3_3_32 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_32
checked k12_15_3_3_32 : b12_15_3_3_32
theorem c12_15_3_3_32 : ∀ e ∈ d12_15_3_3_32, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_32

def b12_14_4_3_1 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_1
checked k12_14_4_3_1 : b12_14_4_3_1
theorem c12_14_4_3_1 : ∀ e ∈ d12_14_4_3_1, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_1

def b12_14_4_3_10 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_10
checked k12_14_4_3_10 : b12_14_4_3_10
theorem c12_14_4_3_10 : ∀ e ∈ d12_14_4_3_10, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_10

def b13_18_4_4_7 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_7
checked k13_18_4_4_7 : b13_18_4_4_7
theorem c13_18_4_4_7 : ∀ e ∈ d13_18_4_4_7, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_7

def b13_18_4_4_16 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_16
checked k13_18_4_4_16 : b13_18_4_4_16
theorem c13_18_4_4_16 : ∀ e ∈ d13_18_4_4_16, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_16

def b13_18_4_4_26 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_26
checked k13_18_4_4_26 : b13_18_4_4_26
theorem c13_18_4_4_26 : ∀ e ∈ d13_18_4_4_26, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_26

def b13_18_4_4_36 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_36
checked k13_18_4_4_36 : b13_18_4_4_36
theorem c13_18_4_4_36 : ∀ e ∈ d13_18_4_4_36, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_36

def b13_18_4_4_46 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_46
checked k13_18_4_4_46 : b13_18_4_4_46
theorem c13_18_4_4_46 : ∀ e ∈ d13_18_4_4_46, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_46

def b13_18_4_4_56 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_56
checked k13_18_4_4_56 : b13_18_4_4_56
theorem c13_18_4_4_56 : ∀ e ∈ d13_18_4_4_56, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_56

def b13_18_4_4_66 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_66
checked k13_18_4_4_66 : b13_18_4_4_66
theorem c13_18_4_4_66 : ∀ e ∈ d13_18_4_4_66, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_66

def b13_18_4_4_76 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_76
checked k13_18_4_4_76 : b13_18_4_4_76
theorem c13_18_4_4_76 : ∀ e ∈ d13_18_4_4_76, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_76

def b13_18_4_4_86 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_86
checked k13_18_4_4_86 : b13_18_4_4_86
theorem c13_18_4_4_86 : ∀ e ∈ d13_18_4_4_86, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_86

def b13_18_4_4_96 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_96
checked k13_18_4_4_96 : b13_18_4_4_96
theorem c13_18_4_4_96 : ∀ e ∈ d13_18_4_4_96, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_96

def b13_18_4_4_106 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_106
checked k13_18_4_4_106 : b13_18_4_4_106
theorem c13_18_4_4_106 : ∀ e ∈ d13_18_4_4_106, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_106

def b13_18_4_4_116 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_116
checked k13_18_4_4_116 : b13_18_4_4_116
theorem c13_18_4_4_116 : ∀ e ∈ d13_18_4_4_116, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_116

def b11_12_3_3_2 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_2
checked k11_12_3_3_2 : b11_12_3_3_2
theorem c11_12_3_3_2 : ∀ e ∈ d11_12_3_3_2, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_2

def b11_12_3_3_12 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_12
checked k11_12_3_3_12 : b11_12_3_3_12
theorem c11_12_3_3_12 : ∀ e ∈ d11_12_3_3_12, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_12

def b11_11_3_3_4 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_11_3 d11_11_3_3_4
checked k11_11_3_3_4 : b11_11_3_3_4
theorem c11_11_3_3_4 : ∀ e ∈ d11_11_3_3_4, e.Ok 6 10 3 m11_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_3_3_4

def b14_22_4_4_6 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_6
checked k14_22_4_4_6 : b14_22_4_4_6
theorem c14_22_4_4_6 : ∀ e ∈ d14_22_4_4_6, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_6

def b14_22_4_4_16 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_16
checked k14_22_4_4_16 : b14_22_4_4_16
theorem c14_22_4_4_16 : ∀ e ∈ d14_22_4_4_16, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_16

def b14_22_4_4_26 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_26
checked k14_22_4_4_26 : b14_22_4_4_26
theorem c14_22_4_4_26 : ∀ e ∈ d14_22_4_4_26, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_26

def b14_22_4_4_36 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_36
checked k14_22_4_4_36 : b14_22_4_4_36
theorem c14_22_4_4_36 : ∀ e ∈ d14_22_4_4_36, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_36

def b14_22_4_4_46 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_46
checked k14_22_4_4_46 : b14_22_4_4_46
theorem c14_22_4_4_46 : ∀ e ∈ d14_22_4_4_46, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_46

def b14_22_4_4_56 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_56
checked k14_22_4_4_56 : b14_22_4_4_56
theorem c14_22_4_4_56 : ∀ e ∈ d14_22_4_4_56, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_56

def b14_22_4_4_66 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_66
checked k14_22_4_4_66 : b14_22_4_4_66
theorem c14_22_4_4_66 : ∀ e ∈ d14_22_4_4_66, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_66

def b14_22_4_4_76 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_76
checked k14_22_4_4_76 : b14_22_4_4_76
theorem c14_22_4_4_76 : ∀ e ∈ d14_22_4_4_76, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_76

def b14_22_4_4_86 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_86
checked k14_22_4_4_86 : b14_22_4_4_86
theorem c14_22_4_4_86 : ∀ e ∈ d14_22_4_4_86, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_86

def b14_22_4_4_96 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_96
checked k14_22_4_4_96 : b14_22_4_4_96
theorem c14_22_4_4_96 : ∀ e ∈ d14_22_4_4_96, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_96

def b14_22_4_4_106 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_106
checked k14_22_4_4_106 : b14_22_4_4_106
theorem c14_22_4_4_106 : ∀ e ∈ d14_22_4_4_106, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_106

def b14_22_4_4_116 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_116
checked k14_22_4_4_116 : b14_22_4_4_116
theorem c14_22_4_4_116 : ∀ e ∈ d14_22_4_4_116, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_116

def b14_22_4_4_126 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_126
checked k14_22_4_4_126 : b14_22_4_4_126
theorem c14_22_4_4_126 : ∀ e ∈ d14_22_4_4_126, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_126

def b14_22_4_4_136 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_136
checked k14_22_4_4_136 : b14_22_4_4_136
theorem c14_22_4_4_136 : ∀ e ∈ d14_22_4_4_136, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_136

def b14_22_4_4_146 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_146
checked k14_22_4_4_146 : b14_22_4_4_146
theorem c14_22_4_4_146 : ∀ e ∈ d14_22_4_4_146, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_146

def b14_22_4_4_156 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_156
checked k14_22_4_4_156 : b14_22_4_4_156
theorem c14_22_4_4_156 : ∀ e ∈ d14_22_4_4_156, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_156

def b14_22_4_4_166 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_166
checked k14_22_4_4_166 : b14_22_4_4_166
theorem c14_22_4_4_166 : ∀ e ∈ d14_22_4_4_166, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_166

def b14_22_4_4_176 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_176
checked k14_22_4_4_176 : b14_22_4_4_176
theorem c14_22_4_4_176 : ∀ e ∈ d14_22_4_4_176, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_176

def b14_22_4_4_186 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_186
checked k14_22_4_4_186 : b14_22_4_4_186
theorem c14_22_4_4_186 : ∀ e ∈ d14_22_4_4_186, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_186

def b14_22_4_4_196 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_196
checked k14_22_4_4_196 : b14_22_4_4_196
theorem c14_22_4_4_196 : ∀ e ∈ d14_22_4_4_196, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_196

def b11_11_3_3_6 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_11_3 d11_11_3_3_6
checked k11_11_3_3_6 : b11_11_3_3_6
theorem c11_11_3_3_6 : ∀ e ∈ d11_11_3_3_6, e.Ok 6 10 3 m11_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_3_3_6

def b12_14_4_4_9 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_9
checked k12_14_4_4_9 : b12_14_4_4_9
theorem c12_14_4_4_9 : ∀ e ∈ d12_14_4_4_9, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_9

def b13_18_4_3_2 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_2
checked k13_18_4_3_2 : b13_18_4_3_2
theorem c13_18_4_3_2 : ∀ e ∈ d13_18_4_3_2, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_2

def b13_18_4_3_13 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_13
checked k13_18_4_3_13 : b13_18_4_3_13
theorem c13_18_4_3_13 : ∀ e ∈ d13_18_4_3_13, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_13

def b13_18_4_3_24 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_24
checked k13_18_4_3_24 : b13_18_4_3_24
theorem c13_18_4_3_24 : ∀ e ∈ d13_18_4_3_24, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_24

def b15_26_4_4_5 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_5
checked k15_26_4_4_5 : b15_26_4_4_5
theorem c15_26_4_4_5 : ∀ e ∈ d15_26_4_4_5, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_5

def b15_26_4_4_16 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_16
checked k15_26_4_4_16 : b15_26_4_4_16
theorem c15_26_4_4_16 : ∀ e ∈ d15_26_4_4_16, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_16

def b15_26_4_4_27 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_27
checked k15_26_4_4_27 : b15_26_4_4_27
theorem c15_26_4_4_27 : ∀ e ∈ d15_26_4_4_27, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_27

def b15_26_4_4_38 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_38
checked k15_26_4_4_38 : b15_26_4_4_38
theorem c15_26_4_4_38 : ∀ e ∈ d15_26_4_4_38, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_38

def b10_9_3_3_2 : Bool := Fast.all (Fast.refute 6 10) 9 3 m10_9_3 d10_9_3_3_2
checked k10_9_3_3_2 : b10_9_3_3_2
theorem c10_9_3_3_2 : ∀ e ∈ d10_9_3_3_2, e.Ok 6 9 3 m10_9_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_9_3_3_2

def b11_10_4_3_2 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_10_4 d11_10_4_3_2
checked k11_10_4_3_2 : b11_10_4_3_2
theorem c11_10_4_3_2 : ∀ e ∈ d11_10_4_3_2, e.Ok 6 10 3 m11_10_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_10_4_3_2

def b10_6_4_3_0 : Bool := Fast.all (Fast.refute 6 10) 9 3 m10_6_4 d10_6_4_3_0
checked k10_6_4_3_0 : b10_6_4_3_0
theorem c10_6_4_3_0 : ∀ e ∈ d10_6_4_3_0, e.Ok 6 9 3 m10_6_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_6_4_3_0

def b9_4_3_3_0 : Bool := Fast.all (Fast.refute 6 9) 8 3 m9_4_3 d9_4_3_3_0
checked k9_4_3_3_0 : b9_4_3_3_0
theorem c9_4_3_3_0 : ∀ e ∈ d9_4_3_3_0, e.Ok 6 8 3 m9_4_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_4_3_3_0

def a10_8_3_2 : Bool := Fast.names d10_8_3_2 m9_6_2.flatten
checked h10_8_3_2 : a10_8_3_2
theorem n10_8_3_2 : d10_8_3_2.map Entry.graph = m9_6_2.flatten := Fast.names_sound h10_8_3_2

def a9_6_3_3 : Bool := Fast.names d9_6_3_3 m8_3_3.flatten
checked h9_6_3_3 : a9_6_3_3
theorem n9_6_3_3 : d9_6_3_3.map Entry.graph = m8_3_3.flatten := Fast.names_sound h9_6_3_3

def a8_4_2_2 : Bool := Fast.names d8_4_2_2 m7_2_2.flatten
checked h8_4_2_2 : a8_4_2_2
theorem n8_4_2_2 : d8_4_2_2.map Entry.graph = m7_2_2.flatten := Fast.names_sound h8_4_2_2

def a6_1_1_1 : Bool := Fast.names d6_1_1_1 m5_0_0.flatten
checked h6_1_1_1 : a6_1_1_1
theorem n6_1_1_1 : d6_1_1_1.map Entry.graph = m5_0_0.flatten := Fast.names_sound h6_1_1_1

def a8_3_3_3 : Bool := Fast.names d8_3_3_3 m7_0_0.flatten
checked h8_3_3_3 : a8_3_3_3
theorem n8_3_3_3 : d8_3_3_3.map Entry.graph = m7_0_0.flatten := Fast.names_sound h8_3_3_3

def a9_3_3_1 : Bool := Fast.names d9_3_3_1 m8_2_1.flatten
checked h9_3_3_1 : a9_3_3_1
theorem n9_3_3_1 : d9_3_3_1.map Entry.graph = m8_2_1.flatten := Fast.names_sound h9_3_3_1

def b6_1_1_1_0 : Bool := Fast.all (Fast.refute 6 6) 5 1 m6_1_1 d6_1_1_1_0
checked k6_1_1_1_0 : b6_1_1_1_0
theorem c6_1_1_1_0 : ∀ e ∈ d6_1_1_1_0, e.Ok 6 5 1 m6_1_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_1_1_1_0


end ContactProofs.Enum.S6_16
