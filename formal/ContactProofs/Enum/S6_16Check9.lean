/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 9. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e10_8_3 : Bool := Fast.both (kills 6 10 q10_8_3.flatten) (parts m10_8_3.flatten l10_8_3.flatten q10_8_3.flatten)
checked f10_8_3 : e10_8_3

def b12_15_3_3_15 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_15
checked k12_15_3_3_15 : b12_15_3_3_15
theorem c12_15_3_3_15 : ∀ e ∈ d12_15_3_3_15, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_15

def b12_15_3_3_21 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_21
checked k12_15_3_3_21 : b12_15_3_3_21
theorem c12_15_3_3_21 : ∀ e ∈ d12_15_3_3_21, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_21

def b12_15_3_3_27 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_27
checked k12_15_3_3_27 : b12_15_3_3_27
theorem c12_15_3_3_27 : ∀ e ∈ d12_15_3_3_27, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_27

def b12_15_3_3_34 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_34
checked k12_15_3_3_34 : b12_15_3_3_34
theorem c12_15_3_3_34 : ∀ e ∈ d12_15_3_3_34, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_34

def b12_14_4_3_3 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_3
checked k12_14_4_3_3 : b12_14_4_3_3
theorem c12_14_4_3_3 : ∀ e ∈ d12_14_4_3_3, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_3

def b13_18_4_4_0 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_0
checked k13_18_4_4_0 : b13_18_4_4_0
theorem c13_18_4_4_0 : ∀ e ∈ d13_18_4_4_0, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_0

def b13_18_4_4_9 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_9
checked k13_18_4_4_9 : b13_18_4_4_9
theorem c13_18_4_4_9 : ∀ e ∈ d13_18_4_4_9, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_9

def b13_18_4_4_18 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_18
checked k13_18_4_4_18 : b13_18_4_4_18
theorem c13_18_4_4_18 : ∀ e ∈ d13_18_4_4_18, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_18

def b13_18_4_4_28 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_28
checked k13_18_4_4_28 : b13_18_4_4_28
theorem c13_18_4_4_28 : ∀ e ∈ d13_18_4_4_28, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_28

def b13_18_4_4_38 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_38
checked k13_18_4_4_38 : b13_18_4_4_38
theorem c13_18_4_4_38 : ∀ e ∈ d13_18_4_4_38, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_38

def b13_18_4_4_48 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_48
checked k13_18_4_4_48 : b13_18_4_4_48
theorem c13_18_4_4_48 : ∀ e ∈ d13_18_4_4_48, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_48

def b13_18_4_4_58 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_58
checked k13_18_4_4_58 : b13_18_4_4_58
theorem c13_18_4_4_58 : ∀ e ∈ d13_18_4_4_58, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_58

def b13_18_4_4_68 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_68
checked k13_18_4_4_68 : b13_18_4_4_68
theorem c13_18_4_4_68 : ∀ e ∈ d13_18_4_4_68, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_68

def b13_18_4_4_78 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_78
checked k13_18_4_4_78 : b13_18_4_4_78
theorem c13_18_4_4_78 : ∀ e ∈ d13_18_4_4_78, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_78

def b13_18_4_4_88 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_88
checked k13_18_4_4_88 : b13_18_4_4_88
theorem c13_18_4_4_88 : ∀ e ∈ d13_18_4_4_88, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_88

def b13_18_4_4_98 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_98
checked k13_18_4_4_98 : b13_18_4_4_98
theorem c13_18_4_4_98 : ∀ e ∈ d13_18_4_4_98, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_98

def b13_18_4_4_108 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_108
checked k13_18_4_4_108 : b13_18_4_4_108
theorem c13_18_4_4_108 : ∀ e ∈ d13_18_4_4_108, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_108

def b13_18_4_4_118 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_118
checked k13_18_4_4_118 : b13_18_4_4_118
theorem c13_18_4_4_118 : ∀ e ∈ d13_18_4_4_118, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_118

def b11_12_3_3_4 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_4
checked k11_12_3_3_4 : b11_12_3_3_4
theorem c11_12_3_3_4 : ∀ e ∈ d11_12_3_3_4, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_4

def b11_12_3_3_14 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_14
checked k11_12_3_3_14 : b11_12_3_3_14
theorem c11_12_3_3_14 : ∀ e ∈ d11_12_3_3_14, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_14

def b11_10_4_3_0 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_10_4 d11_10_4_3_0
checked k11_10_4_3_0 : b11_10_4_3_0
theorem c11_10_4_3_0 : ∀ e ∈ d11_10_4_3_0, e.Ok 6 10 3 m11_10_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_10_4_3_0

def b14_22_4_4_8 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_8
checked k14_22_4_4_8 : b14_22_4_4_8
theorem c14_22_4_4_8 : ∀ e ∈ d14_22_4_4_8, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_8

def b14_22_4_4_18 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_18
checked k14_22_4_4_18 : b14_22_4_4_18
theorem c14_22_4_4_18 : ∀ e ∈ d14_22_4_4_18, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_18

def b14_22_4_4_28 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_28
checked k14_22_4_4_28 : b14_22_4_4_28
theorem c14_22_4_4_28 : ∀ e ∈ d14_22_4_4_28, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_28

def b14_22_4_4_38 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_38
checked k14_22_4_4_38 : b14_22_4_4_38
theorem c14_22_4_4_38 : ∀ e ∈ d14_22_4_4_38, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_38

def b14_22_4_4_48 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_48
checked k14_22_4_4_48 : b14_22_4_4_48
theorem c14_22_4_4_48 : ∀ e ∈ d14_22_4_4_48, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_48

def b14_22_4_4_58 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_58
checked k14_22_4_4_58 : b14_22_4_4_58
theorem c14_22_4_4_58 : ∀ e ∈ d14_22_4_4_58, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_58

def b14_22_4_4_68 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_68
checked k14_22_4_4_68 : b14_22_4_4_68
theorem c14_22_4_4_68 : ∀ e ∈ d14_22_4_4_68, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_68

def b14_22_4_4_78 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_78
checked k14_22_4_4_78 : b14_22_4_4_78
theorem c14_22_4_4_78 : ∀ e ∈ d14_22_4_4_78, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_78

def b14_22_4_4_88 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_88
checked k14_22_4_4_88 : b14_22_4_4_88
theorem c14_22_4_4_88 : ∀ e ∈ d14_22_4_4_88, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_88

def b14_22_4_4_98 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_98
checked k14_22_4_4_98 : b14_22_4_4_98
theorem c14_22_4_4_98 : ∀ e ∈ d14_22_4_4_98, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_98

def b14_22_4_4_108 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_108
checked k14_22_4_4_108 : b14_22_4_4_108
theorem c14_22_4_4_108 : ∀ e ∈ d14_22_4_4_108, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_108

def b14_22_4_4_118 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_118
checked k14_22_4_4_118 : b14_22_4_4_118
theorem c14_22_4_4_118 : ∀ e ∈ d14_22_4_4_118, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_118

def b14_22_4_4_128 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_128
checked k14_22_4_4_128 : b14_22_4_4_128
theorem c14_22_4_4_128 : ∀ e ∈ d14_22_4_4_128, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_128

def b14_22_4_4_138 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_138
checked k14_22_4_4_138 : b14_22_4_4_138
theorem c14_22_4_4_138 : ∀ e ∈ d14_22_4_4_138, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_138

def b14_22_4_4_148 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_148
checked k14_22_4_4_148 : b14_22_4_4_148
theorem c14_22_4_4_148 : ∀ e ∈ d14_22_4_4_148, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_148

def b14_22_4_4_158 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_158
checked k14_22_4_4_158 : b14_22_4_4_158
theorem c14_22_4_4_158 : ∀ e ∈ d14_22_4_4_158, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_158

def b14_22_4_4_168 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_168
checked k14_22_4_4_168 : b14_22_4_4_168
theorem c14_22_4_4_168 : ∀ e ∈ d14_22_4_4_168, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_168

def b14_22_4_4_178 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_178
checked k14_22_4_4_178 : b14_22_4_4_178
theorem c14_22_4_4_178 : ∀ e ∈ d14_22_4_4_178, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_178

def b14_22_4_4_188 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_188
checked k14_22_4_4_188 : b14_22_4_4_188
theorem c14_22_4_4_188 : ∀ e ∈ d14_22_4_4_188, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_188

def b14_22_4_4_198 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_198
checked k14_22_4_4_198 : b14_22_4_4_198
theorem c14_22_4_4_198 : ∀ e ∈ d14_22_4_4_198, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_198

def b12_14_4_4_1 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_1
checked k12_14_4_4_1 : b12_14_4_4_1
theorem c12_14_4_4_1 : ∀ e ∈ d12_14_4_4_1, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_1

def b12_14_4_4_12 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_12
checked k12_14_4_4_12 : b12_14_4_4_12
theorem c12_14_4_4_12 : ∀ e ∈ d12_14_4_4_12, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_12

def b13_18_4_3_5 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_5
checked k13_18_4_3_5 : b13_18_4_3_5
theorem c13_18_4_3_5 : ∀ e ∈ d13_18_4_3_5, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_5

def b13_18_4_3_16 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_16
checked k13_18_4_3_16 : b13_18_4_3_16
theorem c13_18_4_3_16 : ∀ e ∈ d13_18_4_3_16, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_16

def a14_22_4_4 : Bool := Fast.names d14_22_4_4 l13_18_4.flatten
checked h14_22_4_4 : a14_22_4_4
theorem n14_22_4_4 : d14_22_4_4.map Entry.graph = l13_18_4.flatten := Fast.names_sound h14_22_4_4

def b15_26_4_4_10 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_10
checked k15_26_4_4_10 : b15_26_4_4_10
theorem c15_26_4_4_10 : ∀ e ∈ d15_26_4_4_10, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_10

def b15_26_4_4_21 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_21
checked k15_26_4_4_21 : b15_26_4_4_21
theorem c15_26_4_4_21 : ∀ e ∈ d15_26_4_4_21, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_21

def b15_26_4_4_32 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_32
checked k15_26_4_4_32 : b15_26_4_4_32
theorem c15_26_4_4_32 : ∀ e ∈ d15_26_4_4_32, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_32

def b15_26_4_4_43 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_43
checked k15_26_4_4_43 : b15_26_4_4_43
theorem c15_26_4_4_43 : ∀ e ∈ d15_26_4_4_43, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_43

def a11_12_3_3 : Bool := Fast.names d11_12_3_3 l10_9_3.flatten
checked h11_12_3_3 : a11_12_3_3
theorem n11_12_3_3 : d11_12_3_3.map Entry.graph = l10_9_3.flatten := Fast.names_sound h11_12_3_3

def b10_8_3_2_0 : Bool := Fast.all (Fast.refute 6 10) 9 2 m10_8_3 d10_8_3_2_0
checked k10_8_3_2_0 : b10_8_3_2_0
theorem c10_8_3_2_0 : ∀ e ∈ d10_8_3_2_0, e.Ok 6 9 2 m10_8_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_8_3_2_0

def a11_11_3_3 : Bool := Fast.names d11_11_3_3 l10_8_3.flatten
checked h11_11_3_3 : a11_11_3_3
theorem n11_11_3_3 : d11_11_3_3.map Entry.graph = l10_8_3.flatten := Fast.names_sound h11_11_3_3

def b8_5_2_2_0 : Bool := Fast.all (Fast.refute 6 8) 7 2 m8_5_2 d8_5_2_2_0
checked k8_5_2_2_0 : b8_5_2_2_0
theorem c8_5_2_2_0 : ∀ e ∈ d8_5_2_2_0, e.Ok 6 7 2 m8_5_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_5_2_2_0

def a9_7_2_2 : Bool := Fast.names d9_7_2_2 m8_5_2.flatten
checked h9_7_2_2 : a9_7_2_2
theorem n9_7_2_2 : d9_7_2_2.map Entry.graph = m8_5_2.flatten := Fast.names_sound h9_7_2_2

def a9_5_3_2 : Bool := Fast.names d9_5_3_2 m8_3_2.flatten
checked h9_5_3_2 : a9_5_3_2
theorem n9_5_3_2 : d9_5_3_2.map Entry.graph = m8_3_2.flatten := Fast.names_sound h9_5_3_2

def a10_6_4_3 : Bool := Fast.names d10_6_4_3 m9_3_3.flatten
checked h10_6_4_3 : a10_6_4_3
theorem n10_6_4_3 : d10_6_4_3.map Entry.graph = m9_3_3.flatten := Fast.names_sound h10_6_4_3

def a8_4_2_1 : Bool := Fast.names d8_4_2_1 m7_3_1.flatten
checked h8_4_2_1 : a8_4_2_1
theorem n8_4_2_1 : d8_4_2_1.map Entry.graph = m7_3_1.flatten := Fast.names_sound h8_4_2_1

def a8_1_1_1 : Bool := Fast.names d8_1_1_1 m7_0_0.flatten
checked h8_1_1_1 : a8_1_1_1
theorem n8_1_1_1 : d8_1_1_1.map Entry.graph = m7_0_0.flatten := Fast.names_sound h8_1_1_1

def b8_4_2_1_0 : Bool := Fast.all (Fast.refute 6 8) 7 1 m8_4_2 d8_4_2_1_0
checked k8_4_2_1_0 : b8_4_2_1_0
theorem c8_4_2_1_0 : ∀ e ∈ d8_4_2_1_0, e.Ok 6 7 1 m8_4_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_4_2_1_0

def b8_3_1_1_0 : Bool := Fast.all (Fast.refute 6 8) 7 1 m8_3_1 d8_3_1_1_0
checked k8_3_1_1_0 : b8_3_1_1_0
theorem c8_3_1_1_0 : ∀ e ∈ d8_3_1_1_0, e.Ok 6 7 1 m8_3_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_3_1_1_0


end ContactProofs.Enum.S6_16
