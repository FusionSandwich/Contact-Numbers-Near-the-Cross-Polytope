/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 6. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e11_10_4 : Bool := Fast.both (kills 6 11 q11_10_4.flatten) (parts m11_10_4.flatten l11_10_4.flatten q11_10_4.flatten)
checked f11_10_4 : e11_10_4

def b12_15_3_3_33 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_33
checked k12_15_3_3_33 : b12_15_3_3_33
theorem c12_15_3_3_33 : ∀ e ∈ d12_15_3_3_33, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_33

def b12_14_4_3_2 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_2
checked k12_14_4_3_2 : b12_14_4_3_2
theorem c12_14_4_3_2 : ∀ e ∈ d12_14_4_3_2, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_2

def b12_14_4_3_11 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_11
checked k12_14_4_3_11 : b12_14_4_3_11
theorem c12_14_4_3_11 : ∀ e ∈ d12_14_4_3_11, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_11

def b13_18_4_4_8 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_8
checked k13_18_4_4_8 : b13_18_4_4_8
theorem c13_18_4_4_8 : ∀ e ∈ d13_18_4_4_8, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_8

def b13_18_4_4_17 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_17
checked k13_18_4_4_17 : b13_18_4_4_17
theorem c13_18_4_4_17 : ∀ e ∈ d13_18_4_4_17, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_17

def b13_18_4_4_27 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_27
checked k13_18_4_4_27 : b13_18_4_4_27
theorem c13_18_4_4_27 : ∀ e ∈ d13_18_4_4_27, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_27

def b13_18_4_4_37 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_37
checked k13_18_4_4_37 : b13_18_4_4_37
theorem c13_18_4_4_37 : ∀ e ∈ d13_18_4_4_37, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_37

def b13_18_4_4_47 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_47
checked k13_18_4_4_47 : b13_18_4_4_47
theorem c13_18_4_4_47 : ∀ e ∈ d13_18_4_4_47, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_47

def b13_18_4_4_57 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_57
checked k13_18_4_4_57 : b13_18_4_4_57
theorem c13_18_4_4_57 : ∀ e ∈ d13_18_4_4_57, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_57

def b13_18_4_4_67 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_67
checked k13_18_4_4_67 : b13_18_4_4_67
theorem c13_18_4_4_67 : ∀ e ∈ d13_18_4_4_67, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_67

def b13_18_4_4_77 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_77
checked k13_18_4_4_77 : b13_18_4_4_77
theorem c13_18_4_4_77 : ∀ e ∈ d13_18_4_4_77, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_77

def b13_18_4_4_87 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_87
checked k13_18_4_4_87 : b13_18_4_4_87
theorem c13_18_4_4_87 : ∀ e ∈ d13_18_4_4_87, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_87

def b13_18_4_4_97 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_97
checked k13_18_4_4_97 : b13_18_4_4_97
theorem c13_18_4_4_97 : ∀ e ∈ d13_18_4_4_97, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_97

def b13_18_4_4_107 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_107
checked k13_18_4_4_107 : b13_18_4_4_107
theorem c13_18_4_4_107 : ∀ e ∈ d13_18_4_4_107, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_107

def b13_18_4_4_117 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_117
checked k13_18_4_4_117 : b13_18_4_4_117
theorem c13_18_4_4_117 : ∀ e ∈ d13_18_4_4_117, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_117

def b11_12_3_3_3 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_3
checked k11_12_3_3_3 : b11_12_3_3_3
theorem c11_12_3_3_3 : ∀ e ∈ d11_12_3_3_3, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_3

def b11_12_3_3_13 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_13
checked k11_12_3_3_13 : b11_12_3_3_13
theorem c11_12_3_3_13 : ∀ e ∈ d11_12_3_3_13, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_13

def b11_11_3_3_5 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_11_3 d11_11_3_3_5
checked k11_11_3_3_5 : b11_11_3_3_5
theorem c11_11_3_3_5 : ∀ e ∈ d11_11_3_3_5, e.Ok 6 10 3 m11_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_3_3_5

def b14_22_4_4_7 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_7
checked k14_22_4_4_7 : b14_22_4_4_7
theorem c14_22_4_4_7 : ∀ e ∈ d14_22_4_4_7, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_7

def b14_22_4_4_17 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_17
checked k14_22_4_4_17 : b14_22_4_4_17
theorem c14_22_4_4_17 : ∀ e ∈ d14_22_4_4_17, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_17

def b14_22_4_4_27 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_27
checked k14_22_4_4_27 : b14_22_4_4_27
theorem c14_22_4_4_27 : ∀ e ∈ d14_22_4_4_27, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_27

def b14_22_4_4_37 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_37
checked k14_22_4_4_37 : b14_22_4_4_37
theorem c14_22_4_4_37 : ∀ e ∈ d14_22_4_4_37, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_37

def b14_22_4_4_47 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_47
checked k14_22_4_4_47 : b14_22_4_4_47
theorem c14_22_4_4_47 : ∀ e ∈ d14_22_4_4_47, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_47

def b14_22_4_4_57 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_57
checked k14_22_4_4_57 : b14_22_4_4_57
theorem c14_22_4_4_57 : ∀ e ∈ d14_22_4_4_57, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_57

def b14_22_4_4_67 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_67
checked k14_22_4_4_67 : b14_22_4_4_67
theorem c14_22_4_4_67 : ∀ e ∈ d14_22_4_4_67, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_67

def b14_22_4_4_77 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_77
checked k14_22_4_4_77 : b14_22_4_4_77
theorem c14_22_4_4_77 : ∀ e ∈ d14_22_4_4_77, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_77

def b14_22_4_4_87 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_87
checked k14_22_4_4_87 : b14_22_4_4_87
theorem c14_22_4_4_87 : ∀ e ∈ d14_22_4_4_87, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_87

def b14_22_4_4_97 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_97
checked k14_22_4_4_97 : b14_22_4_4_97
theorem c14_22_4_4_97 : ∀ e ∈ d14_22_4_4_97, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_97

def b14_22_4_4_107 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_107
checked k14_22_4_4_107 : b14_22_4_4_107
theorem c14_22_4_4_107 : ∀ e ∈ d14_22_4_4_107, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_107

def b14_22_4_4_117 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_117
checked k14_22_4_4_117 : b14_22_4_4_117
theorem c14_22_4_4_117 : ∀ e ∈ d14_22_4_4_117, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_117

def b14_22_4_4_127 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_127
checked k14_22_4_4_127 : b14_22_4_4_127
theorem c14_22_4_4_127 : ∀ e ∈ d14_22_4_4_127, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_127

def b14_22_4_4_137 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_137
checked k14_22_4_4_137 : b14_22_4_4_137
theorem c14_22_4_4_137 : ∀ e ∈ d14_22_4_4_137, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_137

def b14_22_4_4_147 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_147
checked k14_22_4_4_147 : b14_22_4_4_147
theorem c14_22_4_4_147 : ∀ e ∈ d14_22_4_4_147, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_147

def b14_22_4_4_157 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_157
checked k14_22_4_4_157 : b14_22_4_4_157
theorem c14_22_4_4_157 : ∀ e ∈ d14_22_4_4_157, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_157

def b14_22_4_4_167 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_167
checked k14_22_4_4_167 : b14_22_4_4_167
theorem c14_22_4_4_167 : ∀ e ∈ d14_22_4_4_167, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_167

def b14_22_4_4_177 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_177
checked k14_22_4_4_177 : b14_22_4_4_177
theorem c14_22_4_4_177 : ∀ e ∈ d14_22_4_4_177, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_177

def b14_22_4_4_187 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_187
checked k14_22_4_4_187 : b14_22_4_4_187
theorem c14_22_4_4_187 : ∀ e ∈ d14_22_4_4_187, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_187

def b14_22_4_4_197 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_197
checked k14_22_4_4_197 : b14_22_4_4_197
theorem c14_22_4_4_197 : ∀ e ∈ d14_22_4_4_197, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_197

def b12_14_4_4_0 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_0
checked k12_14_4_4_0 : b12_14_4_4_0
theorem c12_14_4_4_0 : ∀ e ∈ d12_14_4_4_0, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_0

def b12_14_4_4_11 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_11
checked k12_14_4_4_11 : b12_14_4_4_11
theorem c12_14_4_4_11 : ∀ e ∈ d12_14_4_4_11, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_11

def b13_18_4_3_4 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_4
checked k13_18_4_3_4 : b13_18_4_3_4
theorem c13_18_4_3_4 : ∀ e ∈ d13_18_4_3_4, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_4

def b13_18_4_3_15 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_15
checked k13_18_4_3_15 : b13_18_4_3_15
theorem c13_18_4_3_15 : ∀ e ∈ d13_18_4_3_15, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_15

def b13_18_4_3_26 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_26
checked k13_18_4_3_26 : b13_18_4_3_26
theorem c13_18_4_3_26 : ∀ e ∈ d13_18_4_3_26, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_26

def b15_26_4_4_11 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_11
checked k15_26_4_4_11 : b15_26_4_4_11
theorem c15_26_4_4_11 : ∀ e ∈ d15_26_4_4_11, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_11

def b15_26_4_4_22 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_22
checked k15_26_4_4_22 : b15_26_4_4_22
theorem c15_26_4_4_22 : ∀ e ∈ d15_26_4_4_22, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_22

def b15_26_4_4_33 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_33
checked k15_26_4_4_33 : b15_26_4_4_33
theorem c15_26_4_4_33 : ∀ e ∈ d15_26_4_4_33, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_33

def b15_26_4_4_44 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_44
checked k15_26_4_4_44 : b15_26_4_4_44
theorem c15_26_4_4_44 : ∀ e ∈ d15_26_4_4_44, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_44

def b12_14_4_4_18 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_18
checked k12_14_4_4_18 : b12_14_4_4_18
theorem c12_14_4_4_18 : ∀ e ∈ d12_14_4_4_18, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_18

def b10_8_2_2_0 : Bool := Fast.all (Fast.refute 6 10) 9 2 m10_8_2 d10_8_2_2_0
checked k10_8_2_2_0 : b10_8_2_2_0
theorem c10_8_2_2_0 : ∀ e ∈ d10_8_2_2_0, e.Ok 6 9 2 m10_8_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_8_2_2_0

def b9_7_2_2_0 : Bool := Fast.all (Fast.refute 6 9) 8 2 m9_7_2 d9_7_2_2_0
checked k9_7_2_2_0 : b9_7_2_2_0
theorem c9_7_2_2_0 : ∀ e ∈ d9_7_2_2_0, e.Ok 6 8 2 m9_7_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_7_2_2_0

def b9_4_3_2_0 : Bool := Fast.all (Fast.refute 6 9) 8 2 m9_4_3 d9_4_3_2_0
checked k9_4_3_2_0 : b9_4_3_2_0
theorem c9_4_3_2_0 : ∀ e ∈ d9_4_3_2_0, e.Ok 6 8 2 m9_4_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_4_3_2_0

def a10_9_2_2 : Bool := Fast.names d10_9_2_2 m9_7_2.flatten
checked h10_9_2_2 : a10_9_2_2
theorem n10_9_2_2 : d10_9_2_2.map Entry.graph = m9_7_2.flatten := Fast.names_sound h10_9_2_2

def b9_3_3_2_0 : Bool := Fast.all (Fast.refute 6 9) 8 2 m9_3_3 d9_3_3_2_0
checked k9_3_3_2_0 : b9_3_3_2_0
theorem c9_3_3_2_0 : ∀ e ∈ d9_3_3_2_0, e.Ok 6 8 2 m9_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_3_3_2_0

def b7_3_2_2_0 : Bool := Fast.all (Fast.refute 6 7) 6 2 m7_3_2 d7_3_2_2_0
checked k7_3_2_2_0 : b7_3_2_2_0
theorem c7_3_2_2_0 : ∀ e ∈ d7_3_2_2_0, e.Ok 6 6 2 m7_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_2_2_0

def a7_2_2_2 : Bool := Fast.names d7_2_2_2 m6_0_0.flatten
checked h7_2_2_2 : a7_2_2_2
theorem n7_2_2_2 : d7_2_2_2.map Entry.graph = m6_0_0.flatten := Fast.names_sound h7_2_2_2

def a8_3_1_1 : Bool := Fast.names d8_3_1_1 m7_2_1.flatten
checked h8_3_1_1 : a8_3_1_1
theorem n8_3_1_1 : d8_3_1_1.map Entry.graph = m7_2_1.flatten := Fast.names_sound h8_3_1_1

def b9_3_3_1_0 : Bool := Fast.all (Fast.refute 6 9) 8 1 m9_3_3 d9_3_3_1_0
checked k9_3_3_1_0 : b9_3_3_1_0
theorem c9_3_3_1_0 : ∀ e ∈ d9_3_3_1_0, e.Ok 6 8 1 m9_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_3_3_1_0

def b7_3_1_1_0 : Bool := Fast.all (Fast.refute 6 7) 6 1 m7_3_1 d7_3_1_1_0
checked k7_3_1_1_0 : b7_3_1_1_0
theorem c7_3_1_1_0 : ∀ e ∈ d7_3_1_1_0, e.Ok 6 6 1 m7_3_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_1_1_0


end ContactProofs.Enum.S6_16
