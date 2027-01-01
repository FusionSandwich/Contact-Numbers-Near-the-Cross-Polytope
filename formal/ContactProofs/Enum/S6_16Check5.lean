/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 5. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e10_9_3 : Bool := Fast.both (kills 6 10 q10_9_3.flatten) (parts m10_9_3.flatten l10_9_3.flatten q10_9_3.flatten)
checked f10_9_3 : e10_9_3

def b12_15_3_3_38 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_38
checked k12_15_3_3_38 : b12_15_3_3_38
theorem c12_15_3_3_38 : ∀ e ∈ d12_15_3_3_38, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_38

def b12_14_4_3_7 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_7
checked k12_14_4_3_7 : b12_14_4_3_7
theorem c12_14_4_3_7 : ∀ e ∈ d12_14_4_3_7, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_7

def b13_18_4_4_4 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_4
checked k13_18_4_4_4 : b13_18_4_4_4
theorem c13_18_4_4_4 : ∀ e ∈ d13_18_4_4_4, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_4

def b13_18_4_4_13 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_13
checked k13_18_4_4_13 : b13_18_4_4_13
theorem c13_18_4_4_13 : ∀ e ∈ d13_18_4_4_13, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_13

def b13_18_4_4_22 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_22
checked k13_18_4_4_22 : b13_18_4_4_22
theorem c13_18_4_4_22 : ∀ e ∈ d13_18_4_4_22, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_22

def b13_18_4_4_32 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_32
checked k13_18_4_4_32 : b13_18_4_4_32
theorem c13_18_4_4_32 : ∀ e ∈ d13_18_4_4_32, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_32

def b13_18_4_4_42 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_42
checked k13_18_4_4_42 : b13_18_4_4_42
theorem c13_18_4_4_42 : ∀ e ∈ d13_18_4_4_42, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_42

def b13_18_4_4_52 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_52
checked k13_18_4_4_52 : b13_18_4_4_52
theorem c13_18_4_4_52 : ∀ e ∈ d13_18_4_4_52, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_52

def b13_18_4_4_62 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_62
checked k13_18_4_4_62 : b13_18_4_4_62
theorem c13_18_4_4_62 : ∀ e ∈ d13_18_4_4_62, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_62

def b13_18_4_4_72 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_72
checked k13_18_4_4_72 : b13_18_4_4_72
theorem c13_18_4_4_72 : ∀ e ∈ d13_18_4_4_72, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_72

def b13_18_4_4_82 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_82
checked k13_18_4_4_82 : b13_18_4_4_82
theorem c13_18_4_4_82 : ∀ e ∈ d13_18_4_4_82, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_82

def b13_18_4_4_92 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_92
checked k13_18_4_4_92 : b13_18_4_4_92
theorem c13_18_4_4_92 : ∀ e ∈ d13_18_4_4_92, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_92

def b13_18_4_4_102 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_102
checked k13_18_4_4_102 : b13_18_4_4_102
theorem c13_18_4_4_102 : ∀ e ∈ d13_18_4_4_102, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_102

def b13_18_4_4_112 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_112
checked k13_18_4_4_112 : b13_18_4_4_112
theorem c13_18_4_4_112 : ∀ e ∈ d13_18_4_4_112, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_112

def b13_18_4_4_122 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_122
checked k13_18_4_4_122 : b13_18_4_4_122
theorem c13_18_4_4_122 : ∀ e ∈ d13_18_4_4_122, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_122

def b11_12_3_3_8 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_8
checked k11_12_3_3_8 : b11_12_3_3_8
theorem c11_12_3_3_8 : ∀ e ∈ d11_12_3_3_8, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_8

def b11_11_3_3_0 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_11_3 d11_11_3_3_0
checked k11_11_3_3_0 : b11_11_3_3_0
theorem c11_11_3_3_0 : ∀ e ∈ d11_11_3_3_0, e.Ok 6 10 3 m11_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_3_3_0

def b14_22_4_4_2 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_2
checked k14_22_4_4_2 : b14_22_4_4_2
theorem c14_22_4_4_2 : ∀ e ∈ d14_22_4_4_2, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_2

def b14_22_4_4_12 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_12
checked k14_22_4_4_12 : b14_22_4_4_12
theorem c14_22_4_4_12 : ∀ e ∈ d14_22_4_4_12, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_12

def b14_22_4_4_22 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_22
checked k14_22_4_4_22 : b14_22_4_4_22
theorem c14_22_4_4_22 : ∀ e ∈ d14_22_4_4_22, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_22

def b14_22_4_4_32 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_32
checked k14_22_4_4_32 : b14_22_4_4_32
theorem c14_22_4_4_32 : ∀ e ∈ d14_22_4_4_32, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_32

def b14_22_4_4_42 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_42
checked k14_22_4_4_42 : b14_22_4_4_42
theorem c14_22_4_4_42 : ∀ e ∈ d14_22_4_4_42, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_42

def b14_22_4_4_52 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_52
checked k14_22_4_4_52 : b14_22_4_4_52
theorem c14_22_4_4_52 : ∀ e ∈ d14_22_4_4_52, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_52

def b14_22_4_4_62 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_62
checked k14_22_4_4_62 : b14_22_4_4_62
theorem c14_22_4_4_62 : ∀ e ∈ d14_22_4_4_62, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_62

def b14_22_4_4_72 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_72
checked k14_22_4_4_72 : b14_22_4_4_72
theorem c14_22_4_4_72 : ∀ e ∈ d14_22_4_4_72, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_72

def b14_22_4_4_82 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_82
checked k14_22_4_4_82 : b14_22_4_4_82
theorem c14_22_4_4_82 : ∀ e ∈ d14_22_4_4_82, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_82

def b14_22_4_4_92 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_92
checked k14_22_4_4_92 : b14_22_4_4_92
theorem c14_22_4_4_92 : ∀ e ∈ d14_22_4_4_92, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_92

def b14_22_4_4_102 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_102
checked k14_22_4_4_102 : b14_22_4_4_102
theorem c14_22_4_4_102 : ∀ e ∈ d14_22_4_4_102, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_102

def b14_22_4_4_112 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_112
checked k14_22_4_4_112 : b14_22_4_4_112
theorem c14_22_4_4_112 : ∀ e ∈ d14_22_4_4_112, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_112

def b14_22_4_4_122 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_122
checked k14_22_4_4_122 : b14_22_4_4_122
theorem c14_22_4_4_122 : ∀ e ∈ d14_22_4_4_122, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_122

def b14_22_4_4_132 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_132
checked k14_22_4_4_132 : b14_22_4_4_132
theorem c14_22_4_4_132 : ∀ e ∈ d14_22_4_4_132, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_132

def b14_22_4_4_142 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_142
checked k14_22_4_4_142 : b14_22_4_4_142
theorem c14_22_4_4_142 : ∀ e ∈ d14_22_4_4_142, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_142

def b14_22_4_4_152 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_152
checked k14_22_4_4_152 : b14_22_4_4_152
theorem c14_22_4_4_152 : ∀ e ∈ d14_22_4_4_152, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_152

def b14_22_4_4_162 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_162
checked k14_22_4_4_162 : b14_22_4_4_162
theorem c14_22_4_4_162 : ∀ e ∈ d14_22_4_4_162, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_162

def b14_22_4_4_172 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_172
checked k14_22_4_4_172 : b14_22_4_4_172
theorem c14_22_4_4_172 : ∀ e ∈ d14_22_4_4_172, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_172

def b14_22_4_4_182 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_182
checked k14_22_4_4_182 : b14_22_4_4_182
theorem c14_22_4_4_182 : ∀ e ∈ d14_22_4_4_182, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_182

def b14_22_4_4_192 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_192
checked k14_22_4_4_192 : b14_22_4_4_192
theorem c14_22_4_4_192 : ∀ e ∈ d14_22_4_4_192, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_192

def b14_22_4_4_203 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_203
checked k14_22_4_4_203 : b14_22_4_4_203
theorem c14_22_4_4_203 : ∀ e ∈ d14_22_4_4_203, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_203

def b12_14_4_4_6 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_6
checked k12_14_4_4_6 : b12_14_4_4_6
theorem c12_14_4_4_6 : ∀ e ∈ d12_14_4_4_6, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_6

def b12_14_4_4_17 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_17
checked k12_14_4_4_17 : b12_14_4_4_17
theorem c12_14_4_4_17 : ∀ e ∈ d12_14_4_4_17, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_17

def b13_18_4_3_10 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_10
checked k13_18_4_3_10 : b13_18_4_3_10
theorem c13_18_4_3_10 : ∀ e ∈ d13_18_4_3_10, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_10

def b13_18_4_3_21 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_21
checked k13_18_4_3_21 : b13_18_4_3_21
theorem c13_18_4_3_21 : ∀ e ∈ d13_18_4_3_21, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_21

def b15_26_4_4_2 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_2
checked k15_26_4_4_2 : b15_26_4_4_2
theorem c15_26_4_4_2 : ∀ e ∈ d15_26_4_4_2, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_2

def b15_26_4_4_13 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_13
checked k15_26_4_4_13 : b15_26_4_4_13
theorem c15_26_4_4_13 : ∀ e ∈ d15_26_4_4_13, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_13

def b15_26_4_4_24 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_24
checked k15_26_4_4_24 : b15_26_4_4_24
theorem c15_26_4_4_24 : ∀ e ∈ d15_26_4_4_24, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_24

def b15_26_4_4_35 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_35
checked k15_26_4_4_35 : b15_26_4_4_35
theorem c15_26_4_4_35 : ∀ e ∈ d15_26_4_4_35, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_35

def b15_26_4_4_46 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_46
checked k15_26_4_4_46 : b15_26_4_4_46
theorem c15_26_4_4_46 : ∀ e ∈ d15_26_4_4_46, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_46

def b10_9_3_2_0 : Bool := Fast.all (Fast.refute 6 10) 9 2 m10_9_3 d10_9_3_2_0
checked k10_9_3_2_0 : b10_9_3_2_0
theorem c10_9_3_2_0 : ∀ e ∈ d10_9_3_2_0, e.Ok 6 9 2 m10_9_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_9_3_2_0

def b12_14_4_3_12 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_12
checked k12_14_4_3_12 : b12_14_4_3_12
theorem c12_14_4_3_12 : ∀ e ∈ d12_14_4_3_12, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_12

def a15_26_4_4 : Bool := Fast.names d15_26_4_4 l14_22_4.flatten
checked h15_26_4_4 : a15_26_4_4
theorem n15_26_4_4 : d15_26_4_4.map Entry.graph = l14_22_4.flatten := Fast.names_sound h15_26_4_4

def a10_9_3_2 : Bool := Fast.names d10_9_3_2 m9_7_2.flatten
checked h10_9_3_2 : a10_9_3_2
theorem n10_9_3_2 : d10_9_3_2.map Entry.graph = m9_7_2.flatten := Fast.names_sound h10_9_3_2

def b8_3_3_3_0 : Bool := Fast.all (Fast.refute 6 8) 7 3 m8_3_3 d8_3_3_3_0
checked k8_3_3_3_0 : b8_3_3_3_0
theorem c8_3_3_3_0 : ∀ e ∈ d8_3_3_3_0, e.Ok 6 7 3 m8_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_3_3_3_0

def b8_3_2_2_0 : Bool := Fast.all (Fast.refute 6 8) 7 2 m8_3_2 d8_3_2_2_0
checked k8_3_2_2_0 : b8_3_2_2_0
theorem c8_3_2_2_0 : ∀ e ∈ d8_3_2_2_0, e.Ok 6 7 2 m8_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_3_2_2_0

def a7_2_2_1 : Bool := Fast.names d7_2_2_1 m6_1_1.flatten
checked h7_2_2_1 : a7_2_2_1
theorem n7_2_2_1 : d7_2_2_1.map Entry.graph = m6_1_1.flatten := Fast.names_sound h7_2_2_1

def a8_2_2_2 : Bool := Fast.names d8_2_2_2 m7_0_0.flatten
checked h8_2_2_2 : a8_2_2_2
theorem n8_2_2_2 : d8_2_2_2.map Entry.graph = m7_0_0.flatten := Fast.names_sound h8_2_2_2

def b9_4_2_1_0 : Bool := Fast.all (Fast.refute 6 9) 8 1 m9_4_2 d9_4_2_1_0
checked k9_4_2_1_0 : b9_4_2_1_0
theorem c9_4_2_1_0 : ∀ e ∈ d9_4_2_1_0, e.Ok 6 8 1 m9_4_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_4_2_1_0

def b7_3_2_1_0 : Bool := Fast.all (Fast.refute 6 7) 6 1 m7_3_2 d7_3_2_1_0
checked k7_3_2_1_0 : b7_3_2_1_0
theorem c7_3_2_1_0 : ∀ e ∈ d7_3_2_1_0, e.Ok 6 6 1 m7_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_2_1_0

def b16_30_15_4_0 : Bool := Fast.all (Fast.refute 6 16) 15 4 m16_30_15 d16_30_15_4_0
checked k16_30_15_4_0 : b16_30_15_4_0
theorem c16_30_15_4_0 : ∀ e ∈ d16_30_15_4_0, e.Ok 6 15 4 m16_30_15.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 16) k16_30_15_4_0


end ContactProofs.Enum.S6_16
