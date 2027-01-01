/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 4. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e12_14_4 : Bool := Fast.both (kills 6 12 q12_14_4.flatten) (parts m12_14_4.flatten l12_14_4.flatten q12_14_4.flatten)
checked f12_14_4 : e12_14_4

def b12_14_4_3_9 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_9
checked k12_14_4_3_9 : b12_14_4_3_9
theorem c12_14_4_3_9 : ∀ e ∈ d12_14_4_3_9, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_9

def b13_18_4_4_6 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_6
checked k13_18_4_4_6 : b13_18_4_4_6
theorem c13_18_4_4_6 : ∀ e ∈ d13_18_4_4_6, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_6

def b13_18_4_4_15 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_15
checked k13_18_4_4_15 : b13_18_4_4_15
theorem c13_18_4_4_15 : ∀ e ∈ d13_18_4_4_15, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_15

def b13_18_4_4_25 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_25
checked k13_18_4_4_25 : b13_18_4_4_25
theorem c13_18_4_4_25 : ∀ e ∈ d13_18_4_4_25, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_25

def b13_18_4_4_35 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_35
checked k13_18_4_4_35 : b13_18_4_4_35
theorem c13_18_4_4_35 : ∀ e ∈ d13_18_4_4_35, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_35

def b13_18_4_4_45 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_45
checked k13_18_4_4_45 : b13_18_4_4_45
theorem c13_18_4_4_45 : ∀ e ∈ d13_18_4_4_45, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_45

def b13_18_4_4_55 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_55
checked k13_18_4_4_55 : b13_18_4_4_55
theorem c13_18_4_4_55 : ∀ e ∈ d13_18_4_4_55, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_55

def b13_18_4_4_65 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_65
checked k13_18_4_4_65 : b13_18_4_4_65
theorem c13_18_4_4_65 : ∀ e ∈ d13_18_4_4_65, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_65

def b13_18_4_4_75 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_75
checked k13_18_4_4_75 : b13_18_4_4_75
theorem c13_18_4_4_75 : ∀ e ∈ d13_18_4_4_75, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_75

def b13_18_4_4_85 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_85
checked k13_18_4_4_85 : b13_18_4_4_85
theorem c13_18_4_4_85 : ∀ e ∈ d13_18_4_4_85, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_85

def b13_18_4_4_95 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_95
checked k13_18_4_4_95 : b13_18_4_4_95
theorem c13_18_4_4_95 : ∀ e ∈ d13_18_4_4_95, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_95

def b13_18_4_4_105 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_105
checked k13_18_4_4_105 : b13_18_4_4_105
theorem c13_18_4_4_105 : ∀ e ∈ d13_18_4_4_105, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_105

def b13_18_4_4_115 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_115
checked k13_18_4_4_115 : b13_18_4_4_115
theorem c13_18_4_4_115 : ∀ e ∈ d13_18_4_4_115, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_115

def b11_12_3_3_1 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_1
checked k11_12_3_3_1 : b11_12_3_3_1
theorem c11_12_3_3_1 : ∀ e ∈ d11_12_3_3_1, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_1

def b11_12_3_3_11 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_11
checked k11_12_3_3_11 : b11_12_3_3_11
theorem c11_12_3_3_11 : ∀ e ∈ d11_12_3_3_11, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_11

def b11_11_3_3_3 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_11_3 d11_11_3_3_3
checked k11_11_3_3_3 : b11_11_3_3_3
theorem c11_11_3_3_3 : ∀ e ∈ d11_11_3_3_3, e.Ok 6 10 3 m11_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_3_3_3

def b14_22_4_4_5 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_5
checked k14_22_4_4_5 : b14_22_4_4_5
theorem c14_22_4_4_5 : ∀ e ∈ d14_22_4_4_5, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_5

def b14_22_4_4_15 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_15
checked k14_22_4_4_15 : b14_22_4_4_15
theorem c14_22_4_4_15 : ∀ e ∈ d14_22_4_4_15, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_15

def b14_22_4_4_25 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_25
checked k14_22_4_4_25 : b14_22_4_4_25
theorem c14_22_4_4_25 : ∀ e ∈ d14_22_4_4_25, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_25

def b14_22_4_4_35 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_35
checked k14_22_4_4_35 : b14_22_4_4_35
theorem c14_22_4_4_35 : ∀ e ∈ d14_22_4_4_35, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_35

def b14_22_4_4_45 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_45
checked k14_22_4_4_45 : b14_22_4_4_45
theorem c14_22_4_4_45 : ∀ e ∈ d14_22_4_4_45, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_45

def b14_22_4_4_55 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_55
checked k14_22_4_4_55 : b14_22_4_4_55
theorem c14_22_4_4_55 : ∀ e ∈ d14_22_4_4_55, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_55

def b14_22_4_4_65 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_65
checked k14_22_4_4_65 : b14_22_4_4_65
theorem c14_22_4_4_65 : ∀ e ∈ d14_22_4_4_65, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_65

def b14_22_4_4_75 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_75
checked k14_22_4_4_75 : b14_22_4_4_75
theorem c14_22_4_4_75 : ∀ e ∈ d14_22_4_4_75, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_75

def b14_22_4_4_85 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_85
checked k14_22_4_4_85 : b14_22_4_4_85
theorem c14_22_4_4_85 : ∀ e ∈ d14_22_4_4_85, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_85

def b14_22_4_4_95 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_95
checked k14_22_4_4_95 : b14_22_4_4_95
theorem c14_22_4_4_95 : ∀ e ∈ d14_22_4_4_95, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_95

def b14_22_4_4_105 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_105
checked k14_22_4_4_105 : b14_22_4_4_105
theorem c14_22_4_4_105 : ∀ e ∈ d14_22_4_4_105, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_105

def b14_22_4_4_115 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_115
checked k14_22_4_4_115 : b14_22_4_4_115
theorem c14_22_4_4_115 : ∀ e ∈ d14_22_4_4_115, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_115

def b14_22_4_4_125 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_125
checked k14_22_4_4_125 : b14_22_4_4_125
theorem c14_22_4_4_125 : ∀ e ∈ d14_22_4_4_125, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_125

def b14_22_4_4_135 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_135
checked k14_22_4_4_135 : b14_22_4_4_135
theorem c14_22_4_4_135 : ∀ e ∈ d14_22_4_4_135, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_135

def b14_22_4_4_145 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_145
checked k14_22_4_4_145 : b14_22_4_4_145
theorem c14_22_4_4_145 : ∀ e ∈ d14_22_4_4_145, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_145

def b14_22_4_4_155 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_155
checked k14_22_4_4_155 : b14_22_4_4_155
theorem c14_22_4_4_155 : ∀ e ∈ d14_22_4_4_155, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_155

def b14_22_4_4_165 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_165
checked k14_22_4_4_165 : b14_22_4_4_165
theorem c14_22_4_4_165 : ∀ e ∈ d14_22_4_4_165, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_165

def b14_22_4_4_175 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_175
checked k14_22_4_4_175 : b14_22_4_4_175
theorem c14_22_4_4_175 : ∀ e ∈ d14_22_4_4_175, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_175

def b14_22_4_4_185 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_185
checked k14_22_4_4_185 : b14_22_4_4_185
theorem c14_22_4_4_185 : ∀ e ∈ d14_22_4_4_185, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_185

def b14_22_4_4_195 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_195
checked k14_22_4_4_195 : b14_22_4_4_195
theorem c14_22_4_4_195 : ∀ e ∈ d14_22_4_4_195, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_195

def b10_8_3_3_0 : Bool := Fast.all (Fast.refute 6 10) 9 3 m10_8_3 d10_8_3_3_0
checked k10_8_3_3_0 : b10_8_3_3_0
theorem c10_8_3_3_0 : ∀ e ∈ d10_8_3_3_0, e.Ok 6 9 3 m10_8_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_8_3_3_0

def b12_14_4_4_10 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_10
checked k12_14_4_4_10 : b12_14_4_4_10
theorem c12_14_4_4_10 : ∀ e ∈ d12_14_4_4_10, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_10

def b13_18_4_3_3 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_3
checked k13_18_4_3_3 : b13_18_4_3_3
theorem c13_18_4_3_3 : ∀ e ∈ d13_18_4_3_3, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_3

def b13_18_4_3_14 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_14
checked k13_18_4_3_14 : b13_18_4_3_14
theorem c13_18_4_3_14 : ∀ e ∈ d13_18_4_3_14, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_14

def b13_18_4_3_25 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_25
checked k13_18_4_3_25 : b13_18_4_3_25
theorem c13_18_4_3_25 : ∀ e ∈ d13_18_4_3_25, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_25

def b15_26_4_4_9 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_9
checked k15_26_4_4_9 : b15_26_4_4_9
theorem c15_26_4_4_9 : ∀ e ∈ d15_26_4_4_9, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_9

def b15_26_4_4_20 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_20
checked k15_26_4_4_20 : b15_26_4_4_20
theorem c15_26_4_4_20 : ∀ e ∈ d15_26_4_4_20, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_20

def b15_26_4_4_31 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_31
checked k15_26_4_4_31 : b15_26_4_4_31
theorem c15_26_4_4_31 : ∀ e ∈ d15_26_4_4_31, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_31

def b15_26_4_4_42 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_42
checked k15_26_4_4_42 : b15_26_4_4_42
theorem c15_26_4_4_42 : ∀ e ∈ d15_26_4_4_42, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_42

def b11_10_4_4_1 : Bool := Fast.all (Fast.refute 6 11) 10 4 m11_10_4 d11_10_4_4_1
checked k11_10_4_4_1 : b11_10_4_4_1
theorem c11_10_4_4_1 : ∀ e ∈ d11_10_4_4_1, e.Ok 6 10 4 m11_10_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_10_4_4_1

def b13_18_4_4_123 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_123
checked k13_18_4_4_123 : b13_18_4_4_123
theorem c13_18_4_4_123 : ∀ e ∈ d13_18_4_4_123, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_123

def b10_8_3_3_1 : Bool := Fast.all (Fast.refute 6 10) 9 3 m10_8_3 d10_8_3_3_1
checked k10_8_3_3_1 : b10_8_3_3_1
theorem c10_8_3_3_1 : ∀ e ∈ d10_8_3_3_1, e.Ok 6 9 3 m10_8_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_8_3_3_1

def a11_10_4_3 : Bool := Fast.names d11_10_4_3 l10_7_3.flatten
checked h11_10_4_3 : a11_10_4_3
theorem n11_10_4_3 : d11_10_4_3.map Entry.graph = l10_7_3.flatten := Fast.names_sound h11_10_4_3

def a10_7_3_2 : Bool := Fast.names d10_7_3_2 m9_5_2.flatten
checked h10_7_3_2 : a10_7_3_2
theorem n10_7_3_2 : d10_7_3_2.map Entry.graph = m9_5_2.flatten := Fast.names_sound h10_7_3_2

def a9_5_2_2 : Bool := Fast.names d9_5_2_2 m8_3_2.flatten
checked h9_5_2_2 : a9_5_2_2
theorem n9_5_2_2 : d9_5_2_2.map Entry.graph = m8_3_2.flatten := Fast.names_sound h9_5_2_2

def a5_1_1_1 : Bool := Fast.names d5_1_1_1 m4_0_0.flatten
checked h5_1_1_1 : a5_1_1_1
theorem n5_1_1_1 : d5_1_1_1.map Entry.graph = m4_0_0.flatten := Fast.names_sound h5_1_1_1

def a7_2_1_1 : Bool := Fast.names d7_2_1_1 m6_1_1.flatten
checked h7_2_1_1 : a7_2_1_1
theorem n7_2_1_1 : d7_2_1_1.map Entry.graph = m6_1_1.flatten := Fast.names_sound h7_2_1_1

def a9_4_3_1 : Bool := Fast.names d9_4_3_1 m8_3_1.flatten
checked h9_4_3_1 : a9_4_3_1
theorem n9_4_3_1 : d9_4_3_1.map Entry.graph = m8_3_1.flatten := Fast.names_sound h9_4_3_1

def b8_3_3_1_0 : Bool := Fast.all (Fast.refute 6 8) 7 1 m8_3_3 d8_3_3_1_0
checked k8_3_3_1_0 : b8_3_3_1_0
theorem c8_3_3_1_0 : ∀ e ∈ d8_3_3_1_0, e.Ok 6 7 1 m8_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_3_3_1_0

def b8_2_1_1_0 : Bool := Fast.all (Fast.refute 6 8) 7 1 m8_2_1 d8_2_1_1_0
checked k8_2_1_1_0 : b8_2_1_1_0
theorem c8_2_1_1_0 : ∀ e ∈ d8_2_1_1_0, e.Ok 6 7 1 m8_2_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_2_1_1_0


end ContactProofs.Enum.S6_16
