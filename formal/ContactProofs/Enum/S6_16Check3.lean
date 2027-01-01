/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 3. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e11_12_3 : Bool := Fast.both (kills 6 11 q11_12_3.flatten) (parts m11_12_3.flatten l11_12_3.flatten q11_12_3.flatten)
checked f11_12_3 : e11_12_3

def b13_18_4_4_23 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_23
checked k13_18_4_4_23 : b13_18_4_4_23
theorem c13_18_4_4_23 : ∀ e ∈ d13_18_4_4_23, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_23

def b13_18_4_4_33 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_33
checked k13_18_4_4_33 : b13_18_4_4_33
theorem c13_18_4_4_33 : ∀ e ∈ d13_18_4_4_33, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_33

def b13_18_4_4_43 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_43
checked k13_18_4_4_43 : b13_18_4_4_43
theorem c13_18_4_4_43 : ∀ e ∈ d13_18_4_4_43, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_43

def b13_18_4_4_53 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_53
checked k13_18_4_4_53 : b13_18_4_4_53
theorem c13_18_4_4_53 : ∀ e ∈ d13_18_4_4_53, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_53

def b13_18_4_4_63 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_63
checked k13_18_4_4_63 : b13_18_4_4_63
theorem c13_18_4_4_63 : ∀ e ∈ d13_18_4_4_63, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_63

def b13_18_4_4_73 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_73
checked k13_18_4_4_73 : b13_18_4_4_73
theorem c13_18_4_4_73 : ∀ e ∈ d13_18_4_4_73, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_73

def b13_18_4_4_83 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_83
checked k13_18_4_4_83 : b13_18_4_4_83
theorem c13_18_4_4_83 : ∀ e ∈ d13_18_4_4_83, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_83

def b13_18_4_4_93 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_93
checked k13_18_4_4_93 : b13_18_4_4_93
theorem c13_18_4_4_93 : ∀ e ∈ d13_18_4_4_93, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_93

def b13_18_4_4_103 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_103
checked k13_18_4_4_103 : b13_18_4_4_103
theorem c13_18_4_4_103 : ∀ e ∈ d13_18_4_4_103, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_103

def b13_18_4_4_113 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_113
checked k13_18_4_4_113 : b13_18_4_4_113
theorem c13_18_4_4_113 : ∀ e ∈ d13_18_4_4_113, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_113

def b11_10_4_4_0 : Bool := Fast.all (Fast.refute 6 11) 10 4 m11_10_4 d11_10_4_4_0
checked k11_10_4_4_0 : b11_10_4_4_0
theorem c11_10_4_4_0 : ∀ e ∈ d11_10_4_4_0, e.Ok 6 10 4 m11_10_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_10_4_4_0

def b11_12_3_3_9 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_9
checked k11_12_3_3_9 : b11_12_3_3_9
theorem c11_12_3_3_9 : ∀ e ∈ d11_12_3_3_9, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_9

def b11_11_3_3_1 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_11_3 d11_11_3_3_1
checked k11_11_3_3_1 : b11_11_3_3_1
theorem c11_11_3_3_1 : ∀ e ∈ d11_11_3_3_1, e.Ok 6 10 3 m11_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_3_3_1

def b14_22_4_4_3 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_3
checked k14_22_4_4_3 : b14_22_4_4_3
theorem c14_22_4_4_3 : ∀ e ∈ d14_22_4_4_3, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_3

def b14_22_4_4_13 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_13
checked k14_22_4_4_13 : b14_22_4_4_13
theorem c14_22_4_4_13 : ∀ e ∈ d14_22_4_4_13, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_13

def b14_22_4_4_23 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_23
checked k14_22_4_4_23 : b14_22_4_4_23
theorem c14_22_4_4_23 : ∀ e ∈ d14_22_4_4_23, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_23

def b14_22_4_4_33 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_33
checked k14_22_4_4_33 : b14_22_4_4_33
theorem c14_22_4_4_33 : ∀ e ∈ d14_22_4_4_33, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_33

def b14_22_4_4_43 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_43
checked k14_22_4_4_43 : b14_22_4_4_43
theorem c14_22_4_4_43 : ∀ e ∈ d14_22_4_4_43, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_43

def b14_22_4_4_53 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_53
checked k14_22_4_4_53 : b14_22_4_4_53
theorem c14_22_4_4_53 : ∀ e ∈ d14_22_4_4_53, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_53

def b14_22_4_4_63 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_63
checked k14_22_4_4_63 : b14_22_4_4_63
theorem c14_22_4_4_63 : ∀ e ∈ d14_22_4_4_63, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_63

def b14_22_4_4_73 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_73
checked k14_22_4_4_73 : b14_22_4_4_73
theorem c14_22_4_4_73 : ∀ e ∈ d14_22_4_4_73, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_73

def b14_22_4_4_83 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_83
checked k14_22_4_4_83 : b14_22_4_4_83
theorem c14_22_4_4_83 : ∀ e ∈ d14_22_4_4_83, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_83

def b14_22_4_4_93 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_93
checked k14_22_4_4_93 : b14_22_4_4_93
theorem c14_22_4_4_93 : ∀ e ∈ d14_22_4_4_93, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_93

def b14_22_4_4_103 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_103
checked k14_22_4_4_103 : b14_22_4_4_103
theorem c14_22_4_4_103 : ∀ e ∈ d14_22_4_4_103, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_103

def b14_22_4_4_113 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_113
checked k14_22_4_4_113 : b14_22_4_4_113
theorem c14_22_4_4_113 : ∀ e ∈ d14_22_4_4_113, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_113

def b14_22_4_4_123 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_123
checked k14_22_4_4_123 : b14_22_4_4_123
theorem c14_22_4_4_123 : ∀ e ∈ d14_22_4_4_123, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_123

def b14_22_4_4_133 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_133
checked k14_22_4_4_133 : b14_22_4_4_133
theorem c14_22_4_4_133 : ∀ e ∈ d14_22_4_4_133, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_133

def b14_22_4_4_143 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_143
checked k14_22_4_4_143 : b14_22_4_4_143
theorem c14_22_4_4_143 : ∀ e ∈ d14_22_4_4_143, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_143

def b14_22_4_4_153 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_153
checked k14_22_4_4_153 : b14_22_4_4_153
theorem c14_22_4_4_153 : ∀ e ∈ d14_22_4_4_153, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_153

def b14_22_4_4_163 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_163
checked k14_22_4_4_163 : b14_22_4_4_163
theorem c14_22_4_4_163 : ∀ e ∈ d14_22_4_4_163, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_163

def b14_22_4_4_173 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_173
checked k14_22_4_4_173 : b14_22_4_4_173
theorem c14_22_4_4_173 : ∀ e ∈ d14_22_4_4_173, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_173

def b14_22_4_4_183 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_183
checked k14_22_4_4_183 : b14_22_4_4_183
theorem c14_22_4_4_183 : ∀ e ∈ d14_22_4_4_183, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_183

def b14_22_4_4_193 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_193
checked k14_22_4_4_193 : b14_22_4_4_193
theorem c14_22_4_4_193 : ∀ e ∈ d14_22_4_4_193, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_193

def b10_9_3_3_0 : Bool := Fast.all (Fast.refute 6 10) 9 3 m10_9_3 d10_9_3_3_0
checked k10_9_3_3_0 : b10_9_3_3_0
theorem c10_9_3_3_0 : ∀ e ∈ d10_9_3_3_0, e.Ok 6 9 3 m10_9_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_9_3_3_0

def b12_14_4_4_7 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_7
checked k12_14_4_4_7 : b12_14_4_4_7
theorem c12_14_4_4_7 : ∀ e ∈ d12_14_4_4_7, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_7

def b13_18_4_3_0 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_0
checked k13_18_4_3_0 : b13_18_4_3_0
theorem c13_18_4_3_0 : ∀ e ∈ d13_18_4_3_0, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_0

def b13_18_4_3_11 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_11
checked k13_18_4_3_11 : b13_18_4_3_11
theorem c13_18_4_3_11 : ∀ e ∈ d13_18_4_3_11, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_11

def b13_18_4_3_22 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_22
checked k13_18_4_3_22 : b13_18_4_3_22
theorem c13_18_4_3_22 : ∀ e ∈ d13_18_4_3_22, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_22

def b15_26_4_4_3 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_3
checked k15_26_4_4_3 : b15_26_4_4_3
theorem c15_26_4_4_3 : ∀ e ∈ d15_26_4_4_3, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_3

def b15_26_4_4_14 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_14
checked k15_26_4_4_14 : b15_26_4_4_14
theorem c15_26_4_4_14 : ∀ e ∈ d15_26_4_4_14, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_14

def b15_26_4_4_25 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_25
checked k15_26_4_4_25 : b15_26_4_4_25
theorem c15_26_4_4_25 : ∀ e ∈ d15_26_4_4_25, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_25

def b15_26_4_4_36 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_36
checked k15_26_4_4_36 : b15_26_4_4_36
theorem c15_26_4_4_36 : ∀ e ∈ d15_26_4_4_36, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_36

def b15_26_4_4_47 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_47
checked k15_26_4_4_47 : b15_26_4_4_47
theorem c15_26_4_4_47 : ∀ e ∈ d15_26_4_4_47, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_47

def b10_9_2_2_0 : Bool := Fast.all (Fast.refute 6 10) 9 2 m10_9_2 d10_9_2_2_0
checked k10_9_2_2_0 : b10_9_2_2_0
theorem c10_9_2_2_0 : ∀ e ∈ d10_9_2_2_0, e.Ok 6 9 2 m10_9_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_9_2_2_0

def b10_7_3_2_0 : Bool := Fast.all (Fast.refute 6 10) 9 2 m10_7_3 d10_7_3_2_0
checked k10_7_3_2_0 : b10_7_3_2_0
theorem c10_7_3_2_0 : ∀ e ∈ d10_7_3_2_0, e.Ok 6 9 2 m10_7_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_7_3_2_0

def a10_9_3_3 : Bool := Fast.names d10_9_3_3 l9_6_3.flatten
checked h10_9_3_3 : a10_9_3_3
theorem n10_9_3_3 : d10_9_3_3.map Entry.graph = l9_6_3.flatten := Fast.names_sound h10_9_3_3

def a11_11_3_2 : Bool := Fast.names d11_11_3_2 l10_9_2.flatten
checked h11_11_3_2 : a11_11_3_2
theorem n11_11_3_2 : d11_11_3_2.map Entry.graph = l10_9_2.flatten := Fast.names_sound h11_11_3_2

def a10_7_3_3 : Bool := Fast.names d10_7_3_3 m9_4_3.flatten
checked h10_7_3_3 : a10_7_3_3
theorem n10_7_3_3 : d10_7_3_3.map Entry.graph = m9_4_3.flatten := Fast.names_sound h10_7_3_3

def b7_2_2_2_0 : Bool := Fast.all (Fast.refute 6 7) 6 2 m7_2_2 d7_2_2_2_0
checked k7_2_2_2_0 : b7_2_2_2_0
theorem c7_2_2_2_0 : ∀ e ∈ d7_2_2_2_0, e.Ok 6 6 2 m7_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_2_2_2_0

def a8_3_3_1 : Bool := Fast.names d8_3_3_1 m7_2_1.flatten
checked h8_3_3_1 : a8_3_3_1
theorem n8_3_3_1 : d8_3_3_1.map Entry.graph = m7_2_1.flatten := Fast.names_sound h8_3_3_1

def a9_4_2_1 : Bool := Fast.names d9_4_2_1 m8_3_1.flatten
checked h9_4_2_1 : a9_4_2_1
theorem n9_4_2_1 : d9_4_2_1.map Entry.graph = m8_3_1.flatten := Fast.names_sound h9_4_2_1

def b8_2_2_1_0 : Bool := Fast.all (Fast.refute 6 8) 7 1 m8_2_2 d8_2_2_1_0
checked k8_2_2_1_0 : b8_2_2_1_0
theorem c8_2_2_1_0 : ∀ e ∈ d8_2_2_1_0, e.Ok 6 7 1 m8_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_2_2_1_0

def b7_1_1_1_0 : Bool := Fast.all (Fast.refute 6 7) 6 1 m7_1_1 d7_1_1_1_0
checked k7_1_1_1_0 : b7_1_1_1_0
theorem c7_1_1_1_0 : ∀ e ∈ d7_1_1_1_0, e.Ok 6 6 1 m7_1_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_1_1_1_0


end ContactProofs.Enum.S6_16
