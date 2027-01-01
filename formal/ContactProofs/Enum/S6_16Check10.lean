/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 10. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e12_15_3 : Bool := Fast.both (kills 6 12 q12_15_3.flatten) (parts m12_15_3.flatten l12_15_3.flatten q12_15_3.flatten)
checked f12_15_3 : e12_15_3

def b12_15_3_3_6 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_6
checked k12_15_3_3_6 : b12_15_3_3_6
theorem c12_15_3_3_6 : ∀ e ∈ d12_15_3_3_6, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_6

def b12_15_3_3_9 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_9
checked k12_15_3_3_9 : b12_15_3_3_9
theorem c12_15_3_3_9 : ∀ e ∈ d12_15_3_3_9, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_9

def b12_15_3_3_12 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_12
checked k12_15_3_3_12 : b12_15_3_3_12
theorem c12_15_3_3_12 : ∀ e ∈ d12_15_3_3_12, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_12

def b12_15_3_3_16 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_16
checked k12_15_3_3_16 : b12_15_3_3_16
theorem c12_15_3_3_16 : ∀ e ∈ d12_15_3_3_16, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_16

def b12_15_3_3_22 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_22
checked k12_15_3_3_22 : b12_15_3_3_22
theorem c12_15_3_3_22 : ∀ e ∈ d12_15_3_3_22, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_22

def b12_15_3_3_28 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_28
checked k12_15_3_3_28 : b12_15_3_3_28
theorem c12_15_3_3_28 : ∀ e ∈ d12_15_3_3_28, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_28

def b12_15_3_3_35 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_35
checked k12_15_3_3_35 : b12_15_3_3_35
theorem c12_15_3_3_35 : ∀ e ∈ d12_15_3_3_35, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_35

def b12_14_4_3_4 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_4
checked k12_14_4_3_4 : b12_14_4_3_4
theorem c12_14_4_3_4 : ∀ e ∈ d12_14_4_3_4, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_4

def b13_18_4_4_1 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_1
checked k13_18_4_4_1 : b13_18_4_4_1
theorem c13_18_4_4_1 : ∀ e ∈ d13_18_4_4_1, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_1

def b13_18_4_4_10 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_10
checked k13_18_4_4_10 : b13_18_4_4_10
theorem c13_18_4_4_10 : ∀ e ∈ d13_18_4_4_10, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_10

def b13_18_4_4_19 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_19
checked k13_18_4_4_19 : b13_18_4_4_19
theorem c13_18_4_4_19 : ∀ e ∈ d13_18_4_4_19, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_19

def b13_18_4_4_29 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_29
checked k13_18_4_4_29 : b13_18_4_4_29
theorem c13_18_4_4_29 : ∀ e ∈ d13_18_4_4_29, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_29

def b13_18_4_4_39 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_39
checked k13_18_4_4_39 : b13_18_4_4_39
theorem c13_18_4_4_39 : ∀ e ∈ d13_18_4_4_39, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_39

def b13_18_4_4_49 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_49
checked k13_18_4_4_49 : b13_18_4_4_49
theorem c13_18_4_4_49 : ∀ e ∈ d13_18_4_4_49, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_49

def b13_18_4_4_59 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_59
checked k13_18_4_4_59 : b13_18_4_4_59
theorem c13_18_4_4_59 : ∀ e ∈ d13_18_4_4_59, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_59

def b13_18_4_4_69 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_69
checked k13_18_4_4_69 : b13_18_4_4_69
theorem c13_18_4_4_69 : ∀ e ∈ d13_18_4_4_69, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_69

def b13_18_4_4_79 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_79
checked k13_18_4_4_79 : b13_18_4_4_79
theorem c13_18_4_4_79 : ∀ e ∈ d13_18_4_4_79, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_79

def b13_18_4_4_89 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_89
checked k13_18_4_4_89 : b13_18_4_4_89
theorem c13_18_4_4_89 : ∀ e ∈ d13_18_4_4_89, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_89

def b13_18_4_4_99 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_99
checked k13_18_4_4_99 : b13_18_4_4_99
theorem c13_18_4_4_99 : ∀ e ∈ d13_18_4_4_99, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_99

def b13_18_4_4_109 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_109
checked k13_18_4_4_109 : b13_18_4_4_109
theorem c13_18_4_4_109 : ∀ e ∈ d13_18_4_4_109, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_109

def b13_18_4_4_119 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_119
checked k13_18_4_4_119 : b13_18_4_4_119
theorem c13_18_4_4_119 : ∀ e ∈ d13_18_4_4_119, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_119

def b11_12_3_3_5 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_5
checked k11_12_3_3_5 : b11_12_3_3_5
theorem c11_12_3_3_5 : ∀ e ∈ d11_12_3_3_5, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_5

def b11_12_3_3_15 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_15
checked k11_12_3_3_15 : b11_12_3_3_15
theorem c11_12_3_3_15 : ∀ e ∈ d11_12_3_3_15, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_15

def b11_10_4_3_1 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_10_4 d11_10_4_3_1
checked k11_10_4_3_1 : b11_10_4_3_1
theorem c11_10_4_3_1 : ∀ e ∈ d11_10_4_3_1, e.Ok 6 10 3 m11_10_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_10_4_3_1

def b14_22_4_4_9 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_9
checked k14_22_4_4_9 : b14_22_4_4_9
theorem c14_22_4_4_9 : ∀ e ∈ d14_22_4_4_9, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_9

def b14_22_4_4_19 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_19
checked k14_22_4_4_19 : b14_22_4_4_19
theorem c14_22_4_4_19 : ∀ e ∈ d14_22_4_4_19, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_19

def b14_22_4_4_29 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_29
checked k14_22_4_4_29 : b14_22_4_4_29
theorem c14_22_4_4_29 : ∀ e ∈ d14_22_4_4_29, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_29

def b14_22_4_4_39 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_39
checked k14_22_4_4_39 : b14_22_4_4_39
theorem c14_22_4_4_39 : ∀ e ∈ d14_22_4_4_39, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_39

def b14_22_4_4_49 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_49
checked k14_22_4_4_49 : b14_22_4_4_49
theorem c14_22_4_4_49 : ∀ e ∈ d14_22_4_4_49, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_49

def b14_22_4_4_59 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_59
checked k14_22_4_4_59 : b14_22_4_4_59
theorem c14_22_4_4_59 : ∀ e ∈ d14_22_4_4_59, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_59

def b14_22_4_4_69 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_69
checked k14_22_4_4_69 : b14_22_4_4_69
theorem c14_22_4_4_69 : ∀ e ∈ d14_22_4_4_69, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_69

def b14_22_4_4_79 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_79
checked k14_22_4_4_79 : b14_22_4_4_79
theorem c14_22_4_4_79 : ∀ e ∈ d14_22_4_4_79, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_79

def b14_22_4_4_89 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_89
checked k14_22_4_4_89 : b14_22_4_4_89
theorem c14_22_4_4_89 : ∀ e ∈ d14_22_4_4_89, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_89

def b14_22_4_4_99 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_99
checked k14_22_4_4_99 : b14_22_4_4_99
theorem c14_22_4_4_99 : ∀ e ∈ d14_22_4_4_99, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_99

def b14_22_4_4_109 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_109
checked k14_22_4_4_109 : b14_22_4_4_109
theorem c14_22_4_4_109 : ∀ e ∈ d14_22_4_4_109, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_109

def b14_22_4_4_119 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_119
checked k14_22_4_4_119 : b14_22_4_4_119
theorem c14_22_4_4_119 : ∀ e ∈ d14_22_4_4_119, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_119

def b14_22_4_4_129 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_129
checked k14_22_4_4_129 : b14_22_4_4_129
theorem c14_22_4_4_129 : ∀ e ∈ d14_22_4_4_129, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_129

def b14_22_4_4_139 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_139
checked k14_22_4_4_139 : b14_22_4_4_139
theorem c14_22_4_4_139 : ∀ e ∈ d14_22_4_4_139, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_139

def b14_22_4_4_149 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_149
checked k14_22_4_4_149 : b14_22_4_4_149
theorem c14_22_4_4_149 : ∀ e ∈ d14_22_4_4_149, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_149

def b14_22_4_4_159 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_159
checked k14_22_4_4_159 : b14_22_4_4_159
theorem c14_22_4_4_159 : ∀ e ∈ d14_22_4_4_159, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_159

def b14_22_4_4_169 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_169
checked k14_22_4_4_169 : b14_22_4_4_169
theorem c14_22_4_4_169 : ∀ e ∈ d14_22_4_4_169, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_169

def b14_22_4_4_179 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_179
checked k14_22_4_4_179 : b14_22_4_4_179
theorem c14_22_4_4_179 : ∀ e ∈ d14_22_4_4_179, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_179

def b14_22_4_4_189 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_189
checked k14_22_4_4_189 : b14_22_4_4_189
theorem c14_22_4_4_189 : ∀ e ∈ d14_22_4_4_189, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_189

def b14_22_4_4_199 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_199
checked k14_22_4_4_199 : b14_22_4_4_199
theorem c14_22_4_4_199 : ∀ e ∈ d14_22_4_4_199, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_199

def b12_14_4_4_2 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_2
checked k12_14_4_4_2 : b12_14_4_4_2
theorem c12_14_4_4_2 : ∀ e ∈ d12_14_4_4_2, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_2

def b12_14_4_4_13 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_13
checked k12_14_4_4_13 : b12_14_4_4_13
theorem c12_14_4_4_13 : ∀ e ∈ d12_14_4_4_13, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_13

def b13_18_4_3_6 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_6
checked k13_18_4_3_6 : b13_18_4_3_6
theorem c13_18_4_3_6 : ∀ e ∈ d13_18_4_3_6, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_6

def b13_18_4_3_17 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_17
checked k13_18_4_3_17 : b13_18_4_3_17
theorem c13_18_4_3_17 : ∀ e ∈ d13_18_4_3_17, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_17

def a13_18_4_4 : Bool := Fast.names d13_18_4_4 l12_14_4.flatten
checked h13_18_4_4 : a13_18_4_4
theorem n13_18_4_4 : d13_18_4_4.map Entry.graph = l12_14_4.flatten := Fast.names_sound h13_18_4_4

def b15_26_4_4_6 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_6
checked k15_26_4_4_6 : b15_26_4_4_6
theorem c15_26_4_4_6 : ∀ e ∈ d15_26_4_4_6, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_6

def b15_26_4_4_17 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_17
checked k15_26_4_4_17 : b15_26_4_4_17
theorem c15_26_4_4_17 : ∀ e ∈ d15_26_4_4_17, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_17

def b15_26_4_4_28 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_28
checked k15_26_4_4_28 : b15_26_4_4_28
theorem c15_26_4_4_28 : ∀ e ∈ d15_26_4_4_28, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_28

def b15_26_4_4_39 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_39
checked k15_26_4_4_39 : b15_26_4_4_39
theorem c15_26_4_4_39 : ∀ e ∈ d15_26_4_4_39, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_39

def e10_9_2 : Bool := Fast.both (kills 6 10 q10_9_2.flatten) (parts m10_9_2.flatten l10_9_2.flatten q10_9_2.flatten)
checked f10_9_2 : e10_9_2

def b11_11_3_2_0 : Bool := Fast.all (Fast.refute 6 11) 10 2 m11_11_3 d11_11_3_2_0
checked k11_11_3_2_0 : b11_11_3_2_0
theorem c11_11_3_2_0 : ∀ e ∈ d11_11_3_2_0, e.Ok 6 10 2 m11_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_3_2_0

def b10_6_4_2_0 : Bool := Fast.all (Fast.refute 6 10) 9 2 m10_6_4 d10_6_4_2_0
checked k10_6_4_2_0 : b10_6_4_2_0
theorem c10_6_4_2_0 : ∀ e ∈ d10_6_4_2_0, e.Ok 6 9 2 m10_6_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_6_4_2_0

def b9_5_2_2_0 : Bool := Fast.all (Fast.refute 6 9) 8 2 m9_5_2 d9_5_2_2_0
checked k9_5_2_2_0 : b9_5_2_2_0
theorem c9_5_2_2_0 : ∀ e ∈ d9_5_2_2_0, e.Ok 6 8 2 m9_5_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_5_2_2_0

def a9_6_3_2 : Bool := Fast.names d9_6_3_2 m8_4_2.flatten
checked h9_6_3_2 : a9_6_3_2
theorem n9_6_3_2 : d9_6_3_2.map Entry.graph = m8_4_2.flatten := Fast.names_sound h9_6_3_2

def b8_3_3_2_0 : Bool := Fast.all (Fast.refute 6 8) 7 2 m8_3_3 d8_3_3_2_0
checked k8_3_3_2_0 : b8_3_3_2_0
theorem c8_3_3_2_0 : ∀ e ∈ d8_3_3_2_0, e.Ok 6 7 2 m8_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_3_3_2_0

def a6_2_1_1 : Bool := Fast.names d6_2_1_1 m5_1_1.flatten
checked h6_2_1_1 : a6_2_1_1
theorem n6_2_1_1 : d6_2_1_1.map Entry.graph = m5_1_1.flatten := Fast.names_sound h6_2_1_1

def a8_3_3_2 : Bool := Fast.names d8_3_3_2 m7_1_1.flatten
checked h8_3_3_2 : a8_3_3_2
theorem n8_3_3_2 : d8_3_3_2.map Entry.graph = m7_1_1.flatten := Fast.names_sound h8_3_3_2

def a8_2_1_1 : Bool := Fast.names d8_2_1_1 m7_1_1.flatten
checked h8_2_1_1 : a8_2_1_1
theorem n8_2_1_1 : d8_2_1_1.map Entry.graph = m7_1_1.flatten := Fast.names_sound h8_2_1_1

def b6_2_1_1_0 : Bool := Fast.all (Fast.refute 6 6) 5 1 m6_2_1 d6_2_1_1_0
checked k6_2_1_1_0 : b6_2_1_1_0
theorem c6_2_1_1_0 : ∀ e ∈ d6_2_1_1_0, e.Ok 6 5 1 m6_2_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_2_1_1_0


end ContactProofs.Enum.S6_16
