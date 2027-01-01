/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 7. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e15_26_4 : Bool := Fast.both (kills 6 15 q15_26_4.flatten) (parts m15_26_4.flatten l15_26_4.flatten q15_26_4.flatten)
checked f15_26_4 : e15_26_4

def b12_15_3_3_19 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_19
checked k12_15_3_3_19 : b12_15_3_3_19
theorem c12_15_3_3_19 : ∀ e ∈ d12_15_3_3_19, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_19

def b12_15_3_3_25 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_25
checked k12_15_3_3_25 : b12_15_3_3_25
theorem c12_15_3_3_25 : ∀ e ∈ d12_15_3_3_25, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_25

def b12_15_3_3_31 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_31
checked k12_15_3_3_31 : b12_15_3_3_31
theorem c12_15_3_3_31 : ∀ e ∈ d12_15_3_3_31, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_31

def b12_14_4_3_0 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_0
checked k12_14_4_3_0 : b12_14_4_3_0
theorem c12_14_4_3_0 : ∀ e ∈ d12_14_4_3_0, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_0

def b12_14_4_3_8 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_8
checked k12_14_4_3_8 : b12_14_4_3_8
theorem c12_14_4_3_8 : ∀ e ∈ d12_14_4_3_8, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_8

def b13_18_4_4_5 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_5
checked k13_18_4_4_5 : b13_18_4_4_5
theorem c13_18_4_4_5 : ∀ e ∈ d13_18_4_4_5, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_5

def b13_18_4_4_14 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_14
checked k13_18_4_4_14 : b13_18_4_4_14
theorem c13_18_4_4_14 : ∀ e ∈ d13_18_4_4_14, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_14

def b13_18_4_4_24 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_24
checked k13_18_4_4_24 : b13_18_4_4_24
theorem c13_18_4_4_24 : ∀ e ∈ d13_18_4_4_24, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_24

def b13_18_4_4_34 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_34
checked k13_18_4_4_34 : b13_18_4_4_34
theorem c13_18_4_4_34 : ∀ e ∈ d13_18_4_4_34, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_34

def b13_18_4_4_44 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_44
checked k13_18_4_4_44 : b13_18_4_4_44
theorem c13_18_4_4_44 : ∀ e ∈ d13_18_4_4_44, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_44

def b13_18_4_4_54 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_54
checked k13_18_4_4_54 : b13_18_4_4_54
theorem c13_18_4_4_54 : ∀ e ∈ d13_18_4_4_54, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_54

def b13_18_4_4_64 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_64
checked k13_18_4_4_64 : b13_18_4_4_64
theorem c13_18_4_4_64 : ∀ e ∈ d13_18_4_4_64, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_64

def b13_18_4_4_74 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_74
checked k13_18_4_4_74 : b13_18_4_4_74
theorem c13_18_4_4_74 : ∀ e ∈ d13_18_4_4_74, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_74

def b13_18_4_4_84 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_84
checked k13_18_4_4_84 : b13_18_4_4_84
theorem c13_18_4_4_84 : ∀ e ∈ d13_18_4_4_84, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_84

def b13_18_4_4_94 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_94
checked k13_18_4_4_94 : b13_18_4_4_94
theorem c13_18_4_4_94 : ∀ e ∈ d13_18_4_4_94, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_94

def b13_18_4_4_104 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_104
checked k13_18_4_4_104 : b13_18_4_4_104
theorem c13_18_4_4_104 : ∀ e ∈ d13_18_4_4_104, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_104

def b13_18_4_4_114 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_114
checked k13_18_4_4_114 : b13_18_4_4_114
theorem c13_18_4_4_114 : ∀ e ∈ d13_18_4_4_114, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_114

def b11_12_3_3_0 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_0
checked k11_12_3_3_0 : b11_12_3_3_0
theorem c11_12_3_3_0 : ∀ e ∈ d11_12_3_3_0, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_0

def b11_12_3_3_10 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_10
checked k11_12_3_3_10 : b11_12_3_3_10
theorem c11_12_3_3_10 : ∀ e ∈ d11_12_3_3_10, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_10

def b11_11_3_3_2 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_11_3 d11_11_3_3_2
checked k11_11_3_3_2 : b11_11_3_3_2
theorem c11_11_3_3_2 : ∀ e ∈ d11_11_3_3_2, e.Ok 6 10 3 m11_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_3_3_2

def b14_22_4_4_4 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_4
checked k14_22_4_4_4 : b14_22_4_4_4
theorem c14_22_4_4_4 : ∀ e ∈ d14_22_4_4_4, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_4

def b14_22_4_4_14 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_14
checked k14_22_4_4_14 : b14_22_4_4_14
theorem c14_22_4_4_14 : ∀ e ∈ d14_22_4_4_14, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_14

def b14_22_4_4_24 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_24
checked k14_22_4_4_24 : b14_22_4_4_24
theorem c14_22_4_4_24 : ∀ e ∈ d14_22_4_4_24, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_24

def b14_22_4_4_34 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_34
checked k14_22_4_4_34 : b14_22_4_4_34
theorem c14_22_4_4_34 : ∀ e ∈ d14_22_4_4_34, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_34

def b14_22_4_4_44 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_44
checked k14_22_4_4_44 : b14_22_4_4_44
theorem c14_22_4_4_44 : ∀ e ∈ d14_22_4_4_44, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_44

def b14_22_4_4_54 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_54
checked k14_22_4_4_54 : b14_22_4_4_54
theorem c14_22_4_4_54 : ∀ e ∈ d14_22_4_4_54, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_54

def b14_22_4_4_64 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_64
checked k14_22_4_4_64 : b14_22_4_4_64
theorem c14_22_4_4_64 : ∀ e ∈ d14_22_4_4_64, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_64

def b14_22_4_4_74 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_74
checked k14_22_4_4_74 : b14_22_4_4_74
theorem c14_22_4_4_74 : ∀ e ∈ d14_22_4_4_74, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_74

def b14_22_4_4_84 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_84
checked k14_22_4_4_84 : b14_22_4_4_84
theorem c14_22_4_4_84 : ∀ e ∈ d14_22_4_4_84, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_84

def b14_22_4_4_94 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_94
checked k14_22_4_4_94 : b14_22_4_4_94
theorem c14_22_4_4_94 : ∀ e ∈ d14_22_4_4_94, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_94

def b14_22_4_4_104 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_104
checked k14_22_4_4_104 : b14_22_4_4_104
theorem c14_22_4_4_104 : ∀ e ∈ d14_22_4_4_104, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_104

def b14_22_4_4_114 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_114
checked k14_22_4_4_114 : b14_22_4_4_114
theorem c14_22_4_4_114 : ∀ e ∈ d14_22_4_4_114, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_114

def b14_22_4_4_124 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_124
checked k14_22_4_4_124 : b14_22_4_4_124
theorem c14_22_4_4_124 : ∀ e ∈ d14_22_4_4_124, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_124

def b14_22_4_4_134 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_134
checked k14_22_4_4_134 : b14_22_4_4_134
theorem c14_22_4_4_134 : ∀ e ∈ d14_22_4_4_134, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_134

def b14_22_4_4_144 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_144
checked k14_22_4_4_144 : b14_22_4_4_144
theorem c14_22_4_4_144 : ∀ e ∈ d14_22_4_4_144, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_144

def b14_22_4_4_154 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_154
checked k14_22_4_4_154 : b14_22_4_4_154
theorem c14_22_4_4_154 : ∀ e ∈ d14_22_4_4_154, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_154

def b14_22_4_4_164 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_164
checked k14_22_4_4_164 : b14_22_4_4_164
theorem c14_22_4_4_164 : ∀ e ∈ d14_22_4_4_164, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_164

def b14_22_4_4_174 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_174
checked k14_22_4_4_174 : b14_22_4_4_174
theorem c14_22_4_4_174 : ∀ e ∈ d14_22_4_4_174, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_174

def b14_22_4_4_184 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_184
checked k14_22_4_4_184 : b14_22_4_4_184
theorem c14_22_4_4_184 : ∀ e ∈ d14_22_4_4_184, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_184

def b14_22_4_4_194 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_194
checked k14_22_4_4_194 : b14_22_4_4_194
theorem c14_22_4_4_194 : ∀ e ∈ d14_22_4_4_194, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_194

def b10_9_3_3_1 : Bool := Fast.all (Fast.refute 6 10) 9 3 m10_9_3 d10_9_3_3_1
checked k10_9_3_3_1 : b10_9_3_3_1
theorem c10_9_3_3_1 : ∀ e ∈ d10_9_3_3_1, e.Ok 6 9 3 m10_9_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_9_3_3_1

def b12_14_4_4_8 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_8
checked k12_14_4_4_8 : b12_14_4_4_8
theorem c12_14_4_4_8 : ∀ e ∈ d12_14_4_4_8, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_8

def b13_18_4_3_1 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_1
checked k13_18_4_3_1 : b13_18_4_3_1
theorem c13_18_4_3_1 : ∀ e ∈ d13_18_4_3_1, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_1

def b13_18_4_3_12 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_12
checked k13_18_4_3_12 : b13_18_4_3_12
theorem c13_18_4_3_12 : ∀ e ∈ d13_18_4_3_12, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_12

def b13_18_4_3_23 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_23
checked k13_18_4_3_23 : b13_18_4_3_23
theorem c13_18_4_3_23 : ∀ e ∈ d13_18_4_3_23, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_23

def b15_26_4_4_4 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_4
checked k15_26_4_4_4 : b15_26_4_4_4
theorem c15_26_4_4_4 : ∀ e ∈ d15_26_4_4_4, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_4

def b15_26_4_4_15 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_15
checked k15_26_4_4_15 : b15_26_4_4_15
theorem c15_26_4_4_15 : ∀ e ∈ d15_26_4_4_15, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_15

def b15_26_4_4_26 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_26
checked k15_26_4_4_26 : b15_26_4_4_26
theorem c15_26_4_4_26 : ∀ e ∈ d15_26_4_4_26, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_26

def b15_26_4_4_37 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_37
checked k15_26_4_4_37 : b15_26_4_4_37
theorem c15_26_4_4_37 : ∀ e ∈ d15_26_4_4_37, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_37

def b12_15_3_3_39 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_39
checked k12_15_3_3_39 : b12_15_3_3_39
theorem c12_15_3_3_39 : ∀ e ∈ d12_15_3_3_39, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_39

def a12_14_4_3 : Bool := Fast.names d12_14_4_3 l11_11_3.flatten
checked h12_14_4_3 : a12_14_4_3
theorem n12_14_4_3 : d12_14_4_3.map Entry.graph = l11_11_3.flatten := Fast.names_sound h12_14_4_3

def a12_14_4_4 : Bool := Fast.names d12_14_4_4 l11_10_4.flatten
checked h12_14_4_4 : a12_14_4_4
theorem n12_14_4_4 : d12_14_4_4.map Entry.graph = l11_10_4.flatten := Fast.names_sound h12_14_4_4

def b9_5_3_3_0 : Bool := Fast.all (Fast.refute 6 9) 8 3 m9_5_3 d9_5_3_3_0
checked k9_5_3_3_0 : b9_5_3_3_0
theorem c9_5_3_3_0 : ∀ e ∈ d9_5_3_3_0, e.Ok 6 8 3 m9_5_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_5_3_3_0

def a11_10_4_2 : Bool := Fast.names d11_10_4_2 l10_8_2.flatten
checked h11_10_4_2 : a11_10_4_2
theorem n11_10_4_2 : d11_10_4_2.map Entry.graph = l10_8_2.flatten := Fast.names_sound h11_10_4_2

def b8_2_2_2_0 : Bool := Fast.all (Fast.refute 6 8) 7 2 m8_2_2 d8_2_2_2_0
checked k8_2_2_2_0 : b8_2_2_2_0
theorem c8_2_2_2_0 : ∀ e ∈ d8_2_2_2_0, e.Ok 6 7 2 m8_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_2_2_2_0

def a7_1_1_1 : Bool := Fast.names d7_1_1_1 m6_0_0.flatten
checked h7_1_1_1 : a7_1_1_1
theorem n7_1_1_1 : d7_1_1_1.map Entry.graph = m6_0_0.flatten := Fast.names_sound h7_1_1_1

def a9_4_3_3 : Bool := Fast.names d9_4_3_3 m8_1_1.flatten
checked h9_4_3_3 : a9_4_3_3
theorem n9_4_3_3 : d9_4_3_3.map Entry.graph = m8_1_1.flatten := Fast.names_sound h9_4_3_3

def b8_3_2_1_0 : Bool := Fast.all (Fast.refute 6 8) 7 1 m8_3_2 d8_3_2_1_0
checked k8_3_2_1_0 : b8_3_2_1_0
theorem c8_3_2_1_0 : ∀ e ∈ d8_3_2_1_0, e.Ok 6 7 1 m8_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_3_2_1_0

def b7_2_2_1_0 : Bool := Fast.all (Fast.refute 6 7) 6 1 m7_2_2 d7_2_2_1_0
checked k7_2_2_1_0 : b7_2_2_1_0
theorem c7_2_2_1_0 : ∀ e ∈ d7_2_2_1_0, e.Ok 6 6 1 m7_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_2_2_1_0


end ContactProofs.Enum.S6_16
