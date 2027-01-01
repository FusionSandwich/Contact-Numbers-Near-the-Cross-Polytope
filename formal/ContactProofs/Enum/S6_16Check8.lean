/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 8. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e11_11_3 : Bool := Fast.both (kills 6 11 q11_11_3.flatten) (parts m11_11_3.flatten l11_11_3.flatten q11_11_3.flatten)
checked f11_11_3 : e11_11_3

def b12_15_3_3_18 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_18
checked k12_15_3_3_18 : b12_15_3_3_18
theorem c12_15_3_3_18 : ∀ e ∈ d12_15_3_3_18, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_18

def b12_15_3_3_24 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_24
checked k12_15_3_3_24 : b12_15_3_3_24
theorem c12_15_3_3_24 : ∀ e ∈ d12_15_3_3_24, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_24

def b12_15_3_3_30 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_30
checked k12_15_3_3_30 : b12_15_3_3_30
theorem c12_15_3_3_30 : ∀ e ∈ d12_15_3_3_30, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_30

def b12_15_3_3_37 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_37
checked k12_15_3_3_37 : b12_15_3_3_37
theorem c12_15_3_3_37 : ∀ e ∈ d12_15_3_3_37, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_37

def b12_14_4_3_6 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_6
checked k12_14_4_3_6 : b12_14_4_3_6
theorem c12_14_4_3_6 : ∀ e ∈ d12_14_4_3_6, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_6

def b13_18_4_4_3 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_3
checked k13_18_4_4_3 : b13_18_4_4_3
theorem c13_18_4_4_3 : ∀ e ∈ d13_18_4_4_3, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_3

def b13_18_4_4_12 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_12
checked k13_18_4_4_12 : b13_18_4_4_12
theorem c13_18_4_4_12 : ∀ e ∈ d13_18_4_4_12, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_12

def b13_18_4_4_21 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_21
checked k13_18_4_4_21 : b13_18_4_4_21
theorem c13_18_4_4_21 : ∀ e ∈ d13_18_4_4_21, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_21

def b13_18_4_4_31 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_31
checked k13_18_4_4_31 : b13_18_4_4_31
theorem c13_18_4_4_31 : ∀ e ∈ d13_18_4_4_31, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_31

def b13_18_4_4_41 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_41
checked k13_18_4_4_41 : b13_18_4_4_41
theorem c13_18_4_4_41 : ∀ e ∈ d13_18_4_4_41, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_41

def b13_18_4_4_51 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_51
checked k13_18_4_4_51 : b13_18_4_4_51
theorem c13_18_4_4_51 : ∀ e ∈ d13_18_4_4_51, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_51

def b13_18_4_4_61 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_61
checked k13_18_4_4_61 : b13_18_4_4_61
theorem c13_18_4_4_61 : ∀ e ∈ d13_18_4_4_61, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_61

def b13_18_4_4_71 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_71
checked k13_18_4_4_71 : b13_18_4_4_71
theorem c13_18_4_4_71 : ∀ e ∈ d13_18_4_4_71, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_71

def b13_18_4_4_81 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_81
checked k13_18_4_4_81 : b13_18_4_4_81
theorem c13_18_4_4_81 : ∀ e ∈ d13_18_4_4_81, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_81

def b13_18_4_4_91 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_91
checked k13_18_4_4_91 : b13_18_4_4_91
theorem c13_18_4_4_91 : ∀ e ∈ d13_18_4_4_91, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_91

def b13_18_4_4_101 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_101
checked k13_18_4_4_101 : b13_18_4_4_101
theorem c13_18_4_4_101 : ∀ e ∈ d13_18_4_4_101, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_101

def b13_18_4_4_111 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_111
checked k13_18_4_4_111 : b13_18_4_4_111
theorem c13_18_4_4_111 : ∀ e ∈ d13_18_4_4_111, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_111

def b13_18_4_4_121 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_121
checked k13_18_4_4_121 : b13_18_4_4_121
theorem c13_18_4_4_121 : ∀ e ∈ d13_18_4_4_121, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_121

def b11_12_3_3_7 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_7
checked k11_12_3_3_7 : b11_12_3_3_7
theorem c11_12_3_3_7 : ∀ e ∈ d11_12_3_3_7, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_7

def b11_12_3_3_17 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_17
checked k11_12_3_3_17 : b11_12_3_3_17
theorem c11_12_3_3_17 : ∀ e ∈ d11_12_3_3_17, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_17

def b14_22_4_4_1 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_1
checked k14_22_4_4_1 : b14_22_4_4_1
theorem c14_22_4_4_1 : ∀ e ∈ d14_22_4_4_1, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_1

def b14_22_4_4_11 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_11
checked k14_22_4_4_11 : b14_22_4_4_11
theorem c14_22_4_4_11 : ∀ e ∈ d14_22_4_4_11, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_11

def b14_22_4_4_21 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_21
checked k14_22_4_4_21 : b14_22_4_4_21
theorem c14_22_4_4_21 : ∀ e ∈ d14_22_4_4_21, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_21

def b14_22_4_4_31 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_31
checked k14_22_4_4_31 : b14_22_4_4_31
theorem c14_22_4_4_31 : ∀ e ∈ d14_22_4_4_31, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_31

def b14_22_4_4_41 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_41
checked k14_22_4_4_41 : b14_22_4_4_41
theorem c14_22_4_4_41 : ∀ e ∈ d14_22_4_4_41, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_41

def b14_22_4_4_51 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_51
checked k14_22_4_4_51 : b14_22_4_4_51
theorem c14_22_4_4_51 : ∀ e ∈ d14_22_4_4_51, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_51

def b14_22_4_4_61 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_61
checked k14_22_4_4_61 : b14_22_4_4_61
theorem c14_22_4_4_61 : ∀ e ∈ d14_22_4_4_61, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_61

def b14_22_4_4_71 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_71
checked k14_22_4_4_71 : b14_22_4_4_71
theorem c14_22_4_4_71 : ∀ e ∈ d14_22_4_4_71, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_71

def b14_22_4_4_81 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_81
checked k14_22_4_4_81 : b14_22_4_4_81
theorem c14_22_4_4_81 : ∀ e ∈ d14_22_4_4_81, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_81

def b14_22_4_4_91 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_91
checked k14_22_4_4_91 : b14_22_4_4_91
theorem c14_22_4_4_91 : ∀ e ∈ d14_22_4_4_91, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_91

def b14_22_4_4_101 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_101
checked k14_22_4_4_101 : b14_22_4_4_101
theorem c14_22_4_4_101 : ∀ e ∈ d14_22_4_4_101, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_101

def b14_22_4_4_111 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_111
checked k14_22_4_4_111 : b14_22_4_4_111
theorem c14_22_4_4_111 : ∀ e ∈ d14_22_4_4_111, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_111

def b14_22_4_4_121 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_121
checked k14_22_4_4_121 : b14_22_4_4_121
theorem c14_22_4_4_121 : ∀ e ∈ d14_22_4_4_121, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_121

def b14_22_4_4_131 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_131
checked k14_22_4_4_131 : b14_22_4_4_131
theorem c14_22_4_4_131 : ∀ e ∈ d14_22_4_4_131, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_131

def b14_22_4_4_141 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_141
checked k14_22_4_4_141 : b14_22_4_4_141
theorem c14_22_4_4_141 : ∀ e ∈ d14_22_4_4_141, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_141

def b14_22_4_4_151 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_151
checked k14_22_4_4_151 : b14_22_4_4_151
theorem c14_22_4_4_151 : ∀ e ∈ d14_22_4_4_151, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_151

def b14_22_4_4_161 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_161
checked k14_22_4_4_161 : b14_22_4_4_161
theorem c14_22_4_4_161 : ∀ e ∈ d14_22_4_4_161, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_161

def b14_22_4_4_171 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_171
checked k14_22_4_4_171 : b14_22_4_4_171
theorem c14_22_4_4_171 : ∀ e ∈ d14_22_4_4_171, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_171

def b14_22_4_4_181 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_181
checked k14_22_4_4_181 : b14_22_4_4_181
theorem c14_22_4_4_181 : ∀ e ∈ d14_22_4_4_181, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_181

def b14_22_4_4_191 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_191
checked k14_22_4_4_191 : b14_22_4_4_191
theorem c14_22_4_4_191 : ∀ e ∈ d14_22_4_4_191, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_191

def b14_22_4_4_202 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_202
checked k14_22_4_4_202 : b14_22_4_4_202
theorem c14_22_4_4_202 : ∀ e ∈ d14_22_4_4_202, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_202

def b12_14_4_4_5 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_5
checked k12_14_4_4_5 : b12_14_4_4_5
theorem c12_14_4_4_5 : ∀ e ∈ d12_14_4_4_5, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_5

def b12_14_4_4_16 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_16
checked k12_14_4_4_16 : b12_14_4_4_16
theorem c12_14_4_4_16 : ∀ e ∈ d12_14_4_4_16, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_16

def b13_18_4_3_9 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_9
checked k13_18_4_3_9 : b13_18_4_3_9
theorem c13_18_4_3_9 : ∀ e ∈ d13_18_4_3_9, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_9

def b13_18_4_3_20 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_20
checked k13_18_4_3_20 : b13_18_4_3_20
theorem c13_18_4_3_20 : ∀ e ∈ d13_18_4_3_20, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_20

def b15_26_4_4_1 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_1
checked k15_26_4_4_1 : b15_26_4_4_1
theorem c15_26_4_4_1 : ∀ e ∈ d15_26_4_4_1, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_1

def b15_26_4_4_12 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_12
checked k15_26_4_4_12 : b15_26_4_4_12
theorem c15_26_4_4_12 : ∀ e ∈ d15_26_4_4_12, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_12

def b15_26_4_4_23 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_23
checked k15_26_4_4_23 : b15_26_4_4_23
theorem c15_26_4_4_23 : ∀ e ∈ d15_26_4_4_23, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_23

def b15_26_4_4_34 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_34
checked k15_26_4_4_34 : b15_26_4_4_34
theorem c15_26_4_4_34 : ∀ e ∈ d15_26_4_4_34, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_34

def b15_26_4_4_45 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_45
checked k15_26_4_4_45 : b15_26_4_4_45
theorem c15_26_4_4_45 : ∀ e ∈ d15_26_4_4_45, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_45

def b10_7_3_3_0 : Bool := Fast.all (Fast.refute 6 10) 9 3 m10_7_3 d10_7_3_3_0
checked k10_7_3_3_0 : b10_7_3_3_0
theorem c10_7_3_3_0 : ∀ e ∈ d10_7_3_3_0, e.Ok 6 9 3 m10_7_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_7_3_3_0

def e9_6_3 : Bool := Fast.both (kills 6 9 q9_6_3.flatten) (parts m9_6_3.flatten l9_6_3.flatten q9_6_3.flatten)
checked f9_6_3 : e9_6_3

def b9_6_3_2_0 : Bool := Fast.all (Fast.refute 6 9) 8 2 m9_6_3 d9_6_3_2_0
checked k9_6_3_2_0 : b9_6_3_2_0
theorem c9_6_3_2_0 : ∀ e ∈ d9_6_3_2_0, e.Ok 6 8 2 m9_6_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_6_3_2_0

def b9_5_3_2_0 : Bool := Fast.all (Fast.refute 6 9) 8 2 m9_5_3 d9_5_3_2_0
checked k9_5_3_2_0 : b9_5_3_2_0
theorem c9_5_3_2_0 : ∀ e ∈ d9_5_3_2_0, e.Ok 6 8 2 m9_5_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_5_3_2_0

def b8_4_2_2_0 : Bool := Fast.all (Fast.refute 6 8) 7 2 m8_4_2 d8_4_2_2_0
checked k8_4_2_2_0 : b8_4_2_2_0
theorem c8_4_2_2_0 : ∀ e ∈ d8_4_2_2_0, e.Ok 6 7 2 m8_4_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_4_2_2_0

def a10_6_4_2 : Bool := Fast.names d10_6_4_2 m9_4_2.flatten
checked h10_6_4_2 : a10_6_4_2
theorem n10_6_4_2 : d10_6_4_2.map Entry.graph = m9_4_2.flatten := Fast.names_sound h10_6_4_2

def a9_4_3_2 : Bool := Fast.names d9_4_3_2 m8_2_2.flatten
checked h9_4_3_2 : a9_4_3_2
theorem n9_4_3_2 : d9_4_3_2.map Entry.graph = m8_2_2.flatten := Fast.names_sound h9_4_3_2

def a7_3_2_2 : Bool := Fast.names d7_3_2_2 m6_1_1.flatten
checked h7_3_2_2 : a7_3_2_2
theorem n7_3_2_2 : d7_3_2_2.map Entry.graph = m6_1_1.flatten := Fast.names_sound h7_3_2_2

def a8_3_2_2 : Bool := Fast.names d8_3_2_2 m7_1_1.flatten
checked h8_3_2_2 : a8_3_2_2
theorem n8_3_2_2 : d8_3_2_2.map Entry.graph = m7_1_1.flatten := Fast.names_sound h8_3_2_2

def a16_30_15_4 : Bool := Fast.names d16_30_15_4 l15_26_4.flatten
checked h16_30_15_4 : a16_30_15_4
theorem n16_30_15_4 : d16_30_15_4.map Entry.graph = l15_26_4.flatten := Fast.names_sound h16_30_15_4

def b7_2_1_1_0 : Bool := Fast.all (Fast.refute 6 7) 6 1 m7_2_1 d7_2_1_1_0
checked k7_2_1_1_0 : b7_2_1_1_0
theorem c7_2_1_1_0 : ∀ e ∈ d7_2_1_1_0, e.Ok 6 6 1 m7_2_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_2_1_1_0


end ContactProofs.Enum.S6_16
