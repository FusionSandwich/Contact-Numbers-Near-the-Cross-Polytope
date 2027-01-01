/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 12. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e10_8_2 : Bool := Fast.both (kills 6 10 q10_8_2.flatten) (parts m10_8_2.flatten l10_8_2.flatten q10_8_2.flatten)
checked f10_8_2 : e10_8_2

def b12_15_3_3_0 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_0
checked k12_15_3_3_0 : b12_15_3_3_0
theorem c12_15_3_3_0 : ∀ e ∈ d12_15_3_3_0, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_0

def b12_15_3_3_2 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_2
checked k12_15_3_3_2 : b12_15_3_3_2
theorem c12_15_3_3_2 : ∀ e ∈ d12_15_3_3_2, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_2

def b12_15_3_3_4 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_4
checked k12_15_3_3_4 : b12_15_3_3_4
theorem c12_15_3_3_4 : ∀ e ∈ d12_15_3_3_4, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_4

def b12_15_3_3_7 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_7
checked k12_15_3_3_7 : b12_15_3_3_7
theorem c12_15_3_3_7 : ∀ e ∈ d12_15_3_3_7, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_7

def b12_15_3_3_10 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_10
checked k12_15_3_3_10 : b12_15_3_3_10
theorem c12_15_3_3_10 : ∀ e ∈ d12_15_3_3_10, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_10

def b12_15_3_3_13 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_13
checked k12_15_3_3_13 : b12_15_3_3_13
theorem c12_15_3_3_13 : ∀ e ∈ d12_15_3_3_13, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_13

def b12_15_3_3_17 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_17
checked k12_15_3_3_17 : b12_15_3_3_17
theorem c12_15_3_3_17 : ∀ e ∈ d12_15_3_3_17, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_17

def b12_15_3_3_23 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_23
checked k12_15_3_3_23 : b12_15_3_3_23
theorem c12_15_3_3_23 : ∀ e ∈ d12_15_3_3_23, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_23

def b12_15_3_3_29 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_29
checked k12_15_3_3_29 : b12_15_3_3_29
theorem c12_15_3_3_29 : ∀ e ∈ d12_15_3_3_29, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_29

def b12_15_3_3_36 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_15_3 d12_15_3_3_36
checked k12_15_3_3_36 : b12_15_3_3_36
theorem c12_15_3_3_36 : ∀ e ∈ d12_15_3_3_36, e.Ok 6 11 3 m12_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_15_3_3_36

def b12_14_4_3_5 : Bool := Fast.all (Fast.refute 6 12) 11 3 m12_14_4 d12_14_4_3_5
checked k12_14_4_3_5 : b12_14_4_3_5
theorem c12_14_4_3_5 : ∀ e ∈ d12_14_4_3_5, e.Ok 6 11 3 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_3_5

def b13_18_4_4_2 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_2
checked k13_18_4_4_2 : b13_18_4_4_2
theorem c13_18_4_4_2 : ∀ e ∈ d13_18_4_4_2, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_2

def b13_18_4_4_11 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_11
checked k13_18_4_4_11 : b13_18_4_4_11
theorem c13_18_4_4_11 : ∀ e ∈ d13_18_4_4_11, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_11

def b13_18_4_4_20 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_20
checked k13_18_4_4_20 : b13_18_4_4_20
theorem c13_18_4_4_20 : ∀ e ∈ d13_18_4_4_20, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_20

def b13_18_4_4_30 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_30
checked k13_18_4_4_30 : b13_18_4_4_30
theorem c13_18_4_4_30 : ∀ e ∈ d13_18_4_4_30, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_30

def b13_18_4_4_40 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_40
checked k13_18_4_4_40 : b13_18_4_4_40
theorem c13_18_4_4_40 : ∀ e ∈ d13_18_4_4_40, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_40

def b13_18_4_4_50 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_50
checked k13_18_4_4_50 : b13_18_4_4_50
theorem c13_18_4_4_50 : ∀ e ∈ d13_18_4_4_50, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_50

def b13_18_4_4_60 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_60
checked k13_18_4_4_60 : b13_18_4_4_60
theorem c13_18_4_4_60 : ∀ e ∈ d13_18_4_4_60, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_60

def b13_18_4_4_70 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_70
checked k13_18_4_4_70 : b13_18_4_4_70
theorem c13_18_4_4_70 : ∀ e ∈ d13_18_4_4_70, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_70

def b13_18_4_4_80 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_80
checked k13_18_4_4_80 : b13_18_4_4_80
theorem c13_18_4_4_80 : ∀ e ∈ d13_18_4_4_80, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_80

def b13_18_4_4_90 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_90
checked k13_18_4_4_90 : b13_18_4_4_90
theorem c13_18_4_4_90 : ∀ e ∈ d13_18_4_4_90, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_90

def b13_18_4_4_100 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_100
checked k13_18_4_4_100 : b13_18_4_4_100
theorem c13_18_4_4_100 : ∀ e ∈ d13_18_4_4_100, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_100

def b13_18_4_4_110 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_110
checked k13_18_4_4_110 : b13_18_4_4_110
theorem c13_18_4_4_110 : ∀ e ∈ d13_18_4_4_110, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_110

def b13_18_4_4_120 : Bool := Fast.all (Fast.refute 6 13) 12 4 m13_18_4 d13_18_4_4_120
checked k13_18_4_4_120 : b13_18_4_4_120
theorem c13_18_4_4_120 : ∀ e ∈ d13_18_4_4_120, e.Ok 6 12 4 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_4_120

def b11_12_3_3_6 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_6
checked k11_12_3_3_6 : b11_12_3_3_6
theorem c11_12_3_3_6 : ∀ e ∈ d11_12_3_3_6, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_6

def b11_12_3_3_16 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_16
checked k11_12_3_3_16 : b11_12_3_3_16
theorem c11_12_3_3_16 : ∀ e ∈ d11_12_3_3_16, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_16

def b14_22_4_4_0 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_0
checked k14_22_4_4_0 : b14_22_4_4_0
theorem c14_22_4_4_0 : ∀ e ∈ d14_22_4_4_0, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_0

def b14_22_4_4_10 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_10
checked k14_22_4_4_10 : b14_22_4_4_10
theorem c14_22_4_4_10 : ∀ e ∈ d14_22_4_4_10, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_10

def b14_22_4_4_20 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_20
checked k14_22_4_4_20 : b14_22_4_4_20
theorem c14_22_4_4_20 : ∀ e ∈ d14_22_4_4_20, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_20

def b14_22_4_4_30 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_30
checked k14_22_4_4_30 : b14_22_4_4_30
theorem c14_22_4_4_30 : ∀ e ∈ d14_22_4_4_30, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_30

def b14_22_4_4_40 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_40
checked k14_22_4_4_40 : b14_22_4_4_40
theorem c14_22_4_4_40 : ∀ e ∈ d14_22_4_4_40, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_40

def b14_22_4_4_50 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_50
checked k14_22_4_4_50 : b14_22_4_4_50
theorem c14_22_4_4_50 : ∀ e ∈ d14_22_4_4_50, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_50

def b14_22_4_4_60 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_60
checked k14_22_4_4_60 : b14_22_4_4_60
theorem c14_22_4_4_60 : ∀ e ∈ d14_22_4_4_60, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_60

def b14_22_4_4_70 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_70
checked k14_22_4_4_70 : b14_22_4_4_70
theorem c14_22_4_4_70 : ∀ e ∈ d14_22_4_4_70, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_70

def b14_22_4_4_80 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_80
checked k14_22_4_4_80 : b14_22_4_4_80
theorem c14_22_4_4_80 : ∀ e ∈ d14_22_4_4_80, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_80

def b14_22_4_4_90 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_90
checked k14_22_4_4_90 : b14_22_4_4_90
theorem c14_22_4_4_90 : ∀ e ∈ d14_22_4_4_90, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_90

def b14_22_4_4_100 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_100
checked k14_22_4_4_100 : b14_22_4_4_100
theorem c14_22_4_4_100 : ∀ e ∈ d14_22_4_4_100, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_100

def b14_22_4_4_110 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_110
checked k14_22_4_4_110 : b14_22_4_4_110
theorem c14_22_4_4_110 : ∀ e ∈ d14_22_4_4_110, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_110

def b14_22_4_4_120 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_120
checked k14_22_4_4_120 : b14_22_4_4_120
theorem c14_22_4_4_120 : ∀ e ∈ d14_22_4_4_120, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_120

def b14_22_4_4_130 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_130
checked k14_22_4_4_130 : b14_22_4_4_130
theorem c14_22_4_4_130 : ∀ e ∈ d14_22_4_4_130, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_130

def b14_22_4_4_140 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_140
checked k14_22_4_4_140 : b14_22_4_4_140
theorem c14_22_4_4_140 : ∀ e ∈ d14_22_4_4_140, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_140

def b14_22_4_4_150 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_150
checked k14_22_4_4_150 : b14_22_4_4_150
theorem c14_22_4_4_150 : ∀ e ∈ d14_22_4_4_150, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_150

def b14_22_4_4_160 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_160
checked k14_22_4_4_160 : b14_22_4_4_160
theorem c14_22_4_4_160 : ∀ e ∈ d14_22_4_4_160, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_160

def b14_22_4_4_170 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_170
checked k14_22_4_4_170 : b14_22_4_4_170
theorem c14_22_4_4_170 : ∀ e ∈ d14_22_4_4_170, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_170

def b14_22_4_4_180 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_180
checked k14_22_4_4_180 : b14_22_4_4_180
theorem c14_22_4_4_180 : ∀ e ∈ d14_22_4_4_180, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_180

def b14_22_4_4_190 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_190
checked k14_22_4_4_190 : b14_22_4_4_190
theorem c14_22_4_4_190 : ∀ e ∈ d14_22_4_4_190, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_190

def b14_22_4_4_200 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_200
checked k14_22_4_4_200 : b14_22_4_4_200
theorem c14_22_4_4_200 : ∀ e ∈ d14_22_4_4_200, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_200

def b12_14_4_4_3 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_3
checked k12_14_4_4_3 : b12_14_4_4_3
theorem c12_14_4_4_3 : ∀ e ∈ d12_14_4_4_3, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_3

def b12_14_4_4_14 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_14
checked k12_14_4_4_14 : b12_14_4_4_14
theorem c12_14_4_4_14 : ∀ e ∈ d12_14_4_4_14, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_14

def b13_18_4_3_7 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_7
checked k13_18_4_3_7 : b13_18_4_3_7
theorem c13_18_4_3_7 : ∀ e ∈ d13_18_4_3_7, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_7

def b13_18_4_3_18 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_18
checked k13_18_4_3_18 : b13_18_4_3_18
theorem c13_18_4_3_18 : ∀ e ∈ d13_18_4_3_18, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_18

def a12_15_3_3 : Bool := Fast.names d12_15_3_3 l11_12_3.flatten
checked h12_15_3_3 : a12_15_3_3
theorem n12_15_3_3 : d12_15_3_3.map Entry.graph = l11_12_3.flatten := Fast.names_sound h12_15_3_3

def b15_26_4_4_8 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_8
checked k15_26_4_4_8 : b15_26_4_4_8
theorem c15_26_4_4_8 : ∀ e ∈ d15_26_4_4_8, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_8

def b15_26_4_4_19 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_19
checked k15_26_4_4_19 : b15_26_4_4_19
theorem c15_26_4_4_19 : ∀ e ∈ d15_26_4_4_19, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_19

def b15_26_4_4_30 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_30
checked k15_26_4_4_30 : b15_26_4_4_30
theorem c15_26_4_4_30 : ∀ e ∈ d15_26_4_4_30, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_30

def b15_26_4_4_41 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_41
checked k15_26_4_4_41 : b15_26_4_4_41
theorem c15_26_4_4_41 : ∀ e ∈ d15_26_4_4_41, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_41

def b11_12_3_3_18 : Bool := Fast.all (Fast.refute 6 11) 10 3 m11_12_3 d11_12_3_3_18
checked k11_12_3_3_18 : b11_12_3_3_18
theorem c11_12_3_3_18 : ∀ e ∈ d11_12_3_3_18, e.Ok 6 10 3 m11_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_3_3_18

def a13_18_4_3 : Bool := Fast.names d13_18_4_3 l12_15_3.flatten
checked h13_18_4_3 : a13_18_4_3
theorem n13_18_4_3 : d13_18_4_3.map Entry.graph = l12_15_3.flatten := Fast.names_sound h13_18_4_3

def b9_6_2_2_0 : Bool := Fast.all (Fast.refute 6 9) 8 2 m9_6_2 d9_6_2_2_0
checked k9_6_2_2_0 : b9_6_2_2_0
theorem c9_6_2_2_0 : ∀ e ∈ d9_6_2_2_0, e.Ok 6 8 2 m9_6_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_6_2_2_0

def a10_8_3_3 : Bool := Fast.names d10_8_3_3 m9_5_3.flatten
checked h10_8_3_3 : a10_8_3_3
theorem n10_8_3_3 : d10_8_3_3.map Entry.graph = m9_5_3.flatten := Fast.names_sound h10_8_3_3

def a11_10_4_4 : Bool := Fast.names d11_10_4_4 l10_6_4.flatten
checked h11_10_4_4 : a11_10_4_4
theorem n11_10_4_4 : d11_10_4_4.map Entry.graph = l10_6_4.flatten := Fast.names_sound h11_10_4_4

def a9_6_2_2 : Bool := Fast.names d9_6_2_2 m8_4_2.flatten
checked h9_6_2_2 : a9_6_2_2
theorem n9_6_2_2 : d9_6_2_2.map Entry.graph = m8_4_2.flatten := Fast.names_sound h9_6_2_2

def a9_4_2_2 : Bool := Fast.names d9_4_2_2 m8_2_2.flatten
checked h9_4_2_2 : a9_4_2_2
theorem n9_4_2_2 : d9_4_2_2.map Entry.graph = m8_2_2.flatten := Fast.names_sound h9_4_2_2

def a7_3_1_1 : Bool := Fast.names d7_3_1_1 m6_2_1.flatten
checked h7_3_1_1 : a7_3_1_1
theorem n7_3_1_1 : d7_3_1_1.map Entry.graph = m6_2_1.flatten := Fast.names_sound h7_3_1_1

def a8_2_2_1 : Bool := Fast.names d8_2_2_1 m7_1_1.flatten
checked h8_2_2_1 : a8_2_2_1
theorem n8_2_2_1 : d8_2_2_1.map Entry.graph = m7_1_1.flatten := Fast.names_sound h8_2_2_1

def b9_4_3_1_0 : Bool := Fast.all (Fast.refute 6 9) 8 1 m9_4_3 d9_4_3_1_0
checked k9_4_3_1_0 : b9_4_3_1_0
theorem c9_4_3_1_0 : ∀ e ∈ d9_4_3_1_0, e.Ok 6 8 1 m9_4_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_4_3_1_0

def b8_1_1_1_0 : Bool := Fast.all (Fast.refute 6 8) 7 1 m8_1_1 d8_1_1_1_0
checked k8_1_1_1_0 : b8_1_1_1_0
theorem c8_1_1_1_0 : ∀ e ∈ d8_1_1_1_0, e.Ok 6 7 1 m8_1_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_1_1_1_0


end ContactProofs.Enum.S6_16
