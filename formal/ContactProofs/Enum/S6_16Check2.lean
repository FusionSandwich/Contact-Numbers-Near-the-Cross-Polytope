/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Data

/-! The graph search in dimension 6, checked by the kernel, part 2. -/

noncomputable section
namespace ContactProofs.Enum.S6_16

def e14_22_4 : Bool := Fast.both (kills 6 14 q14_22_4.flatten) (parts m14_22_4.flatten l14_22_4.flatten q14_22_4.flatten)
checked f14_22_4 : e14_22_4

def b14_22_4_4_201 : Bool := Fast.all (Fast.refute 6 14) 13 4 m14_22_4 d14_22_4_4_201
checked k14_22_4_4_201 : b14_22_4_4_201
theorem c14_22_4_4_201 : ∀ e ∈ d14_22_4_4_201, e.Ok 6 13 4 m14_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_22_4_4_201

def b12_14_4_4_4 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_4
checked k12_14_4_4_4 : b12_14_4_4_4
theorem c12_14_4_4_4 : ∀ e ∈ d12_14_4_4_4, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_4

def b12_14_4_4_15 : Bool := Fast.all (Fast.refute 6 12) 11 4 m12_14_4 d12_14_4_4_15
checked k12_14_4_4_15 : b12_14_4_4_15
theorem c12_14_4_4_15 : ∀ e ∈ d12_14_4_4_15, e.Ok 6 11 4 m12_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_14_4_4_15

def b13_18_4_3_8 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_8
checked k13_18_4_3_8 : b13_18_4_3_8
theorem c13_18_4_3_8 : ∀ e ∈ d13_18_4_3_8, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_8

def b13_18_4_3_19 : Bool := Fast.all (Fast.refute 6 13) 12 3 m13_18_4 d13_18_4_3_19
checked k13_18_4_3_19 : b13_18_4_3_19
theorem c13_18_4_3_19 : ∀ e ∈ d13_18_4_3_19, e.Ok 6 12 3 m13_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_18_4_3_19

def b15_26_4_4_0 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_0
checked k15_26_4_4_0 : b15_26_4_4_0
theorem c15_26_4_4_0 : ∀ e ∈ d15_26_4_4_0, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_0

def b15_26_4_4_7 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_7
checked k15_26_4_4_7 : b15_26_4_4_7
theorem c15_26_4_4_7 : ∀ e ∈ d15_26_4_4_7, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_7

def b15_26_4_4_18 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_18
checked k15_26_4_4_18 : b15_26_4_4_18
theorem c15_26_4_4_18 : ∀ e ∈ d15_26_4_4_18, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_18

def b15_26_4_4_29 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_29
checked k15_26_4_4_29 : b15_26_4_4_29
theorem c15_26_4_4_29 : ∀ e ∈ d15_26_4_4_29, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_29

def b15_26_4_4_40 : Bool := Fast.all (Fast.refute 6 15) 14 4 m15_26_4 d15_26_4_4_40
checked k15_26_4_4_40 : b15_26_4_4_40
theorem c15_26_4_4_40 : ∀ e ∈ d15_26_4_4_40, e.Ok 6 14 4 m15_26_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 15) k15_26_4_4_40

def e10_6_4 : Bool := Fast.both (kills 6 10 q10_6_4.flatten) (parts m10_6_4.flatten l10_6_4.flatten q10_6_4.flatten)
checked f10_6_4 : e10_6_4

def b11_10_4_2_0 : Bool := Fast.all (Fast.refute 6 11) 10 2 m11_10_4 d11_10_4_2_0
checked k11_10_4_2_0 : b11_10_4_2_0
theorem c11_10_4_2_0 : ∀ e ∈ d11_10_4_2_0, e.Ok 6 10 2 m11_10_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_10_4_2_0

def b9_6_3_3_0 : Bool := Fast.all (Fast.refute 6 9) 8 3 m9_6_3 d9_6_3_3_0
checked k9_6_3_3_0 : b9_6_3_3_0
theorem c9_6_3_3_0 : ∀ e ∈ d9_6_3_3_0, e.Ok 6 8 3 m9_6_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_6_3_3_0

def b9_4_2_2_0 : Bool := Fast.all (Fast.refute 6 9) 8 2 m9_4_2 d9_4_2_2_0
checked k9_4_2_2_0 : b9_4_2_2_0
theorem c9_4_2_2_0 : ∀ e ∈ d9_4_2_2_0, e.Ok 6 8 2 m9_4_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_4_2_2_0

def a10_8_2_2 : Bool := Fast.names d10_8_2_2 m9_6_2.flatten
checked h10_8_2_2 : a10_8_2_2
theorem n10_8_2_2 : d10_8_2_2.map Entry.graph = m9_6_2.flatten := Fast.names_sound h10_8_2_2

def a8_5_2_2 : Bool := Fast.names d8_5_2_2 m7_3_2.flatten
checked h8_5_2_2 : a8_5_2_2
theorem n8_5_2_2 : d8_5_2_2.map Entry.graph = m7_3_2.flatten := Fast.names_sound h8_5_2_2

def a9_5_3_3 : Bool := Fast.names d9_5_3_3 m8_2_2.flatten
checked h9_5_3_3 : a9_5_3_3
theorem n9_5_3_3 : d9_5_3_3.map Entry.graph = m8_2_2.flatten := Fast.names_sound h9_5_3_3

def a7_3_2_1 : Bool := Fast.names d7_3_2_1 m6_2_1.flatten
checked h7_3_2_1 : a7_3_2_1
theorem n7_3_2_1 : d7_3_2_1.map Entry.graph = m6_2_1.flatten := Fast.names_sound h7_3_2_1

def a8_3_2_1 : Bool := Fast.names d8_3_2_1 m7_2_1.flatten
checked h8_3_2_1 : a8_3_2_1
theorem n8_3_2_1 : d8_3_2_1.map Entry.graph = m7_2_1.flatten := Fast.names_sound h8_3_2_1

def a9_3_3_2 : Bool := Fast.names d9_3_3_2 m8_1_1.flatten
checked h9_3_3_2 : a9_3_3_2
theorem n9_3_3_2 : d9_3_3_2.map Entry.graph = m8_1_1.flatten := Fast.names_sound h9_3_3_2

def b5_1_1_1_0 : Bool := Fast.all (Fast.refute 6 5) 4 1 m5_1_1 d5_1_1_1_0
checked k5_1_1_1_0 : b5_1_1_1_0
theorem c5_1_1_1_0 : ∀ e ∈ d5_1_1_1_0, e.Ok 6 4 1 m5_1_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 5) k5_1_1_1_0


end ContactProofs.Enum.S6_16
