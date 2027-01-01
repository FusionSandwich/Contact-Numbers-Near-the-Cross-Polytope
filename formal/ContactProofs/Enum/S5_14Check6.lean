/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S5_14Data

/-! The graph search in dimension 5, checked by the kernel, part 6. -/

noncomputable section
namespace ContactProofs.Enum.S5_14

def b14_26_13_5_0 : Bool := Fast.all (Fast.refute 5 14) 13 5 m14_26_13 d14_26_13_5_0
checked k14_26_13_5_0 : b14_26_13_5_0
theorem c14_26_13_5_0 : ∀ e ∈ d14_26_13_5_0, e.Ok 5 13 5 m14_26_13.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_26_13_5_0

def b12_18_4_4_4 : Bool := Fast.all (Fast.refute 5 12) 11 4 m12_18_4 d12_18_4_4_4
checked k12_18_4_4_4 : b12_18_4_4_4
theorem c12_18_4_4_4 : ∀ e ∈ d12_18_4_4_4, e.Ok 5 11 4 m12_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_18_4_4_4

def b11_14_4_4_0 : Bool := Fast.all (Fast.refute 5 11) 10 4 m11_14_4 d11_14_4_4_0
checked k11_14_4_4_0 : b11_14_4_4_0
theorem c11_14_4_4_0 : ∀ e ∈ d11_14_4_4_0, e.Ok 5 10 4 m11_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_14_4_4_0

def e10_12_3 : Bool := Fast.both (kills 5 10 q10_12_3.flatten) (parts m10_12_3.flatten l10_12_3.flatten q10_12_3.flatten)
checked f10_12_3 : e10_12_3

def b11_14_4_3_0 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_14_4 d11_14_4_3_0
checked k11_14_4_3_0 : b11_14_4_3_0
theorem c11_14_4_3_0 : ∀ e ∈ d11_14_4_3_0, e.Ok 5 10 3 m11_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_14_4_3_0

def b13_21_5_5_0 : Bool := Fast.all (Fast.refute 5 13) 12 5 m13_21_5 d13_21_5_5_0
checked k13_21_5_5_0 : b13_21_5_5_0
theorem c13_21_5_5_0 : ∀ e ∈ d13_21_5_5_0, e.Ok 5 12 5 m13_21_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_21_5_5_0

def e11_15_3 : Bool := Fast.both (kills 5 11 q11_15_3.flatten) (parts m11_15_3.flatten l11_15_3.flatten q11_15_3.flatten)
checked f11_15_3 : e11_15_3

def e14_25_13 : Bool := Fast.both (kills 5 14 q14_25_13.flatten) (parts m14_25_13.flatten l14_25_13.flatten q14_25_13.flatten)
checked f14_25_13 : e14_25_13

def b10_11_3_3_1 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_11_3 d10_11_3_3_1
checked k10_11_3_3_1 : b10_11_3_3_1
theorem c10_11_3_3_1 : ∀ e ∈ d10_11_3_3_1, e.Ok 5 9 3 m10_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_11_3_3_1

def e9_7_2 : Bool := Fast.both (kills 5 9 q9_7_2.flatten) (parts m9_7_2.flatten l9_7_2.flatten q9_7_2.flatten)
checked f9_7_2 : e9_7_2

def a13_22_4_4 : Bool := Fast.names d13_22_4_4 l12_18_4.flatten
checked h13_22_4_4 : a13_22_4_4
theorem n13_22_4_4 : d13_22_4_4.map Entry.graph = l12_18_4.flatten := Fast.names_sound h13_22_4_4

def b9_8_3_2_0 : Bool := Fast.all (Fast.refute 5 9) 8 2 m9_8_3 d9_8_3_2_0
checked k9_8_3_2_0 : b9_8_3_2_0
theorem c9_8_3_2_0 : ∀ e ∈ d9_8_3_2_0, e.Ok 5 8 2 m9_8_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_8_3_2_0

def b10_9_4_4_0 : Bool := Fast.all (Fast.refute 5 10) 9 4 m10_9_4 d10_9_4_4_0
checked k10_9_4_4_0 : b10_9_4_4_0
theorem c10_9_4_4_0 : ∀ e ∈ d10_9_4_4_0, e.Ok 5 9 4 m10_9_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_9_4_4_0

def b8_6_3_3_0 : Bool := Fast.all (Fast.refute 5 8) 7 3 m8_6_3 d8_6_3_3_0
checked k8_6_3_3_0 : b8_6_3_3_0
theorem c8_6_3_3_0 : ∀ e ∈ d8_6_3_3_0, e.Ok 5 7 3 m8_6_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_6_3_3_0

def b10_9_4_2_0 : Bool := Fast.all (Fast.refute 5 10) 9 2 m10_9_4 d10_9_4_2_0
checked k10_9_4_2_0 : b10_9_4_2_0
theorem c10_9_4_2_0 : ∀ e ∈ d10_9_4_2_0, e.Ok 5 9 2 m10_9_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_9_4_2_0

def b8_6_2_2_0 : Bool := Fast.all (Fast.refute 5 8) 7 2 m8_6_2 d8_6_2_2_0
checked k8_6_2_2_0 : b8_6_2_2_0
theorem c8_6_2_2_0 : ∀ e ∈ d8_6_2_2_0, e.Ok 5 7 2 m8_6_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_6_2_2_0

def b10_8_4_2_0 : Bool := Fast.all (Fast.refute 5 10) 9 2 m10_8_4 d10_8_4_2_0
checked k10_8_4_2_0 : b10_8_4_2_0
theorem c10_8_4_2_0 : ∀ e ∈ d10_8_4_2_0, e.Ok 5 9 2 m10_8_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_8_4_2_0

def b8_5_3_2_0 : Bool := Fast.all (Fast.refute 5 8) 7 2 m8_5_3 d8_5_3_2_0
checked k8_5_3_2_0 : b8_5_3_2_0
theorem c8_5_3_2_0 : ∀ e ∈ d8_5_3_2_0, e.Ok 5 7 2 m8_5_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_5_3_2_0

def b9_5_4_2_0 : Bool := Fast.all (Fast.refute 5 9) 8 2 m9_5_4 d9_5_4_2_0
checked k9_5_4_2_0 : b9_5_4_2_0
theorem c9_5_4_2_0 : ∀ e ∈ d9_5_4_2_0, e.Ok 5 8 2 m9_5_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_5_4_2_0

def b8_4_2_2_0 : Bool := Fast.all (Fast.refute 5 8) 7 2 m8_4_2 d8_4_2_2_0
checked k8_4_2_2_0 : b8_4_2_2_0
theorem c8_4_2_2_0 : ∀ e ∈ d8_4_2_2_0, e.Ok 5 7 2 m8_4_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_4_2_2_0

def a9_7_3_3 : Bool := Fast.names d9_7_3_3 m8_4_3.flatten
checked h9_7_3_3 : a9_7_3_3
theorem n9_7_3_3 : d9_7_3_3.map Entry.graph = m8_4_3.flatten := Fast.names_sound h9_7_3_3

def a8_6_3_2 : Bool := Fast.names d8_6_3_2 m7_4_2.flatten
checked h8_6_3_2 : a8_6_3_2
theorem n8_6_3_2 : d8_6_3_2.map Entry.graph = m7_4_2.flatten := Fast.names_sound h8_6_3_2

def a8_6_3_3 : Bool := Fast.names d8_6_3_3 m7_3_3.flatten
checked h8_6_3_3 : a8_6_3_3
theorem n8_6_3_3 : d8_6_3_3.map Entry.graph = m7_3_3.flatten := Fast.names_sound h8_6_3_3

def a10_9_3_2 : Bool := Fast.names d10_9_3_2 l9_7_2.flatten
checked h10_9_3_2 : a10_9_3_2
theorem n10_9_3_2 : d10_9_3_2.map Entry.graph = l9_7_2.flatten := Fast.names_sound h10_9_3_2

def a7_4_2_2 : Bool := Fast.names d7_4_2_2 m6_2_2.flatten
checked h7_4_2_2 : a7_4_2_2
theorem n7_4_2_2 : d7_4_2_2.map Entry.graph = m6_2_2.flatten := Fast.names_sound h7_4_2_2

def a8_4_2_2 : Bool := Fast.names d8_4_2_2 m7_2_2.flatten
checked h8_4_2_2 : a8_4_2_2
theorem n8_4_2_2 : d8_4_2_2.map Entry.graph = m7_2_2.flatten := Fast.names_sound h8_4_2_2

def a10_8_3_3 : Bool := Fast.names d10_8_3_3 m9_5_3.flatten
checked h10_8_3_3 : a10_8_3_3
theorem n10_8_3_3 : d10_8_3_3.map Entry.graph = m9_5_3.flatten := Fast.names_sound h10_8_3_3

def a6_2_2_1 : Bool := Fast.names d6_2_2_1 m5_1_1.flatten
checked h6_2_2_1 : a6_2_2_1
theorem n6_2_2_1 : d6_2_2_1.map Entry.graph = m5_1_1.flatten := Fast.names_sound h6_2_2_1

def a7_2_2_2 : Bool := Fast.names d7_2_2_2 m6_0_0.flatten
checked h7_2_2_2 : a7_2_2_2
theorem n7_2_2_2 : d7_2_2_2.map Entry.graph = m6_0_0.flatten := Fast.names_sound h7_2_2_2

def a8_3_3_1 : Bool := Fast.names d8_3_3_1 m7_2_1.flatten
checked h8_3_3_1 : a8_3_3_1
theorem n8_3_3_1 : d8_3_3_1.map Entry.graph = m7_2_1.flatten := Fast.names_sound h8_3_3_1

def a6_3_2_2 : Bool := Fast.names d6_3_2_2 m5_1_1.flatten
checked h6_3_2_2 : a6_3_2_2
theorem n6_3_2_2 : d6_3_2_2.map Entry.graph = m5_1_1.flatten := Fast.names_sound h6_3_2_2

def a11_12_4_4 : Bool := Fast.names d11_12_4_4 l10_8_4.flatten
checked h11_12_4_4 : a11_12_4_4
theorem n11_12_4_4 : d11_12_4_4.map Entry.graph = l10_8_4.flatten := Fast.names_sound h11_12_4_4

def a11_11_5_4 : Bool := Fast.names d11_11_5_4 l10_7_4.flatten
checked h11_11_5_4 : a11_11_5_4
theorem n11_11_5_4 : d11_11_5_4.map Entry.graph = l10_7_4.flatten := Fast.names_sound h11_11_5_4

def b8_3_2_1_0 : Bool := Fast.all (Fast.refute 5 8) 7 1 m8_3_2 d8_3_2_1_0
checked k8_3_2_1_0 : b8_3_2_1_0
theorem c8_3_2_1_0 : ∀ e ∈ d8_3_2_1_0, e.Ok 5 7 1 m8_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_3_2_1_0

def b6_2_2_1_0 : Bool := Fast.all (Fast.refute 5 6) 5 1 m6_2_2 d6_2_2_1_0
checked k6_2_2_1_0 : b6_2_2_1_0
theorem c6_2_2_1_0 : ∀ e ∈ d6_2_2_1_0, e.Ok 5 5 1 m6_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_2_2_1_0

def b6_3_2_1_0 : Bool := Fast.all (Fast.refute 5 6) 5 1 m6_3_2 d6_3_2_1_0
checked k6_3_2_1_0 : b6_3_2_1_0
theorem c6_3_2_1_0 : ∀ e ∈ d6_3_2_1_0, e.Ok 5 5 1 m6_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_3_2_1_0


end ContactProofs.Enum.S5_14
