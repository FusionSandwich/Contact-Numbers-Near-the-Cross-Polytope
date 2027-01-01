/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S5_14Data

/-! The graph search in dimension 5, checked by the kernel, part 7. -/

noncomputable section
namespace ContactProofs.Enum.S5_14

def b12_18_4_4_0 : Bool := Fast.all (Fast.refute 5 12) 11 4 m12_18_4 d12_18_4_4_0
checked k12_18_4_4_0 : b12_18_4_4_0
theorem c12_18_4_4_0 : ∀ e ∈ d12_18_4_4_0, e.Ok 5 11 4 m12_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_18_4_4_0

def b12_18_4_4_2 : Bool := Fast.all (Fast.refute 5 12) 11 4 m12_18_4 d12_18_4_4_2
checked k12_18_4_4_2 : b12_18_4_4_2
theorem c12_18_4_4_2 : ∀ e ∈ d12_18_4_4_2, e.Ok 5 11 4 m12_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_18_4_4_2

def b12_17_4_4_0 : Bool := Fast.all (Fast.refute 5 12) 11 4 m12_17_4 d12_17_4_4_0
checked k12_17_4_4_0 : b12_17_4_4_0
theorem c12_17_4_4_0 : ∀ e ∈ d12_17_4_4_0, e.Ok 5 11 4 m12_17_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_17_4_4_0

def b13_22_4_4_4 : Bool := Fast.all (Fast.refute 5 13) 12 4 m13_22_4 d13_22_4_4_4
checked k13_22_4_4_4 : b13_22_4_4_4
theorem c13_22_4_4_4 : ∀ e ∈ d13_22_4_4_4, e.Ok 5 12 4 m13_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_22_4_4_4

def e13_21_4 : Bool := Fast.both (kills 5 13 q13_21_4.flatten) (parts m13_21_4.flatten l13_21_4.flatten q13_21_4.flatten)
checked f13_21_4 : e13_21_4

def b11_14_4_3_1 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_14_4 d11_14_4_3_1
checked k11_14_4_3_1 : b11_14_4_3_1
theorem c11_14_4_3_1 : ∀ e ∈ d11_14_4_3_1, e.Ok 5 10 3 m11_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_14_4_3_1

def e10_9_4 : Bool := Fast.both (kills 5 10 q10_9_4.flatten) (parts m10_9_4.flatten l10_9_4.flatten q10_9_4.flatten)
checked f10_9_4 : e10_9_4

def b11_13_4_4_0 : Bool := Fast.all (Fast.refute 5 11) 10 4 m11_13_4 d11_13_4_4_0
checked k11_13_4_4_0 : b11_13_4_4_0
theorem c11_13_4_4_0 : ∀ e ∈ d11_13_4_4_0, e.Ok 5 10 4 m11_13_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_13_4_4_0

def b11_14_4_4_1 : Bool := Fast.all (Fast.refute 5 11) 10 4 m11_14_4 d11_14_4_4_1
checked k11_14_4_4_1 : b11_14_4_4_1
theorem c11_14_4_4_1 : ∀ e ∈ d11_14_4_4_1, e.Ok 5 10 4 m11_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_14_4_4_1

def e9_6_4 : Bool := Fast.both (kills 5 9 q9_6_4.flatten) (parts m9_6_4.flatten l9_6_4.flatten q9_6_4.flatten)
checked f9_6_4 : e9_6_4

def b10_9_4_3_0 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_9_4 d10_9_4_3_0
checked k10_9_4_3_0 : b10_9_4_3_0
theorem c10_9_4_3_0 : ∀ e ∈ d10_9_4_3_0, e.Ok 5 9 3 m10_9_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_9_4_3_0

def b9_8_2_2_0 : Bool := Fast.all (Fast.refute 5 9) 8 2 m9_8_2 d9_8_2_2_0
checked k9_8_2_2_0 : b9_8_2_2_0
theorem c9_8_2_2_0 : ∀ e ∈ d9_8_2_2_0, e.Ok 5 8 2 m9_8_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_8_2_2_0

def b9_7_2_2_0 : Bool := Fast.all (Fast.refute 5 9) 8 2 m9_7_2 d9_7_2_2_0
checked k9_7_2_2_0 : b9_7_2_2_0
theorem c9_7_2_2_0 : ∀ e ∈ d9_7_2_2_0, e.Ok 5 8 2 m9_7_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_7_2_2_0

def b10_10_3_2_0 : Bool := Fast.all (Fast.refute 5 10) 9 2 m10_10_3 d10_10_3_2_0
checked k10_10_3_2_0 : b10_10_3_2_0
theorem c10_10_3_2_0 : ∀ e ∈ d10_10_3_2_0, e.Ok 5 9 2 m10_10_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_10_3_2_0

def b10_9_3_2_0 : Bool := Fast.all (Fast.refute 5 10) 9 2 m10_9_3 d10_9_3_2_0
checked k10_9_3_2_0 : b10_9_3_2_0
theorem c10_9_3_2_0 : ∀ e ∈ d10_9_3_2_0, e.Ok 5 9 2 m10_9_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_9_3_2_0

def b8_6_3_2_0 : Bool := Fast.all (Fast.refute 5 8) 7 2 m8_6_3 d8_6_3_2_0
checked k8_6_3_2_0 : b8_6_3_2_0
theorem c8_6_3_2_0 : ∀ e ∈ d8_6_3_2_0, e.Ok 5 7 2 m8_6_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_6_3_2_0

def b10_8_3_2_0 : Bool := Fast.all (Fast.refute 5 10) 9 2 m10_8_3 d10_8_3_2_0
checked k10_8_3_2_0 : b10_8_3_2_0
theorem c10_8_3_2_0 : ∀ e ∈ d10_8_3_2_0, e.Ok 5 9 2 m10_8_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_8_3_2_0

def b10_7_4_3_0 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_7_4 d10_7_4_3_0
checked k10_7_4_3_0 : b10_7_4_3_0
theorem c10_7_4_3_0 : ∀ e ∈ d10_7_4_3_0, e.Ok 5 9 3 m10_7_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_7_4_3_0

def a14_26_13_4 : Bool := Fast.names d14_26_13_4 l13_22_4.flatten
checked h14_26_13_4 : a14_26_13_4
theorem n14_26_13_4 : d14_26_13_4.map Entry.graph = l13_22_4.flatten := Fast.names_sound h14_26_13_4

def b10_6_5_2_0 : Bool := Fast.all (Fast.refute 5 10) 9 2 m10_6_5 d10_6_5_2_0
checked k10_6_5_2_0 : b10_6_5_2_0
theorem c10_6_5_2_0 : ∀ e ∈ d10_6_5_2_0, e.Ok 5 9 2 m10_6_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_6_5_2_0

def a9_9_3_2 : Bool := Fast.names d9_9_3_2 m8_7_2.flatten
checked h9_9_3_2 : a9_9_3_2
theorem n9_9_3_2 : d9_9_3_2.map Entry.graph = m8_7_2.flatten := Fast.names_sound h9_9_3_2

def a8_6_2_2 : Bool := Fast.names d8_6_2_2 m7_4_2.flatten
checked h8_6_2_2 : a8_6_2_2
theorem n8_6_2_2 : d8_6_2_2.map Entry.graph = m7_4_2.flatten := Fast.names_sound h8_6_2_2

def a9_6_3_2 : Bool := Fast.names d9_6_3_2 m8_4_2.flatten
checked h9_6_3_2 : a9_6_3_2
theorem n9_6_3_2 : d9_6_3_2.map Entry.graph = m8_4_2.flatten := Fast.names_sound h9_6_3_2

def a10_9_4_2 : Bool := Fast.names d10_9_4_2 l9_7_2.flatten
checked h10_9_4_2 : a10_9_4_2
theorem n10_9_4_2 : d10_9_4_2.map Entry.graph = l9_7_2.flatten := Fast.names_sound h10_9_4_2

def b7_3_3_3_0 : Bool := Fast.all (Fast.refute 5 7) 6 3 m7_3_3 d7_3_3_3_0
checked k7_3_3_3_0 : b7_3_3_3_0
theorem c7_3_3_3_0 : ∀ e ∈ d7_3_3_3_0, e.Ok 5 6 3 m7_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_3_3_0

def a9_5_3_2 : Bool := Fast.names d9_5_3_2 m8_3_2.flatten
checked h9_5_3_2 : a9_5_3_2
theorem n9_5_3_2 : d9_5_3_2.map Entry.graph = m8_3_2.flatten := Fast.names_sound h9_5_3_2

def b7_3_3_2_0 : Bool := Fast.all (Fast.refute 5 7) 6 2 m7_3_3 d7_3_3_2_0
checked k7_3_3_2_0 : b7_3_3_2_0
theorem c7_3_3_2_0 : ∀ e ∈ d7_3_3_2_0, e.Ok 5 6 2 m7_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_3_2_0

def a7_2_2_1 : Bool := Fast.names d7_2_2_1 m6_1_1.flatten
checked h7_2_2_1 : a7_2_2_1
theorem n7_2_2_1 : d7_2_2_1.map Entry.graph = m6_1_1.flatten := Fast.names_sound h7_2_2_1

def a7_2_1_1 : Bool := Fast.names d7_2_1_1 m6_1_1.flatten
checked h7_2_1_1 : a7_2_1_1
theorem n7_2_1_1 : d7_2_1_1.map Entry.graph = m6_1_1.flatten := Fast.names_sound h7_2_1_1

def a6_3_2_1 : Bool := Fast.names d6_3_2_1 m5_2_1.flatten
checked h6_3_2_1 : a6_3_2_1
theorem n6_3_2_1 : d6_3_2_1.map Entry.graph = m5_2_1.flatten := Fast.names_sound h6_3_2_1

def a10_8_4_4 : Bool := Fast.names d10_8_4_4 m9_4_4.flatten
checked h10_8_4_4 : a10_8_4_4
theorem n10_8_4_4 : d10_8_4_4.map Entry.graph = m9_4_4.flatten := Fast.names_sound h10_8_4_4

def b6_3_2_2_0 : Bool := Fast.all (Fast.refute 5 6) 5 2 m6_3_2 d6_3_2_2_0
checked k6_3_2_2_0 : b6_3_2_2_0
theorem c6_3_2_2_0 : ∀ e ∈ d6_3_2_2_0, e.Ok 5 5 2 m6_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_3_2_2_0

def a11_11_5_3 : Bool := Fast.names d11_11_5_3 l10_8_3.flatten
checked h11_11_5_3 : a11_11_5_3
theorem n11_11_5_3 : d11_11_5_3.map Entry.graph = l10_8_3.flatten := Fast.names_sound h11_11_5_3

def b8_4_2_1_0 : Bool := Fast.all (Fast.refute 5 8) 7 1 m8_4_2 d8_4_2_1_0
checked k8_4_2_1_0 : b8_4_2_1_0
theorem c8_4_2_1_0 : ∀ e ∈ d8_4_2_1_0, e.Ok 5 7 1 m8_4_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_4_2_1_0

def b7_3_1_1_0 : Bool := Fast.all (Fast.refute 5 7) 6 1 m7_3_1 d7_3_1_1_0
checked k7_3_1_1_0 : b7_3_1_1_0
theorem c7_3_1_1_0 : ∀ e ∈ d7_3_1_1_0, e.Ok 5 6 1 m7_3_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_1_1_0

def b5_1_1_1_0 : Bool := Fast.all (Fast.refute 5 5) 4 1 m5_1_1 d5_1_1_1_0
checked k5_1_1_1_0 : b5_1_1_1_0
theorem c5_1_1_1_0 : ∀ e ∈ d5_1_1_1_0, e.Ok 5 4 1 m5_1_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 5) k5_1_1_1_0


end ContactProofs.Enum.S5_14
