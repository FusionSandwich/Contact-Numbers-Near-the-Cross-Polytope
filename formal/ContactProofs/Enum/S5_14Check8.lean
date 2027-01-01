/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S5_14Data

/-! The graph search in dimension 5, checked by the kernel, part 8. -/

noncomputable section
namespace ContactProofs.Enum.S5_14

def b12_18_4_4_1 : Bool := Fast.all (Fast.refute 5 12) 11 4 m12_18_4 d12_18_4_4_1
checked k12_18_4_4_1 : b12_18_4_4_1
theorem c12_18_4_4_1 : ∀ e ∈ d12_18_4_4_1, e.Ok 5 11 4 m12_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_18_4_4_1

def b12_18_4_4_3 : Bool := Fast.all (Fast.refute 5 12) 11 4 m12_18_4 d12_18_4_4_3
checked k12_18_4_4_3 : b12_18_4_4_3
theorem c12_18_4_4_3 : ∀ e ∈ d12_18_4_4_3, e.Ok 5 11 4 m12_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_18_4_4_3

def e11_14_4 : Bool := Fast.both (kills 5 11 q11_14_4.flatten) (parts m11_14_4.flatten l11_14_4.flatten q11_14_4.flatten)
checked f11_14_4 : e11_14_4

def e9_9_3 : Bool := Fast.both (kills 5 9 q9_9_3.flatten) (parts m9_9_3.flatten l9_9_3.flatten q9_9_3.flatten)
checked f9_9_3 : e9_9_3

def b12_17_4_3_0 : Bool := Fast.all (Fast.refute 5 12) 11 3 m12_17_4 d12_17_4_3_0
checked k12_17_4_3_0 : b12_17_4_3_0
theorem c12_17_4_3_0 : ∀ e ∈ d12_17_4_3_0, e.Ok 5 11 3 m12_17_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_17_4_3_0

def b11_14_3_3_1 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_14_3 d11_14_3_3_1
checked k11_14_3_3_1 : b11_14_3_3_1
theorem c11_14_3_3_1 : ∀ e ∈ d11_14_3_3_1, e.Ok 5 10 3 m11_14_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_14_3_3_1

def b10_10_3_3_0 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_10_3 d10_10_3_3_0
checked k10_10_3_3_0 : b10_10_3_3_0
theorem c10_10_3_3_0 : ∀ e ∈ d10_10_3_3_0, e.Ok 5 9 3 m10_10_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_10_3_3_0

def b12_16_5_4_0 : Bool := Fast.all (Fast.refute 5 12) 11 4 m12_16_5 d12_16_5_4_0
checked k12_16_5_4_0 : b12_16_5_4_0
theorem c12_16_5_4_0 : ∀ e ∈ d12_16_5_4_0, e.Ok 5 11 4 m12_16_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_16_5_4_0

def b9_8_3_3_0 : Bool := Fast.all (Fast.refute 5 9) 8 3 m9_8_3 d9_8_3_3_0
checked k9_8_3_3_0 : b9_8_3_3_0
theorem c9_8_3_3_0 : ∀ e ∈ d9_8_3_3_0, e.Ok 5 8 3 m9_8_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_8_3_3_0

def e10_9_3 : Bool := Fast.both (kills 5 10 q10_9_3.flatten) (parts m10_9_3.flatten l10_9_3.flatten q10_9_3.flatten)
checked f10_9_3 : e10_9_3

def b10_9_3_3_0 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_9_3 d10_9_3_3_0
checked k10_9_3_3_0 : b10_9_3_3_0
theorem c10_9_3_3_0 : ∀ e ∈ d10_9_3_3_0, e.Ok 5 9 3 m10_9_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_9_3_3_0

def a11_14_3_3 : Bool := Fast.names d11_14_3_3 l10_11_3.flatten
checked h11_14_3_3 : a11_14_3_3
theorem n11_14_3_3 : d11_14_3_3.map Entry.graph = l10_11_3.flatten := Fast.names_sound h11_14_3_3

def a10_11_3_3 : Bool := Fast.names d10_11_3_3 l9_8_3.flatten
checked h10_11_3_3 : a10_11_3_3
theorem n10_11_3_3 : d10_11_3_3.map Entry.graph = l9_8_3.flatten := Fast.names_sound h10_11_3_3

def b10_10_4_2_0 : Bool := Fast.all (Fast.refute 5 10) 9 2 m10_10_4 d10_10_4_2_0
checked k10_10_4_2_0 : b10_10_4_2_0
theorem c10_10_4_2_0 : ∀ e ∈ d10_10_4_2_0, e.Ok 5 9 2 m10_10_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_10_4_2_0

def b10_9_2_2_0 : Bool := Fast.all (Fast.refute 5 10) 9 2 m10_9_2 d10_9_2_2_0
checked k10_9_2_2_0 : b10_9_2_2_0
theorem c10_9_2_2_0 : ∀ e ∈ d10_9_2_2_0, e.Ok 5 9 2 m10_9_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_9_2_2_0

def b10_8_4_4_0 : Bool := Fast.all (Fast.refute 5 10) 9 4 m10_8_4 d10_8_4_4_0
checked k10_8_4_4_0 : b10_8_4_4_0
theorem c10_8_4_4_0 : ∀ e ∈ d10_8_4_4_0, e.Ok 5 9 4 m10_8_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_8_4_4_0

def a13_21_4_4 : Bool := Fast.names d13_21_4_4 l12_17_4.flatten
checked h13_21_4_4 : a13_21_4_4
theorem n13_21_4_4 : d13_21_4_4.map Entry.graph = l12_17_4.flatten := Fast.names_sound h13_21_4_4

def a10_10_4_3 : Bool := Fast.names d10_10_4_3 l9_7_3.flatten
checked h10_10_4_3 : a10_10_4_3
theorem n10_10_4_3 : d10_10_4_3.map Entry.graph = l9_7_3.flatten := Fast.names_sound h10_10_4_3

def b9_5_3_2_0 : Bool := Fast.all (Fast.refute 5 9) 8 2 m9_5_3 d9_5_3_2_0
checked k9_5_3_2_0 : b9_5_3_2_0
theorem c9_5_3_2_0 : ∀ e ∈ d9_5_3_2_0, e.Ok 5 8 2 m9_5_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_5_3_2_0

def a11_13_4_4 : Bool := Fast.names d11_13_4_4 l10_9_4.flatten
checked h11_13_4_4 : a11_13_4_4
theorem n11_13_4_4 : d11_13_4_4.map Entry.graph = l10_9_4.flatten := Fast.names_sound h11_13_4_4

def a9_7_2_2 : Bool := Fast.names d9_7_2_2 m8_5_2.flatten
checked h9_7_2_2 : a9_7_2_2
theorem n9_7_2_2 : d9_7_2_2.map Entry.graph = m8_5_2.flatten := Fast.names_sound h9_7_2_2

def a8_7_2_2 : Bool := Fast.names d8_7_2_2 m7_5_2.flatten
checked h8_7_2_2 : a8_7_2_2
theorem n8_7_2_2 : d8_7_2_2.map Entry.graph = m7_5_2.flatten := Fast.names_sound h8_7_2_2

def a8_5_3_2 : Bool := Fast.names d8_5_3_2 m7_3_2.flatten
checked h8_5_3_2 : a8_5_3_2
theorem n8_5_3_2 : d8_5_3_2.map Entry.graph = m7_3_2.flatten := Fast.names_sound h8_5_3_2

def a8_5_2_2 : Bool := Fast.names d8_5_2_2 m7_3_2.flatten
checked h8_5_2_2 : a8_5_2_2
theorem n8_5_2_2 : d8_5_2_2.map Entry.graph = m7_3_2.flatten := Fast.names_sound h8_5_2_2

def b8_3_2_2_0 : Bool := Fast.all (Fast.refute 5 8) 7 2 m8_3_2 d8_3_2_2_0
checked k8_3_2_2_0 : b8_3_2_2_0
theorem c8_3_2_2_0 : ∀ e ∈ d8_3_2_2_0, e.Ok 5 7 2 m8_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_3_2_2_0

def a10_8_4_3 : Bool := Fast.names d10_8_4_3 m9_5_3.flatten
checked h10_8_4_3 : a10_8_4_3
theorem n10_8_4_3 : d10_8_4_3.map Entry.graph = m9_5_3.flatten := Fast.names_sound h10_8_4_3

def a5_1_1_1 : Bool := Fast.names d5_1_1_1 m4_0_0.flatten
checked h5_1_1_1 : a5_1_1_1
theorem n5_1_1_1 : d5_1_1_1.map Entry.graph = m4_0_0.flatten := Fast.names_sound h5_1_1_1

def a6_2_2_2 : Bool := Fast.names d6_2_2_2 m5_0_0.flatten
checked h6_2_2_2 : a6_2_2_2
theorem n6_2_2_2 : d6_2_2_2.map Entry.graph = m5_0_0.flatten := Fast.names_sound h6_2_2_2

def a7_3_1_1 : Bool := Fast.names d7_3_1_1 m6_2_1.flatten
checked h7_3_1_1 : a7_3_1_1
theorem n7_3_1_1 : d7_3_1_1.map Entry.graph = m6_2_1.flatten := Fast.names_sound h7_3_1_1

def a8_3_3_2 : Bool := Fast.names d8_3_3_2 m7_1_1.flatten
checked h8_3_3_2 : a8_3_3_2
theorem n8_3_3_2 : d8_3_3_2.map Entry.graph = m7_1_1.flatten := Fast.names_sound h8_3_3_2

def a7_3_3_1 : Bool := Fast.names d7_3_3_1 m6_2_1.flatten
checked h7_3_3_1 : a7_3_3_1
theorem n7_3_3_1 : d7_3_3_1.map Entry.graph = m6_2_1.flatten := Fast.names_sound h7_3_3_1

def a9_4_3_1 : Bool := Fast.names d9_4_3_1 m8_3_1.flatten
checked h9_4_3_1 : a9_4_3_1
theorem n9_4_3_1 : d9_4_3_1.map Entry.graph = m8_3_1.flatten := Fast.names_sound h9_4_3_1

def a11_11_5_5 : Bool := Fast.names d11_11_5_5 m10_6_5.flatten
checked h11_11_5_5 : a11_11_5_5
theorem n11_11_5_5 : d11_11_5_5.map Entry.graph = m10_6_5.flatten := Fast.names_sound h11_11_5_5

def b8_3_1_1_0 : Bool := Fast.all (Fast.refute 5 8) 7 1 m8_3_1 d8_3_1_1_0
checked k8_3_1_1_0 : b8_3_1_1_0
theorem c8_3_1_1_0 : ∀ e ∈ d8_3_1_1_0, e.Ok 5 7 1 m8_3_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_3_1_1_0

def b6_2_1_1_0 : Bool := Fast.all (Fast.refute 5 6) 5 1 m6_2_1 d6_2_1_1_0
checked k6_2_1_1_0 : b6_2_1_1_0
theorem c6_2_1_1_0 : ∀ e ∈ d6_2_1_1_0, e.Ok 5 5 1 m6_2_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_2_1_1_0

def b5_2_1_1_0 : Bool := Fast.all (Fast.refute 5 5) 4 1 m5_2_1 d5_2_1_1_0
checked k5_2_1_1_0 : b5_2_1_1_0
theorem c5_2_1_1_0 : ∀ e ∈ d5_2_1_1_0, e.Ok 5 4 1 m5_2_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 5) k5_2_1_1_0


end ContactProofs.Enum.S5_14
