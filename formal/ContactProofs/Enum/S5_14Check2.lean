/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S5_14Data

/-! The graph search in dimension 5, checked by the kernel, part 2. -/

noncomputable section
namespace ContactProofs.Enum.S5_14

def b13_22_4_4_0 : Bool := Fast.all (Fast.refute 5 13) 12 4 m13_22_4 d13_22_4_4_0
checked k13_22_4_4_0 : b13_22_4_4_0
theorem c13_22_4_4_0 : ∀ e ∈ d13_22_4_4_0, e.Ok 5 12 4 m13_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_22_4_4_0

def b13_21_4_4_0 : Bool := Fast.all (Fast.refute 5 13) 12 4 m13_21_4 d13_21_4_4_0
checked k13_21_4_4_0 : b13_21_4_4_0
theorem c13_21_4_4_0 : ∀ e ∈ d13_21_4_4_0, e.Ok 5 12 4 m13_21_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_21_4_4_0

def b12_18_4_3_0 : Bool := Fast.all (Fast.refute 5 12) 11 3 m12_18_4 d12_18_4_3_0
checked k12_18_4_3_0 : b12_18_4_3_0
theorem c12_18_4_3_0 : ∀ e ∈ d12_18_4_3_0, e.Ok 5 11 3 m12_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_18_4_3_0

def b11_15_3_3_2 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_15_3 d11_15_3_3_2
checked k11_15_3_3_2 : b11_15_3_3_2
theorem c11_15_3_3_2 : ∀ e ∈ d11_15_3_3_2, e.Ok 5 10 3 m11_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_15_3_3_2

def b10_12_3_3_1 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_12_3 d10_12_3_3_1
checked k10_12_3_3_1 : b10_12_3_3_1
theorem c10_12_3_3_1 : ∀ e ∈ d10_12_3_3_1, e.Ok 5 9 3 m10_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_12_3_3_1

def e9_7_3 : Bool := Fast.both (kills 5 9 q9_7_3.flatten) (parts m9_7_3.flatten l9_7_3.flatten q9_7_3.flatten)
checked f9_7_3 : e9_7_3

def b11_13_4_3_0 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_13_4 d11_13_4_3_0
checked k11_13_4_3_0 : b11_13_4_3_0
theorem c11_13_4_3_0 : ∀ e ∈ d11_13_4_3_0, e.Ok 5 10 3 m11_13_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_13_4_3_0

def b12_16_5_3_0 : Bool := Fast.all (Fast.refute 5 12) 11 3 m12_16_5 d12_16_5_3_0
checked k12_16_5_3_0 : b12_16_5_3_0
theorem c12_16_5_3_0 : ∀ e ∈ d12_16_5_3_0, e.Ok 5 11 3 m12_16_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_16_5_3_0

def e10_10_3 : Bool := Fast.both (kills 5 10 q10_10_3.flatten) (parts m10_10_3.flatten l10_10_3.flatten q10_10_3.flatten)
checked f10_10_3 : e10_10_3

def e9_6_3 : Bool := Fast.both (kills 5 9 q9_6_3.flatten) (parts m9_6_3.flatten l9_6_3.flatten q9_6_3.flatten)
checked f9_6_3 : e9_6_3

def b11_12_4_3_0 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_12_4 d11_12_4_3_0
checked k11_12_4_3_0 : b11_12_4_3_0
theorem c11_12_4_3_0 : ∀ e ∈ d11_12_4_3_0, e.Ok 5 10 3 m11_12_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_4_3_0

def a10_12_3_3 : Bool := Fast.names d10_12_3_3 l9_9_3.flatten
checked h10_12_3_3 : a10_12_3_3
theorem n10_12_3_3 : d10_12_3_3.map Entry.graph = l9_9_3.flatten := Fast.names_sound h10_12_3_3

def b11_12_4_4_0 : Bool := Fast.all (Fast.refute 5 11) 10 4 m11_12_4 d11_12_4_4_0
checked k11_12_4_4_0 : b11_12_4_4_0
theorem c11_12_4_4_0 : ∀ e ∈ d11_12_4_4_0, e.Ok 5 10 4 m11_12_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_12_4_4_0

def b8_7_2_2_0 : Bool := Fast.all (Fast.refute 5 8) 7 2 m8_7_2 d8_7_2_2_0
checked k8_7_2_2_0 : b8_7_2_2_0
theorem c8_7_2_2_0 : ∀ e ∈ d8_7_2_2_0, e.Ok 5 7 2 m8_7_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_7_2_2_0

def a9_9_3_3 : Bool := Fast.names d9_9_3_3 l8_6_3.flatten
checked h9_9_3_3 : a9_9_3_3
theorem n9_9_3_3 : d9_9_3_3.map Entry.graph = l8_6_3.flatten := Fast.names_sound h9_9_3_3

def b9_6_4_3_0 : Bool := Fast.all (Fast.refute 5 9) 8 3 m9_6_4 d9_6_4_3_0
checked k9_6_4_3_0 : b9_6_4_3_0
theorem c9_6_4_3_0 : ∀ e ∈ d9_6_4_3_0, e.Ok 5 8 3 m9_6_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_6_4_3_0

def a10_10_3_3 : Bool := Fast.names d10_10_3_3 l9_7_3.flatten
checked h10_10_3_3 : a10_10_3_3
theorem n10_10_3_3 : d10_10_3_3.map Entry.graph = l9_7_3.flatten := Fast.names_sound h10_10_3_3

def a9_8_3_3 : Bool := Fast.names d9_8_3_3 m8_5_3.flatten
checked h9_8_3_3 : a9_8_3_3
theorem n9_8_3_3 : d9_8_3_3.map Entry.graph = m8_5_3.flatten := Fast.names_sound h9_8_3_3

def a9_8_3_2 : Bool := Fast.names d9_8_3_2 m8_6_2.flatten
checked h9_8_3_2 : a9_8_3_2
theorem n9_8_3_2 : d9_8_3_2.map Entry.graph = m8_6_2.flatten := Fast.names_sound h9_8_3_2

def a9_7_3_2 : Bool := Fast.names d9_7_3_2 m8_5_2.flatten
checked h9_7_3_2 : a9_7_3_2
theorem n9_7_3_2 : d9_7_3_2.map Entry.graph = m8_5_2.flatten := Fast.names_sound h9_7_3_2

def a10_10_4_4 : Bool := Fast.names d10_10_4_4 l9_6_4.flatten
checked h10_10_4_4 : a10_10_4_4
theorem n10_10_4_4 : d10_10_4_4.map Entry.graph = l9_6_4.flatten := Fast.names_sound h10_10_4_4

def a11_12_4_3 : Bool := Fast.names d11_12_4_3 l10_9_3.flatten
checked h11_12_4_3 : a11_12_4_3
theorem n11_12_4_3 : d11_12_4_3.map Entry.graph = l10_9_3.flatten := Fast.names_sound h11_12_4_3

def a9_6_4_2 : Bool := Fast.names d9_6_4_2 m8_4_2.flatten
checked h9_6_4_2 : a9_6_4_2
theorem n9_6_4_2 : d9_6_4_2.map Entry.graph = m8_4_2.flatten := Fast.names_sound h9_6_4_2

def a10_9_2_2 : Bool := Fast.names d10_9_2_2 l9_7_2.flatten
checked h10_9_2_2 : a10_9_2_2
theorem n10_9_2_2 : d10_9_2_2.map Entry.graph = l9_7_2.flatten := Fast.names_sound h10_9_2_2

def a8_5_3_3 : Bool := Fast.names d8_5_3_3 m7_2_2.flatten
checked h8_5_3_3 : a8_5_3_3
theorem n8_5_3_3 : d8_5_3_3.map Entry.graph = m7_2_2.flatten := Fast.names_sound h8_5_3_3

def a9_6_3_3 : Bool := Fast.names d9_6_3_3 m8_3_3.flatten
checked h9_6_3_3 : a9_6_3_3
theorem n9_6_3_3 : d9_6_3_3.map Entry.graph = m8_3_3.flatten := Fast.names_sound h9_6_3_3

def a9_5_2_2 : Bool := Fast.names d9_5_2_2 m8_3_2.flatten
checked h9_5_2_2 : a9_5_2_2
theorem n9_5_2_2 : d9_5_2_2.map Entry.graph = m8_3_2.flatten := Fast.names_sound h9_5_2_2

def a6_2_1_1 : Bool := Fast.names d6_2_1_1 m5_1_1.flatten
checked h6_2_1_1 : a6_2_1_1
theorem n6_2_1_1 : d6_2_1_1.map Entry.graph = m5_1_1.flatten := Fast.names_sound h6_2_1_1

def a7_1_1_1 : Bool := Fast.names d7_1_1_1 m6_0_0.flatten
checked h7_1_1_1 : a7_1_1_1
theorem n7_1_1_1 : d7_1_1_1.map Entry.graph = m6_0_0.flatten := Fast.names_sound h7_1_1_1

def a8_3_2_1 : Bool := Fast.names d8_3_2_1 m7_2_1.flatten
checked h8_3_2_1 : a8_3_2_1
theorem n8_3_2_1 : d8_3_2_1.map Entry.graph = m7_2_1.flatten := Fast.names_sound h8_3_2_1

def a7_3_3_2 : Bool := Fast.names d7_3_3_2 m6_1_1.flatten
checked h7_3_3_2 : a7_3_3_2
theorem n7_3_3_2 : d7_3_3_2.map Entry.graph = m6_1_1.flatten := Fast.names_sound h7_3_3_2

def a10_7_4_3 : Bool := Fast.names d10_7_4_3 m9_4_3.flatten
checked h10_7_4_3 : a10_7_4_3
theorem n10_7_4_3 : d10_7_4_3.map Entry.graph = m9_4_3.flatten := Fast.names_sound h10_7_4_3

def a12_16_5_5 : Bool := Fast.names d12_16_5_5 m11_11_5.flatten
checked h12_16_5_5 : a12_16_5_5
theorem n12_16_5_5 : d12_16_5_5.map Entry.graph = m11_11_5.flatten := Fast.names_sound h12_16_5_5

def b7_3_2_1_0 : Bool := Fast.all (Fast.refute 5 7) 6 1 m7_3_2 d7_3_2_1_0
checked k7_3_2_1_0 : b7_3_2_1_0
theorem c7_3_2_1_0 : ∀ e ∈ d7_3_2_1_0, e.Ok 5 6 1 m7_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_2_1_0

def b7_1_1_1_0 : Bool := Fast.all (Fast.refute 5 7) 6 1 m7_1_1 d7_1_1_1_0
checked k7_1_1_1_0 : b7_1_1_1_0
theorem c7_1_1_1_0 : ∀ e ∈ d7_1_1_1_0, e.Ok 5 6 1 m7_1_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_1_1_1_0

def b4_1_1_1_0 : Bool := Fast.all (Fast.refute 5 4) 3 1 m4_1_1 d4_1_1_1_0
checked k4_1_1_1_0 : b4_1_1_1_0
theorem c4_1_1_1_0 : ∀ e ∈ d4_1_1_1_0, e.Ok 5 3 1 m4_1_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 4) k4_1_1_1_0


end ContactProofs.Enum.S5_14
