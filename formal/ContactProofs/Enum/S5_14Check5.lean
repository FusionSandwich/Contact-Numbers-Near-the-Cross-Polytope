/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S5_14Data

/-! The graph search in dimension 5, checked by the kernel, part 5. -/

noncomputable section
namespace ContactProofs.Enum.S5_14

def b13_22_4_4_3 : Bool := Fast.all (Fast.refute 5 13) 12 4 m13_22_4 d13_22_4_4_3
checked k13_22_4_4_3 : b13_22_4_4_3
theorem c13_22_4_4_3 : ∀ e ∈ d13_22_4_4_3, e.Ok 5 12 4 m13_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_22_4_4_3

def e14_26_13 : Bool := Fast.both (kills 5 14 q14_26_13.flatten) (parts m14_26_13.flatten l14_26_13.flatten q14_26_13.flatten)
checked f14_26_13 : e14_26_13

def b14_26_13_4_0 : Bool := Fast.all (Fast.refute 5 14) 13 4 m14_26_13 d14_26_13_4_0
checked k14_26_13_4_0 : b14_26_13_4_0
theorem c14_26_13_4_0 : ∀ e ∈ d14_26_13_4_0, e.Ok 5 13 4 m14_26_13.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_26_13_4_0

def b11_14_3_3_0 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_14_3 d11_14_3_3_0
checked k11_14_3_3_0 : b11_14_3_3_0
theorem c11_14_3_3_0 : ∀ e ∈ d11_14_3_3_0, e.Ok 5 10 3 m11_14_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_14_3_3_0

def e9_8_3 : Bool := Fast.both (kills 5 9 q9_8_3.flatten) (parts m9_8_3.flatten l9_8_3.flatten q9_8_3.flatten)
checked f9_8_3 : e9_8_3

def b14_25_13_4_0 : Bool := Fast.all (Fast.refute 5 14) 13 4 m14_25_13 d14_25_13_4_0
checked k14_25_13_4_0 : b14_25_13_4_0
theorem c14_25_13_4_0 : ∀ e ∈ d14_25_13_4_0, e.Ok 5 13 4 m14_25_13.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 14) k14_25_13_4_0

def b10_12_3_3_2 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_12_3 d10_12_3_3_2
checked k10_12_3_3_2 : b10_12_3_3_2
theorem c10_12_3_3_2 : ∀ e ∈ d10_12_3_3_2, e.Ok 5 9 3 m10_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_12_3_3_2

def b12_18_4_3_1 : Bool := Fast.all (Fast.refute 5 12) 11 3 m12_18_4 d12_18_4_3_1
checked k12_18_4_3_1 : b12_18_4_3_1
theorem c12_18_4_3_1 : ∀ e ∈ d12_18_4_3_1, e.Ok 5 11 3 m12_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_18_4_3_1

def e9_8_2 : Bool := Fast.both (kills 5 9 q9_8_2.flatten) (parts m9_8_2.flatten l9_8_2.flatten q9_8_2.flatten)
checked f9_8_2 : e9_8_2

def a12_18_4_4 : Bool := Fast.names d12_18_4_4 l11_14_4.flatten
checked h12_18_4_4 : a12_18_4_4
theorem n12_18_4_4 : d12_18_4_4.map Entry.graph = l11_14_4.flatten := Fast.names_sound h12_18_4_4

def e12_16_5 : Bool := Fast.both (kills 5 12 q12_16_5.flatten) (parts m12_16_5.flatten l12_16_5.flatten q12_16_5.flatten)
checked f12_16_5 : e12_16_5

def a11_14_4_3 : Bool := Fast.names d11_14_4_3 l10_11_3.flatten
checked h11_14_4_3 : a11_14_4_3
theorem n11_14_4_3 : d11_14_4_3.map Entry.graph = l10_11_3.flatten := Fast.names_sound h11_14_4_3

def b9_7_3_2_0 : Bool := Fast.all (Fast.refute 5 9) 8 2 m9_7_3 d9_7_3_2_0
checked k9_7_3_2_0 : b9_7_3_2_0
theorem c9_7_3_2_0 : ∀ e ∈ d9_7_3_2_0, e.Ok 5 8 2 m9_7_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_7_3_2_0

def a11_14_4_4 : Bool := Fast.names d11_14_4_4 l10_10_4.flatten
checked h11_14_4_4 : a11_14_4_4
theorem n11_14_4_4 : d11_14_4_4.map Entry.graph = l10_10_4.flatten := Fast.names_sound h11_14_4_4

def b9_6_3_2_0 : Bool := Fast.all (Fast.refute 5 9) 8 2 m9_6_3 d9_6_3_2_0
checked k9_6_3_2_0 : b9_6_3_2_0
theorem c9_6_3_2_0 : ∀ e ∈ d9_6_3_2_0, e.Ok 5 8 2 m9_6_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_6_3_2_0

def a12_17_4_4 : Bool := Fast.names d12_17_4_4 m11_13_4.flatten
checked h12_17_4_4 : a12_17_4_4
theorem n12_17_4_4 : d12_17_4_4.map Entry.graph = m11_13_4.flatten := Fast.names_sound h12_17_4_4

def a13_21_5_4 : Bool := Fast.names d13_21_5_4 l12_17_4.flatten
checked h13_21_5_4 : a13_21_5_4
theorem n13_21_5_4 : d13_21_5_4.map Entry.graph = l12_17_4.flatten := Fast.names_sound h13_21_5_4

def b8_5_3_3_0 : Bool := Fast.all (Fast.refute 5 8) 7 3 m8_5_3 d8_5_3_3_0
checked k8_5_3_3_0 : b8_5_3_3_0
theorem c8_5_3_3_0 : ∀ e ∈ d8_5_3_3_0, e.Ok 5 7 3 m8_5_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_5_3_3_0

def a14_26_13_5 : Bool := Fast.names d14_26_13_5 l13_21_5.flatten
checked h14_26_13_5 : a14_26_13_5
theorem n14_26_13_5 : d14_26_13_5.map Entry.graph = l13_21_5.flatten := Fast.names_sound h14_26_13_5

def b8_4_3_2_0 : Bool := Fast.all (Fast.refute 5 8) 7 2 m8_4_3 d8_4_3_2_0
checked k8_4_3_2_0 : b8_4_3_2_0
theorem c8_4_3_2_0 : ∀ e ∈ d8_4_3_2_0, e.Ok 5 7 2 m8_4_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_4_3_2_0

def a12_16_5_3 : Bool := Fast.names d12_16_5_3 m11_13_3.flatten
checked h12_16_5_3 : a12_16_5_3
theorem n12_16_5_3 : d12_16_5_3.map Entry.graph = m11_13_3.flatten := Fast.names_sound h12_16_5_3

def a10_10_3_2 : Bool := Fast.names d10_10_3_2 l9_8_2.flatten
checked h10_10_3_2 : a10_10_3_2
theorem n10_10_3_2 : d10_10_3_2.map Entry.graph = l9_8_2.flatten := Fast.names_sound h10_10_3_2

def a14_25_13_4 : Bool := Fast.names d14_25_13_4 l13_21_4.flatten
checked h14_25_13_4 : a14_25_13_4
theorem n14_25_13_4 : d14_25_13_4.map Entry.graph = l13_21_4.flatten := Fast.names_sound h14_25_13_4

def a7_5_2_2 : Bool := Fast.names d7_5_2_2 m6_3_2.flatten
checked h7_5_2_2 : a7_5_2_2
theorem n7_5_2_2 : d7_5_2_2.map Entry.graph = m6_3_2.flatten := Fast.names_sound h7_5_2_2

def a10_8_3_2 : Bool := Fast.names d10_8_3_2 l9_6_2.flatten
checked h10_8_3_2 : a10_8_3_2
theorem n10_8_3_2 : d10_8_3_2.map Entry.graph = l9_6_2.flatten := Fast.names_sound h10_8_3_2

def a9_6_4_3 : Bool := Fast.names d9_6_4_3 m8_3_3.flatten
checked h9_6_4_3 : a9_6_4_3
theorem n9_6_4_3 : d9_6_4_3.map Entry.graph = m8_3_3.flatten := Fast.names_sound h9_6_4_3

def b7_2_2_2_0 : Bool := Fast.all (Fast.refute 5 7) 6 2 m7_2_2 d7_2_2_2_0
checked k7_2_2_2_0 : b7_2_2_2_0
theorem c7_2_2_2_0 : ∀ e ∈ d7_2_2_2_0, e.Ok 5 6 2 m7_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_2_2_2_0

def a7_3_2_2 : Bool := Fast.names d7_3_2_2 m6_1_1.flatten
checked h7_3_2_2 : a7_3_2_2
theorem n7_3_2_2 : d7_3_2_2.map Entry.graph = m6_1_1.flatten := Fast.names_sound h7_3_2_2

def a8_4_2_1 : Bool := Fast.names d8_4_2_1 m7_3_1.flatten
checked h8_4_2_1 : a8_4_2_1
theorem n8_4_2_1 : d8_4_2_1.map Entry.graph = m7_3_1.flatten := Fast.names_sound h8_4_2_1

def a5_2_1_1 : Bool := Fast.names d5_2_1_1 m4_1_1.flatten
checked h5_2_1_1 : a5_2_1_1
theorem n5_2_1_1 : d5_2_1_1.map Entry.graph = m4_1_1.flatten := Fast.names_sound h5_2_1_1

def a9_4_4_1 : Bool := Fast.names d9_4_4_1 m8_3_1.flatten
checked h9_4_4_1 : a9_4_4_1
theorem n9_4_4_1 : d9_4_4_1.map Entry.graph = m8_3_1.flatten := Fast.names_sound h9_4_4_1

def b6_2_2_2_0 : Bool := Fast.all (Fast.refute 5 6) 5 2 m6_2_2 d6_2_2_2_0
checked k6_2_2_2_0 : b6_2_2_2_0
theorem c6_2_2_2_0 : ∀ e ∈ d6_2_2_2_0, e.Ok 5 5 2 m6_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_2_2_2_0

def a11_11_5_2 : Bool := Fast.names d11_11_5_2 m10_9_2.flatten
checked h11_11_5_2 : a11_11_5_2
theorem n11_11_5_2 : d11_11_5_2.map Entry.graph = m10_9_2.flatten := Fast.names_sound h11_11_5_2

def b8_4_3_1_0 : Bool := Fast.all (Fast.refute 5 8) 7 1 m8_4_3 d8_4_3_1_0
checked k8_4_3_1_0 : b8_4_3_1_0
theorem c8_4_3_1_0 : ∀ e ∈ d8_4_3_1_0, e.Ok 5 7 1 m8_4_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_4_3_1_0

def b7_2_2_1_0 : Bool := Fast.all (Fast.refute 5 7) 6 1 m7_2_2 d7_2_2_1_0
checked k7_2_2_1_0 : b7_2_2_1_0
theorem c7_2_2_1_0 : ∀ e ∈ d7_2_2_1_0, e.Ok 5 6 1 m7_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_2_2_1_0

def b6_1_1_1_0 : Bool := Fast.all (Fast.refute 5 6) 5 1 m6_1_1 d6_1_1_1_0
checked k6_1_1_1_0 : b6_1_1_1_0
theorem c6_1_1_1_0 : ∀ e ∈ d6_1_1_1_0, e.Ok 5 5 1 m6_1_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_1_1_1_0


end ContactProofs.Enum.S5_14
