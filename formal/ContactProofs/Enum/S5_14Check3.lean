/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S5_14Data

/-! The graph search in dimension 5, checked by the kernel, part 3. -/

noncomputable section
namespace ContactProofs.Enum.S5_14

def b13_22_4_4_1 : Bool := Fast.all (Fast.refute 5 13) 12 4 m13_22_4 d13_22_4_4_1
checked k13_22_4_4_1 : b13_22_4_4_1
theorem c13_22_4_4_1 : ∀ e ∈ d13_22_4_4_1, e.Ok 5 12 4 m13_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_22_4_4_1

def b13_21_5_4_0 : Bool := Fast.all (Fast.refute 5 13) 12 4 m13_21_5 d13_21_5_4_0
checked k13_21_5_4_0 : b13_21_5_4_0
theorem c13_21_5_4_0 : ∀ e ∈ d13_21_5_4_0, e.Ok 5 12 4 m13_21_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_21_5_4_0

def e12_17_4 : Bool := Fast.both (kills 5 12 q12_17_4.flatten) (parts m12_17_4.flatten l12_17_4.flatten q12_17_4.flatten)
checked f12_17_4 : e12_17_4

def b11_15_3_3_1 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_15_3 d11_15_3_3_1
checked k11_15_3_3_1 : b11_15_3_3_1
theorem c11_15_3_3_1 : ∀ e ∈ d11_15_3_3_1, e.Ok 5 10 3 m11_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_15_3_3_1

def b10_12_3_3_0 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_12_3 d10_12_3_3_0
checked k10_12_3_3_0 : b10_12_3_3_0
theorem c10_12_3_3_0 : ∀ e ∈ d10_12_3_3_0, e.Ok 5 9 3 m10_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_12_3_3_0

def b11_15_3_3_3 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_15_3 d11_15_3_3_3
checked k11_15_3_3_3 : b11_15_3_3_3
theorem c11_15_3_3_3 : ∀ e ∈ d11_15_3_3_3, e.Ok 5 10 3 m11_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_15_3_3_3

def b11_13_3_3_0 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_13_3 d11_13_3_3_0
checked k11_13_3_3_0 : b11_13_3_3_0
theorem c11_13_3_3_0 : ∀ e ∈ d11_13_3_3_0, e.Ok 5 10 3 m11_13_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_13_3_3_0

def e10_11_3 : Bool := Fast.both (kills 5 10 q10_11_3.flatten) (parts m10_11_3.flatten l10_11_3.flatten q10_11_3.flatten)
checked f10_11_3 : e10_11_3

def e10_8_4 : Bool := Fast.both (kills 5 10 q10_8_4.flatten) (parts m10_8_4.flatten l10_8_4.flatten q10_8_4.flatten)
checked f10_8_4 : e10_8_4

def e10_8_3 : Bool := Fast.both (kills 5 10 q10_8_3.flatten) (parts m10_8_3.flatten l10_8_3.flatten q10_8_3.flatten)
checked f10_8_3 : e10_8_3

def a11_15_3_3 : Bool := Fast.names d11_15_3_3 l10_12_3.flatten
checked h11_15_3_3 : a11_15_3_3
theorem n11_15_3_3 : d11_15_3_3.map Entry.graph = l10_12_3.flatten := Fast.names_sound h11_15_3_3

def b9_7_3_3_0 : Bool := Fast.all (Fast.refute 5 9) 8 3 m9_7_3 d9_7_3_3_0
checked k9_7_3_3_0 : b9_7_3_3_0
theorem c9_7_3_3_0 : ∀ e ∈ d9_7_3_3_0, e.Ok 5 8 3 m9_7_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_7_3_3_0

def a12_18_4_3 : Bool := Fast.names d12_18_4_3 l11_15_3.flatten
checked h12_18_4_3 : a12_18_4_3
theorem n12_18_4_3 : d12_18_4_3.map Entry.graph = l11_15_3.flatten := Fast.names_sound h12_18_4_3

def b10_8_4_3_0 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_8_4 d10_8_4_3_0
checked k10_8_4_3_0 : b10_8_4_3_0
theorem c10_8_4_3_0 : ∀ e ∈ d10_8_4_3_0, e.Ok 5 9 3 m10_8_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_8_4_3_0

def b9_6_4_2_0 : Bool := Fast.all (Fast.refute 5 9) 8 2 m9_6_4 d9_6_4_2_0
checked k9_6_4_2_0 : b9_6_4_2_0
theorem c9_6_4_2_0 : ∀ e ∈ d9_6_4_2_0, e.Ok 5 8 2 m9_6_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_6_4_2_0

def a12_17_4_3 : Bool := Fast.names d12_17_4_3 m11_14_3.flatten
checked h12_17_4_3 : a12_17_4_3
theorem n12_17_4_3 : d12_17_4_3.map Entry.graph = m11_14_3.flatten := Fast.names_sound h12_17_4_3

def a11_13_4_3 : Bool := Fast.names d11_13_4_3 l10_10_3.flatten
checked h11_13_4_3 : a11_13_4_3
theorem n11_13_4_3 : d11_13_4_3.map Entry.graph = l10_10_3.flatten := Fast.names_sound h11_13_4_3

def b8_5_2_2_0 : Bool := Fast.all (Fast.refute 5 8) 7 2 m8_5_2 d8_5_2_2_0
checked k8_5_2_2_0 : b8_5_2_2_0
theorem c8_5_2_2_0 : ∀ e ∈ d8_5_2_2_0, e.Ok 5 7 2 m8_5_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_5_2_2_0

def b9_5_2_2_0 : Bool := Fast.all (Fast.refute 5 9) 8 2 m9_5_2 d9_5_2_2_0
checked k9_5_2_2_0 : b9_5_2_2_0
theorem c9_5_2_2_0 : ∀ e ∈ d9_5_2_2_0, e.Ok 5 8 2 m9_5_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_5_2_2_0

def b8_4_3_3_0 : Bool := Fast.all (Fast.refute 5 8) 7 3 m8_4_3 d8_4_3_3_0
checked k8_4_3_3_0 : b8_4_3_3_0
theorem c8_4_3_3_0 : ∀ e ∈ d8_4_3_3_0, e.Ok 5 7 3 m8_4_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_4_3_3_0

def a10_9_4_3 : Bool := Fast.names d10_9_4_3 l9_6_3.flatten
checked h10_9_4_3 : a10_9_4_3
theorem n10_9_4_3 : d10_9_4_3.map Entry.graph = l9_6_3.flatten := Fast.names_sound h10_9_4_3

def b7_4_2_2_0 : Bool := Fast.all (Fast.refute 5 7) 6 2 m7_4_2 d7_4_2_2_0
checked k7_4_2_2_0 : b7_4_2_2_0
theorem c7_4_2_2_0 : ∀ e ∈ d7_4_2_2_0, e.Ok 5 6 2 m7_4_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_4_2_2_0

def a10_10_4_2 : Bool := Fast.names d10_10_4_2 l9_8_2.flatten
checked h10_10_4_2 : a10_10_4_2
theorem n10_10_4_2 : d10_10_4_2.map Entry.graph = l9_8_2.flatten := Fast.names_sound h10_10_4_2

def a13_21_5_5 : Bool := Fast.names d13_21_5_5 l12_16_5.flatten
checked h13_21_5_5 : a13_21_5_5
theorem n13_21_5_5 : d13_21_5_5.map Entry.graph = l12_16_5.flatten := Fast.names_sound h13_21_5_5

def a8_4_3_2 : Bool := Fast.names d8_4_3_2 m7_2_2.flatten
checked h8_4_3_2 : a8_4_3_2
theorem n8_4_3_2 : d8_4_3_2.map Entry.graph = m7_2_2.flatten := Fast.names_sound h8_4_3_2

def a9_5_4_2 : Bool := Fast.names d9_5_4_2 m8_3_2.flatten
checked h9_5_4_2 : a9_5_4_2
theorem n9_5_4_2 : d9_5_4_2.map Entry.graph = m8_3_2.flatten := Fast.names_sound h9_5_4_2

def a10_7_4_2 : Bool := Fast.names d10_7_4_2 m9_5_2.flatten
checked h10_7_4_2 : a10_7_4_2
theorem n10_7_4_2 : d10_7_4_2.map Entry.graph = m9_5_2.flatten := Fast.names_sound h10_7_4_2

def a6_1_1_1 : Bool := Fast.names d6_1_1_1 m5_0_0.flatten
checked h6_1_1_1 : a6_1_1_1
theorem n6_1_1_1 : d6_1_1_1.map Entry.graph = m5_0_0.flatten := Fast.names_sound h6_1_1_1

def a8_4_3_1 : Bool := Fast.names d8_4_3_1 m7_3_1.flatten
checked h8_4_3_1 : a8_4_3_1
theorem n8_4_3_1 : d8_4_3_1.map Entry.graph = m7_3_1.flatten := Fast.names_sound h8_4_3_1

def a8_3_2_2 : Bool := Fast.names d8_3_2_2 m7_1_1.flatten
checked h8_3_2_2 : a8_3_2_2
theorem n8_3_2_2 : d8_3_2_2.map Entry.graph = m7_1_1.flatten := Fast.names_sound h8_3_2_2

def a7_3_3_3 : Bool := Fast.names d7_3_3_3 m6_0_0.flatten
checked h7_3_3_3 : a7_3_3_3
theorem n7_3_3_3 : d7_3_3_3.map Entry.graph = m6_0_0.flatten := Fast.names_sound h7_3_3_3

def a9_4_2_1 : Bool := Fast.names d9_4_2_1 m8_3_1.flatten
checked h9_4_2_1 : a9_4_2_1
theorem n9_4_2_1 : d9_4_2_1.map Entry.graph = m8_3_1.flatten := Fast.names_sound h9_4_2_1

def b9_4_4_1_0 : Bool := Fast.all (Fast.refute 5 9) 8 1 m9_4_4 d9_4_4_1_0
checked k9_4_4_1_0 : b9_4_4_1_0
theorem c9_4_4_1_0 : ∀ e ∈ d9_4_4_1_0, e.Ok 5 8 1 m9_4_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_4_4_1_0

def b9_4_2_1_0 : Bool := Fast.all (Fast.refute 5 9) 8 1 m9_4_2 d9_4_2_1_0
checked k9_4_2_1_0 : b9_4_2_1_0
theorem c9_4_2_1_0 : ∀ e ∈ d9_4_2_1_0, e.Ok 5 8 1 m9_4_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_4_2_1_0

def b7_2_1_1_0 : Bool := Fast.all (Fast.refute 5 7) 6 1 m7_2_1 d7_2_1_1_0
checked k7_2_1_1_0 : b7_2_1_1_0
theorem c7_2_1_1_0 : ∀ e ∈ d7_2_1_1_0, e.Ok 5 6 1 m7_2_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_2_1_1_0

def b11_11_5_2_0 : Bool := Fast.all (Fast.refute 5 11) 10 2 m11_11_5 d11_11_5_2_0
checked k11_11_5_2_0 : b11_11_5_2_0
theorem c11_11_5_2_0 : ∀ e ∈ d11_11_5_2_0, e.Ok 5 10 2 m11_11_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_5_2_0

def b11_11_5_3_0 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_11_5 d11_11_5_3_0
checked k11_11_5_3_0 : b11_11_5_3_0
theorem c11_11_5_3_0 : ∀ e ∈ d11_11_5_3_0, e.Ok 5 10 3 m11_11_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_5_3_0

def b11_11_5_4_0 : Bool := Fast.all (Fast.refute 5 11) 10 4 m11_11_5 d11_11_5_4_0
checked k11_11_5_4_0 : b11_11_5_4_0
theorem c11_11_5_4_0 : ∀ e ∈ d11_11_5_4_0, e.Ok 5 10 4 m11_11_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_5_4_0

def b11_11_5_5_0 : Bool := Fast.all (Fast.refute 5 11) 10 5 m11_11_5 d11_11_5_5_0
checked k11_11_5_5_0 : b11_11_5_5_0
theorem c11_11_5_5_0 : ∀ e ∈ d11_11_5_5_0, e.Ok 5 10 5 m11_11_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_11_5_5_0

def b12_16_5_5_0 : Bool := Fast.all (Fast.refute 5 12) 11 5 m12_16_5 d12_16_5_5_0
checked k12_16_5_5_0 : b12_16_5_5_0
theorem c12_16_5_5_0 : ∀ e ∈ d12_16_5_5_0, e.Ok 5 11 5 m12_16_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_16_5_5_0


end ContactProofs.Enum.S5_14
