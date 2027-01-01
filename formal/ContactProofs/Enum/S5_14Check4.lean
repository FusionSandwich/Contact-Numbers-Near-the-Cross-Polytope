/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S5_14Data

/-! The graph search in dimension 5, checked by the kernel, part 4. -/

noncomputable section
namespace ContactProofs.Enum.S5_14

def b13_22_4_4_2 : Bool := Fast.all (Fast.refute 5 13) 12 4 m13_22_4 d13_22_4_4_2
checked k13_22_4_4_2 : b13_22_4_4_2
theorem c13_22_4_4_2 : ∀ e ∈ d13_22_4_4_2, e.Ok 5 12 4 m13_22_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 13) k13_22_4_4_2

def e13_22_4 : Bool := Fast.both (kills 5 13 q13_22_4.flatten) (parts m13_22_4.flatten l13_22_4.flatten q13_22_4.flatten)
checked f13_22_4 : e13_22_4

def e13_21_5 : Bool := Fast.both (kills 5 13 q13_21_5.flatten) (parts m13_21_5.flatten l13_21_5.flatten q13_21_5.flatten)
checked f13_21_5 : e13_21_5

def b11_15_3_3_0 : Bool := Fast.all (Fast.refute 5 11) 10 3 m11_15_3 d11_15_3_3_0
checked k11_15_3_3_0 : b11_15_3_3_0
theorem c11_15_3_3_0 : ∀ e ∈ d11_15_3_3_0, e.Ok 5 10 3 m11_15_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_15_3_3_0

def b10_11_3_3_0 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_11_3 d10_11_3_3_0
checked k10_11_3_3_0 : b10_11_3_3_0
theorem c10_11_3_3_0 : ∀ e ∈ d10_11_3_3_0, e.Ok 5 9 3 m10_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_11_3_3_0

def e10_10_4 : Bool := Fast.both (kills 5 10 q10_10_4.flatten) (parts m10_10_4.flatten l10_10_4.flatten q10_10_4.flatten)
checked f10_10_4 : e10_10_4

def b9_9_3_3_0 : Bool := Fast.all (Fast.refute 5 9) 8 3 m9_9_3 d9_9_3_3_0
checked k9_9_3_3_0 : b9_9_3_3_0
theorem c9_9_3_3_0 : ∀ e ∈ d9_9_3_3_0, e.Ok 5 8 3 m9_9_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_9_3_3_0

def b10_10_4_3_0 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_10_4 d10_10_4_3_0
checked k10_10_4_3_0 : b10_10_4_3_0
theorem c10_10_4_3_0 : ∀ e ∈ d10_10_4_3_0, e.Ok 5 9 3 m10_10_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_10_4_3_0

def b10_10_4_4_0 : Bool := Fast.all (Fast.refute 5 10) 9 4 m10_10_4 d10_10_4_4_0
checked k10_10_4_4_0 : b10_10_4_4_0
theorem c10_10_4_4_0 : ∀ e ∈ d10_10_4_4_0, e.Ok 5 9 4 m10_10_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_10_4_4_0

def e10_7_4 : Bool := Fast.both (kills 5 10 q10_7_4.flatten) (parts m10_7_4.flatten l10_7_4.flatten q10_7_4.flatten)
checked f10_7_4 : e10_7_4

def e8_6_3 : Bool := Fast.both (kills 5 8 q8_6_3.flatten) (parts m8_6_3.flatten l8_6_3.flatten q8_6_3.flatten)
checked f8_6_3 : e8_6_3

def e9_6_2 : Bool := Fast.both (kills 5 9 q9_6_2.flatten) (parts m9_6_2.flatten l9_6_2.flatten q9_6_2.flatten)
checked f9_6_2 : e9_6_2

def b9_9_3_2_0 : Bool := Fast.all (Fast.refute 5 9) 8 2 m9_9_3 d9_9_3_2_0
checked k9_9_3_2_0 : b9_9_3_2_0
theorem c9_9_3_2_0 : ∀ e ∈ d9_9_3_2_0, e.Ok 5 8 2 m9_9_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_9_3_2_0

def b10_8_3_3_0 : Bool := Fast.all (Fast.refute 5 10) 9 3 m10_8_3 d10_8_3_3_0
checked k10_8_3_3_0 : b10_8_3_3_0
theorem c10_8_3_3_0 : ∀ e ∈ d10_8_3_3_0, e.Ok 5 9 3 m10_8_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_8_3_3_0

def b9_6_2_2_0 : Bool := Fast.all (Fast.refute 5 9) 8 2 m9_6_2 d9_6_2_2_0
checked k9_6_2_2_0 : b9_6_2_2_0
theorem c9_6_2_2_0 : ∀ e ∈ d9_6_2_2_0, e.Ok 5 8 2 m9_6_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_6_2_2_0

def b9_6_3_3_0 : Bool := Fast.all (Fast.refute 5 9) 8 3 m9_6_3 d9_6_3_3_0
checked k9_6_3_3_0 : b9_6_3_3_0
theorem c9_6_3_3_0 : ∀ e ∈ d9_6_3_3_0, e.Ok 5 8 3 m9_6_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_6_3_3_0

def a11_13_3_3 : Bool := Fast.names d11_13_3_3 l10_10_3.flatten
checked h11_13_3_3 : a11_13_3_3
theorem n11_13_3_3 : d11_13_3_3.map Entry.graph = l10_10_3.flatten := Fast.names_sound h11_13_3_3

def b10_7_4_2_0 : Bool := Fast.all (Fast.refute 5 10) 9 2 m10_7_4 d10_7_4_2_0
checked k10_7_4_2_0 : b10_7_4_2_0
theorem c10_7_4_2_0 : ∀ e ∈ d10_7_4_2_0, e.Ok 5 9 2 m10_7_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_7_4_2_0

def b7_5_2_2_0 : Bool := Fast.all (Fast.refute 5 7) 6 2 m7_5_2 d7_5_2_2_0
checked k7_5_2_2_0 : b7_5_2_2_0
theorem c7_5_2_2_0 : ∀ e ∈ d7_5_2_2_0, e.Ok 5 6 2 m7_5_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_5_2_2_0

def a9_8_2_2 : Bool := Fast.names d9_8_2_2 m8_6_2.flatten
checked h9_8_2_2 : a9_8_2_2
theorem n9_8_2_2 : d9_8_2_2.map Entry.graph = m8_6_2.flatten := Fast.names_sound h9_8_2_2

def a10_9_3_3 : Bool := Fast.names d10_9_3_3 l9_6_3.flatten
checked h10_9_3_3 : a10_9_3_3
theorem n10_9_3_3 : d10_9_3_3.map Entry.graph = l9_6_3.flatten := Fast.names_sound h10_9_3_3

def a12_16_5_4 : Bool := Fast.names d12_16_5_4 m11_12_4.flatten
checked h12_16_5_4 : a12_16_5_4
theorem n12_16_5_4 : d12_16_5_4.map Entry.graph = m11_12_4.flatten := Fast.names_sound h12_16_5_4

def a9_6_2_2 : Bool := Fast.names d9_6_2_2 m8_4_2.flatten
checked h9_6_2_2 : a9_6_2_2
theorem n9_6_2_2 : d9_6_2_2.map Entry.graph = m8_4_2.flatten := Fast.names_sound h9_6_2_2

def b8_3_3_2_0 : Bool := Fast.all (Fast.refute 5 8) 7 2 m8_3_3 d8_3_3_2_0
checked k8_3_3_2_0 : b8_3_3_2_0
theorem c8_3_3_2_0 : ∀ e ∈ d8_3_3_2_0, e.Ok 5 7 2 m8_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_3_3_2_0

def a10_8_4_2 : Bool := Fast.names d10_8_4_2 l9_6_2.flatten
checked h10_8_4_2 : a10_8_4_2
theorem n10_8_4_2 : d10_8_4_2.map Entry.graph = l9_6_2.flatten := Fast.names_sound h10_8_4_2

def a10_9_4_4 : Bool := Fast.names d10_9_4_4 m9_5_4.flatten
checked h10_9_4_4 : a10_9_4_4
theorem n10_9_4_4 : d10_9_4_4.map Entry.graph = m9_5_4.flatten := Fast.names_sound h10_9_4_4

def b7_3_2_2_0 : Bool := Fast.all (Fast.refute 5 7) 6 2 m7_3_2 d7_3_2_2_0
checked k7_3_2_2_0 : b7_3_2_2_0
theorem c7_3_2_2_0 : ∀ e ∈ d7_3_2_2_0, e.Ok 5 6 2 m7_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_2_2_0

def a7_3_2_1 : Bool := Fast.names d7_3_2_1 m6_2_1.flatten
checked h7_3_2_1 : a7_3_2_1
theorem n7_3_2_1 : d7_3_2_1.map Entry.graph = m6_2_1.flatten := Fast.names_sound h7_3_2_1

def a8_4_3_3 : Bool := Fast.names d8_4_3_3 m7_1_1.flatten
checked h8_4_3_3 : a8_4_3_3
theorem n8_4_3_3 : d8_4_3_3.map Entry.graph = m7_1_1.flatten := Fast.names_sound h8_4_3_3

def a4_1_1_1 : Bool := Fast.names d4_1_1_1 m3_0_0.flatten
checked h4_1_1_1 : a4_1_1_1
theorem n4_1_1_1 : d4_1_1_1.map Entry.graph = m3_0_0.flatten := Fast.names_sound h4_1_1_1

def a8_3_1_1 : Bool := Fast.names d8_3_1_1 m7_2_1.flatten
checked h8_3_1_1 : a8_3_1_1
theorem n8_3_1_1 : d8_3_1_1.map Entry.graph = m7_2_1.flatten := Fast.names_sound h8_3_1_1

def a10_6_5_2 : Bool := Fast.names d10_6_5_2 m9_4_2.flatten
checked h10_6_5_2 : a10_6_5_2
theorem n10_6_5_2 : d10_6_5_2.map Entry.graph = m9_4_2.flatten := Fast.names_sound h10_6_5_2

def b9_4_3_1_0 : Bool := Fast.all (Fast.refute 5 9) 8 1 m9_4_3 d9_4_3_1_0
checked k9_4_3_1_0 : b9_4_3_1_0
theorem c9_4_3_1_0 : ∀ e ∈ d9_4_3_1_0, e.Ok 5 8 1 m9_4_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_4_3_1_0

def b8_3_3_1_0 : Bool := Fast.all (Fast.refute 5 8) 7 1 m8_3_3 d8_3_3_1_0
checked k8_3_3_1_0 : b8_3_3_1_0
theorem c8_3_3_1_0 : ∀ e ∈ d8_3_3_1_0, e.Ok 5 7 1 m8_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_3_3_1_0

def b7_3_3_1_0 : Bool := Fast.all (Fast.refute 5 7) 6 1 m7_3_3 d7_3_3_1_0
checked k7_3_3_1_0 : b7_3_3_1_0
theorem c7_3_3_1_0 : ∀ e ∈ d7_3_3_1_0, e.Ok 5 6 1 m7_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_3_1_0


end ContactProofs.Enum.S5_14
