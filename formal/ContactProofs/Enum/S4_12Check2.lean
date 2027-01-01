/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S4_12Data

/-! The graph search in dimension 4, checked by the kernel, part 2. -/

noncomputable section
namespace ContactProofs.Enum.S4_12

def e10_15_4 : Bool := kills4 10 q10_15_4.flatten && parts4 m10_15_4.flatten l10_15_4.flatten q10_15_4.flatten
checked f10_15_4 : e10_15_4

def b10_15_4_4_10 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_10
checked k10_15_4_4_10 : b10_15_4_4_10
theorem c10_15_4_4_10 : ∀ e ∈ d10_15_4_4_10, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_10

def b10_15_4_4_13 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_13
checked k10_15_4_4_13 : b10_15_4_4_13
theorem c10_15_4_4_13 : ∀ e ∈ d10_15_4_4_13, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_13

def b10_15_4_4_16 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_16
checked k10_15_4_4_16 : b10_15_4_4_16
theorem c10_15_4_4_16 : ∀ e ∈ d10_15_4_4_16, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_16

def b10_15_4_4_19 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_19
checked k10_15_4_4_19 : b10_15_4_4_19
theorem c10_15_4_4_19 : ∀ e ∈ d10_15_4_4_19, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_19

def b10_15_4_4_22 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_22
checked k10_15_4_4_22 : b10_15_4_4_22
theorem c10_15_4_4_22 : ∀ e ∈ d10_15_4_4_22, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_22

def b10_15_4_4_25 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_25
checked k10_15_4_4_25 : b10_15_4_4_25
theorem c10_15_4_4_25 : ∀ e ∈ d10_15_4_4_25, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_25

def b12_23_11_5_1 : Bool := Fast.all (Fast.refute 4 12) 11 5 m12_23_11 d12_23_11_5_1
checked k12_23_11_5_1 : b12_23_11_5_1
theorem c12_23_11_5_1 : ∀ e ∈ d12_23_11_5_1, e.Ok 4 11 5 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_5_1

def b12_23_11_4_0 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_0
checked k12_23_11_4_0 : b12_23_11_4_0
theorem c12_23_11_4_0 : ∀ e ∈ d12_23_11_4_0, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_0

def b12_23_11_4_3 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_3
checked k12_23_11_4_3 : b12_23_11_4_3
theorem c12_23_11_4_3 : ∀ e ∈ d12_23_11_4_3, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_3

def b12_23_11_4_6 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_6
checked k12_23_11_4_6 : b12_23_11_4_6
theorem c12_23_11_4_6 : ∀ e ∈ d12_23_11_4_6, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_6

def b12_23_11_4_9 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_9
checked k12_23_11_4_9 : b12_23_11_4_9
theorem c12_23_11_4_9 : ∀ e ∈ d12_23_11_4_9, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_9

def b12_23_11_4_12 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_12
checked k12_23_11_4_12 : b12_23_11_4_12
theorem c12_23_11_4_12 : ∀ e ∈ d12_23_11_4_12, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_12

def b12_23_11_4_15 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_15
checked k12_23_11_4_15 : b12_23_11_4_15
theorem c12_23_11_4_15 : ∀ e ∈ d12_23_11_4_15, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_15

def b12_23_11_4_18 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_18
checked k12_23_11_4_18 : b12_23_11_4_18
theorem c12_23_11_4_18 : ∀ e ∈ d12_23_11_4_18, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_18

def b12_23_11_4_21 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_21
checked k12_23_11_4_21 : b12_23_11_4_21
theorem c12_23_11_4_21 : ∀ e ∈ d12_23_11_4_21, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_21

def e8_7_3 : Bool := kills4 8 q8_7_3.flatten && parts4 m8_7_3.flatten l8_7_3.flatten q8_7_3.flatten
checked f8_7_3 : e8_7_3

def b10_14_4_3_2 : Bool := Fast.all (Fast.refute 4 10) 9 3 m10_14_4 d10_14_4_3_2
checked k10_14_4_3_2 : b10_14_4_3_2
theorem c10_14_4_3_2 : ∀ e ∈ d10_14_4_3_2, e.Ok 4 9 3 m10_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_14_4_3_2

def b9_12_3_3_2 : Bool := Fast.all (Fast.refute 4 9) 8 3 m9_12_3 d9_12_3_3_2
checked k9_12_3_3_2 : b9_12_3_3_2
theorem c9_12_3_3_2 : ∀ e ∈ d9_12_3_3_2, e.Ok 4 8 3 m9_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_12_3_3_2

def a10_15_4_4 : Bool := Fast.names d10_15_4_4 l9_11_4.flatten
checked h10_15_4_4 : a10_15_4_4
theorem n10_15_4_4 : d10_15_4_4.map Entry.graph = l9_11_4.flatten := Fast.names_sound h10_15_4_4

def e8_6_3 : Bool := kills4 8 q8_6_3.flatten && parts4 m8_6_3.flatten l8_6_3.flatten q8_6_3.flatten
checked f8_6_3 : e8_6_3

def b10_15_4_4_27 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_27
checked k10_15_4_4_27 : b10_15_4_4_27
theorem c10_15_4_4_27 : ∀ e ∈ d10_15_4_4_27, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_27

def b11_18_4_4_9 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_4 d11_18_4_4_9
checked k11_18_4_4_9 : b11_18_4_4_9
theorem c11_18_4_4_9 : ∀ e ∈ d11_18_4_4_9, e.Ok 4 10 4 m11_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_4_4_9

def b10_13_5_4_0 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_13_5 d10_13_5_4_0
checked k10_13_5_4_0 : b10_13_5_4_0
theorem c10_13_5_4_0 : ∀ e ∈ d10_13_5_4_0, e.Ok 4 9 4 m10_13_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_13_5_4_0

def e8_7_2 : Bool := kills4 8 q8_7_2.flatten && parts4 m8_7_2.flatten l8_7_2.flatten q8_7_2.flatten
checked f8_7_2 : e8_7_2

def e8_5_3 : Bool := kills4 8 q8_5_3.flatten && parts4 m8_5_3.flatten l8_5_3.flatten q8_5_3.flatten
checked f8_5_3 : e8_5_3

def b12_23_11_5_4 : Bool := Fast.all (Fast.refute 4 12) 11 5 m12_23_11 d12_23_11_5_4
checked k12_23_11_5_4 : b12_23_11_5_4
theorem c12_23_11_5_4 : ∀ e ∈ d12_23_11_5_4, e.Ok 4 11 5 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_5_4

def b8_7_3_3_0 : Bool := Fast.all (Fast.refute 4 8) 7 3 m8_7_3 d8_7_3_3_0
checked k8_7_3_3_0 : b8_7_3_3_0
theorem c8_7_3_3_0 : ∀ e ∈ d8_7_3_3_0, e.Ok 4 7 3 m8_7_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_7_3_3_0

def a11_18_5_4 : Bool := Fast.names d11_18_5_4 l10_14_4.flatten
checked h11_18_5_4 : a11_18_5_4
theorem n11_18_5_4 : d11_18_5_4.map Entry.graph = l10_14_4.flatten := Fast.names_sound h11_18_5_4

def a9_11_4_3 : Bool := Fast.names d9_11_4_3 l8_8_3.flatten
checked h9_11_4_3 : a9_11_4_3
theorem n9_11_4_3 : d9_11_4_3.map Entry.graph = l8_8_3.flatten := Fast.names_sound h9_11_4_3

def b8_7_3_2_0 : Bool := Fast.all (Fast.refute 4 8) 7 2 m8_7_3 d8_7_3_2_0
checked k8_7_3_2_0 : b8_7_3_2_0
theorem c8_7_3_2_0 : ∀ e ∈ d8_7_3_2_0, e.Ok 4 7 2 m8_7_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_7_3_2_0

def b8_7_4_2_0 : Bool := Fast.all (Fast.refute 4 8) 7 2 m8_7_4 d8_7_4_2_0
checked k8_7_4_2_0 : b8_7_4_2_0
theorem c8_7_4_2_0 : ∀ e ∈ d8_7_4_2_0, e.Ok 4 7 2 m8_7_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_7_4_2_0

def b8_8_3_2_0 : Bool := Fast.all (Fast.refute 4 8) 7 2 m8_8_3 d8_8_3_2_0
checked k8_8_3_2_0 : b8_8_3_2_0
theorem c8_8_3_2_0 : ∀ e ∈ d8_8_3_2_0, e.Ok 4 7 2 m8_8_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_8_3_2_0

def a8_9_3_3 : Bool := Fast.names d8_9_3_3 l7_6_3.flatten
checked h8_9_3_3 : a8_9_3_3
theorem n8_9_3_3 : d8_9_3_3.map Entry.graph = l7_6_3.flatten := Fast.names_sound h8_9_3_3

def b9_9_4_2_0 : Bool := Fast.all (Fast.refute 4 9) 8 2 m9_9_4 d9_9_4_2_0
checked k9_9_4_2_0 : b9_9_4_2_0
theorem c9_9_4_2_0 : ∀ e ∈ d9_9_4_2_0, e.Ok 4 8 2 m9_9_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_9_4_2_0

def a9_10_3_3 : Bool := Fast.names d9_10_3_3 l8_7_3.flatten
checked h9_10_3_3 : a9_10_3_3
theorem n9_10_3_3 : d9_10_3_3.map Entry.graph = l8_7_3.flatten := Fast.names_sound h9_10_3_3

def b8_7_4_4_0 : Bool := Fast.all (Fast.refute 4 8) 7 4 m8_7_4 d8_7_4_4_0
checked k8_7_4_4_0 : b8_7_4_4_0
theorem c8_7_4_4_0 : ∀ e ∈ d8_7_4_4_0, e.Ok 4 7 4 m8_7_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_7_4_4_0

def a10_13_5_3 : Bool := Fast.names d10_13_5_3 l9_10_3.flatten
checked h10_13_5_3 : a10_13_5_3
theorem n10_13_5_3 : d10_13_5_3.map Entry.graph = l9_10_3.flatten := Fast.names_sound h10_13_5_3

def b7_5_2_2_0 : Bool := Fast.all (Fast.refute 4 7) 6 2 m7_5_2 d7_5_2_2_0
checked k7_5_2_2_0 : b7_5_2_2_0
theorem c7_5_2_2_0 : ∀ e ∈ d7_5_2_2_0, e.Ok 4 6 2 m7_5_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_5_2_2_0

def b8_5_4_2_0 : Bool := Fast.all (Fast.refute 4 8) 7 2 m8_5_4 d8_5_4_2_0
checked k8_5_4_2_0 : b8_5_4_2_0
theorem c8_5_4_2_0 : ∀ e ∈ d8_5_4_2_0, e.Ok 4 7 2 m8_5_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_5_4_2_0

def b7_5_3_3_0 : Bool := Fast.all (Fast.refute 4 7) 6 3 m7_5_3 d7_5_3_3_0
checked k7_5_3_3_0 : b7_5_3_3_0
theorem c7_5_3_3_0 : ∀ e ∈ d7_5_3_3_0, e.Ok 4 6 3 m7_5_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_5_3_3_0

def b7_4_3_2_0 : Bool := Fast.all (Fast.refute 4 7) 6 2 m7_4_3 d7_4_3_2_0
checked k7_4_3_2_0 : b7_4_3_2_0
theorem c7_4_3_2_0 : ∀ e ∈ d7_4_3_2_0, e.Ok 4 6 2 m7_4_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_4_3_2_0

def a8_7_3_3 : Bool := Fast.names d8_7_3_3 m7_4_3.flatten
checked h8_7_3_3 : a8_7_3_3
theorem n8_7_3_3 : d8_7_3_3.map Entry.graph = m7_4_3.flatten := Fast.names_sound h8_7_3_3

def a8_7_2_2 : Bool := Fast.names d8_7_2_2 m7_5_2.flatten
checked h8_7_2_2 : a8_7_2_2
theorem n8_7_2_2 : d8_7_2_2.map Entry.graph = m7_5_2.flatten := Fast.names_sound h8_7_2_2

def a7_6_3_3 : Bool := Fast.names d7_6_3_3 m6_3_3.flatten
checked h7_6_3_3 : a7_6_3_3
theorem n7_6_3_3 : d7_6_3_3.map Entry.graph = m6_3_3.flatten := Fast.names_sound h7_6_3_3

def a8_6_4_2 : Bool := Fast.names d8_6_4_2 m7_4_2.flatten
checked h8_6_4_2 : a8_6_4_2
theorem n8_6_4_2 : d8_6_4_2.map Entry.graph = m7_4_2.flatten := Fast.names_sound h8_6_4_2

def a10_13_5_4 : Bool := Fast.names d10_13_5_4 l9_9_4.flatten
checked h10_13_5_4 : a10_13_5_4
theorem n10_13_5_4 : d10_13_5_4.map Entry.graph = l9_9_4.flatten := Fast.names_sound h10_13_5_4

def a12_22_11_4 : Bool := Fast.names d12_22_11_4 l11_18_4.flatten
checked h12_22_11_4 : a12_22_11_4
theorem n12_22_11_4 : d12_22_11_4.map Entry.graph = l11_18_4.flatten := Fast.names_sound h12_22_11_4

def a7_5_3_3 : Bool := Fast.names d7_5_3_3 m6_2_2.flatten
checked h7_5_3_3 : a7_5_3_3
theorem n7_5_3_3 : d7_5_3_3.map Entry.graph = m6_2_2.flatten := Fast.names_sound h7_5_3_3

def a7_4_2_2 : Bool := Fast.names d7_4_2_2 m6_2_2.flatten
checked h7_4_2_2 : a7_4_2_2
theorem n7_4_2_2 : d7_4_2_2.map Entry.graph = m6_2_2.flatten := Fast.names_sound h7_4_2_2

def a8_6_3_3 : Bool := Fast.names d8_6_3_3 m7_3_3.flatten
checked h8_6_3_3 : a8_6_3_3
theorem n8_6_3_3 : d8_6_3_3.map Entry.graph = m7_3_3.flatten := Fast.names_sound h8_6_3_3

def a9_8_5_2 : Bool := Fast.names d9_8_5_2 l8_6_2.flatten
checked h9_8_5_2 : a9_8_5_2
theorem n9_8_5_2 : d9_8_5_2.map Entry.graph = l8_6_2.flatten := Fast.names_sound h9_8_5_2

def a4_1_1_1 : Bool := Fast.names d4_1_1_1 m3_0_0.flatten
checked h4_1_1_1 : a4_1_1_1
theorem n4_1_1_1 : d4_1_1_1.map Entry.graph = m3_0_0.flatten := Fast.names_sound h4_1_1_1

def a5_2_2_2 : Bool := Fast.names d5_2_2_2 m4_0_0.flatten
checked h5_2_2_2 : a5_2_2_2
theorem n5_2_2_2 : d5_2_2_2.map Entry.graph = m4_0_0.flatten := Fast.names_sound h5_2_2_2

def a6_3_2_1 : Bool := Fast.names d6_3_2_1 m5_2_1.flatten
checked h6_3_2_1 : a6_3_2_1
theorem n6_3_2_1 : d6_3_2_1.map Entry.graph = m5_2_1.flatten := Fast.names_sound h6_3_2_1

def a6_2_2_2 : Bool := Fast.names d6_2_2_2 m5_0_0.flatten
checked h6_2_2_2 : a6_2_2_2
theorem n6_2_2_2 : d6_2_2_2.map Entry.graph = m5_0_0.flatten := Fast.names_sound h6_2_2_2

def a6_2_1_1 : Bool := Fast.names d6_2_1_1 m5_1_1.flatten
checked h6_2_1_1 : a6_2_1_1
theorem n6_2_1_1 : d6_2_1_1.map Entry.graph = m5_1_1.flatten := Fast.names_sound h6_2_1_1

def a6_3_3_1 : Bool := Fast.names d6_3_3_1 m5_2_1.flatten
checked h6_3_3_1 : a6_3_3_1
theorem n6_3_3_1 : d6_3_3_1.map Entry.graph = m5_2_1.flatten := Fast.names_sound h6_3_3_1

def a7_3_2_1 : Bool := Fast.names d7_3_2_1 m6_2_1.flatten
checked h7_3_2_1 : a7_3_2_1
theorem n7_3_2_1 : d7_3_2_1.map Entry.graph = m6_2_1.flatten := Fast.names_sound h7_3_2_1

def a8_4_4_1 : Bool := Fast.names d8_4_4_1 m7_3_1.flatten
checked h8_4_4_1 : a8_4_4_1
theorem n8_4_4_1 : d8_4_4_1.map Entry.graph = m7_3_1.flatten := Fast.names_sound h8_4_4_1

def b6_3_2_2_0 : Bool := Fast.all (Fast.refute 4 6) 5 2 m6_3_2 d6_3_2_2_0
checked k6_3_2_2_0 : b6_3_2_2_0
theorem c6_3_2_2_0 : ∀ e ∈ d6_3_2_2_0, e.Ok 4 5 2 m6_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_3_2_2_0

def b6_3_3_3_0 : Bool := Fast.all (Fast.refute 4 6) 5 3 m6_3_3 d6_3_3_3_0
checked k6_3_3_3_0 : b6_3_3_3_0
theorem c6_3_3_3_0 : ∀ e ∈ d6_3_3_3_0, e.Ok 4 5 3 m6_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_3_3_3_0

def b8_4_4_1_0 : Bool := Fast.all (Fast.refute 4 8) 7 1 m8_4_4 d8_4_4_1_0
checked k8_4_4_1_0 : b8_4_4_1_0
theorem c8_4_4_1_0 : ∀ e ∈ d8_4_4_1_0, e.Ok 4 7 1 m8_4_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_4_4_1_0

def b7_3_1_1_0 : Bool := Fast.all (Fast.refute 4 7) 6 1 m7_3_1 d7_3_1_1_0
checked k7_3_1_1_0 : b7_3_1_1_0
theorem c7_3_1_1_0 : ∀ e ∈ d7_3_1_1_0, e.Ok 4 6 1 m7_3_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_1_1_0

def b6_2_1_1_0 : Bool := Fast.all (Fast.refute 4 6) 5 1 m6_2_1 d6_2_1_1_0
checked k6_2_1_1_0 : b6_2_1_1_0
theorem c6_2_1_1_0 : ∀ e ∈ d6_2_1_1_0, e.Ok 4 5 1 m6_2_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_2_1_1_0

def b5_2_1_1_0 : Bool := Fast.all (Fast.refute 4 5) 4 1 m5_2_1 d5_2_1_1_0
checked k5_2_1_1_0 : b5_2_1_1_0
theorem c5_2_1_1_0 : ∀ e ∈ d5_2_1_1_0, e.Ok 4 4 1 m5_2_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 5) k5_2_1_1_0

def b4_1_1_1_0 : Bool := Fast.all (Fast.refute 4 4) 3 1 m4_1_1 d4_1_1_1_0
checked k4_1_1_1_0 : b4_1_1_1_0
theorem c4_1_1_1_0 : ∀ e ∈ d4_1_1_1_0, e.Ok 4 3 1 m4_1_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 4) k4_1_1_1_0


end ContactProofs.Enum.S4_12
