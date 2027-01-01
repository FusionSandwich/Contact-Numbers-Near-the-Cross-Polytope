/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S3_10Data

/-! The graph search in dimension 3, checked by the kernel. -/

namespace ContactProofs.Enum.S3_10

theorem t3_0_0 : Listed 3 3 0 0 m3_0_0.flatten := listed_zero (by decide +kernel)

checked k4_1_1_1 : b4_1_1_1
theorem c4_1_1_1 : ∀ e ∈ d4_1_1_1, e.Ok 3 3 1 m4_1_1.flatten :=
  Fast.all_sound (refute7_sound 4) k4_1_1_1
checked h4_1_1_1 : a4_1_1_1
theorem n4_1_1_1 : d4_1_1_1.map Entry.graph = m3_0_0.flatten := Fast.names_sound h4_1_1_1
theorem t4_1_1 : Listed 3 4 1 1 m4_1_1.flatten := by
  refine step (fun r => match r with
    | 1 => d4_1_1_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n4_1_1_1 ▸ t3_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c4_1_1_1

checked k5_3_2_2 : b5_3_2_2
theorem c5_3_2_2 : ∀ e ∈ d5_3_2_2, e.Ok 3 4 2 m5_3_2.flatten :=
  Fast.all_sound (refute7_sound 5) k5_3_2_2
checked h5_3_2_2 : a5_3_2_2
theorem n5_3_2_2 : d5_3_2_2.map Entry.graph = m4_1_1.flatten := Fast.names_sound h5_3_2_2
theorem t5_3_2 : Listed 3 5 3 2 m5_3_2.flatten := by
  refine step (fun r => match r with
    | 2 => d5_3_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n5_3_2_2 ▸ t4_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c5_3_2_2

theorem t4_0_0 : Listed 3 4 0 0 m4_0_0.flatten := listed_zero (by decide +kernel)

checked k5_2_2_1 : b5_2_2_1
theorem c5_2_2_1 : ∀ e ∈ d5_2_2_1, e.Ok 3 4 1 m5_2_2.flatten :=
  Fast.all_sound (refute7_sound 5) k5_2_2_1
checked h5_2_2_1 : a5_2_2_1
theorem n5_2_2_1 : d5_2_2_1.map Entry.graph = m4_1_1.flatten := Fast.names_sound h5_2_2_1
checked k5_2_2_2 : b5_2_2_2
theorem c5_2_2_2 : ∀ e ∈ d5_2_2_2, e.Ok 3 4 2 m5_2_2.flatten :=
  Fast.all_sound (refute7_sound 5) k5_2_2_2
checked h5_2_2_2 : a5_2_2_2
theorem n5_2_2_2 : d5_2_2_2.map Entry.graph = m4_0_0.flatten := Fast.names_sound h5_2_2_2
theorem t5_2_2 : Listed 3 5 2 2 m5_2_2.flatten := by
  refine step (fun r => match r with
    | 1 => d5_2_2_1 | 2 => d5_2_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n5_2_2_1 ▸ t4_1_1.widen (by decide)
    · exact n5_2_2_2 ▸ t4_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c5_2_2_1
    · exact c5_2_2_2

checked k6_5_3_2 : b6_5_3_2
theorem c6_5_3_2 : ∀ e ∈ d6_5_3_2, e.Ok 3 5 2 m6_5_3.flatten :=
  Fast.all_sound (refute7_sound 6) k6_5_3_2
checked h6_5_3_2 : a6_5_3_2
theorem n6_5_3_2 : d6_5_3_2.map Entry.graph = m5_3_2.flatten := Fast.names_sound h6_5_3_2
checked k6_5_3_3 : b6_5_3_3
theorem c6_5_3_3 : ∀ e ∈ d6_5_3_3, e.Ok 3 5 3 m6_5_3.flatten :=
  Fast.all_sound (refute7_sound 6) k6_5_3_3
checked h6_5_3_3 : a6_5_3_3
theorem n6_5_3_3 : d6_5_3_3.map Entry.graph = m5_2_2.flatten := Fast.names_sound h6_5_3_3
theorem t6_5_3 : Listed 3 6 5 3 m6_5_3.flatten := by
  refine step (fun r => match r with
    | 2 => d6_5_3_2 | 3 => d6_5_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n6_5_3_2 ▸ t5_3_2.widen (by decide)
    · exact n6_5_3_3 ▸ t5_2_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c6_5_3_2
    · exact c6_5_3_3

checked k7_8_3_3 : b7_8_3_3
theorem c7_8_3_3 : ∀ e ∈ d7_8_3_3, e.Ok 3 6 3 m7_8_3.flatten :=
  Fast.all_sound (refute7_sound 7) k7_8_3_3
checked h7_8_3_3 : a7_8_3_3
theorem n7_8_3_3 : d7_8_3_3.map Entry.graph = m6_5_3.flatten := Fast.names_sound h7_8_3_3
theorem t7_8_3 : Listed 3 7 8 3 m7_8_3.flatten := by
  refine step (fun r => match r with
    | 3 => d7_8_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n7_8_3_3 ▸ t6_5_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c7_8_3_3

checked k6_5_2_2 : b6_5_2_2
theorem c6_5_2_2 : ∀ e ∈ d6_5_2_2, e.Ok 3 5 2 m6_5_2.flatten :=
  Fast.all_sound (refute7_sound 6) k6_5_2_2
checked h6_5_2_2 : a6_5_2_2
theorem n6_5_2_2 : d6_5_2_2.map Entry.graph = m5_3_2.flatten := Fast.names_sound h6_5_2_2
theorem t6_5_2 : Listed 3 6 5 2 m6_5_2.flatten := by
  refine step (fun r => match r with
    | 2 => d6_5_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n6_5_2_2 ▸ t5_3_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c6_5_2_2

checked k5_1_1_1 : b5_1_1_1
theorem c5_1_1_1 : ∀ e ∈ d5_1_1_1, e.Ok 3 4 1 m5_1_1.flatten :=
  Fast.all_sound (refute7_sound 5) k5_1_1_1
checked h5_1_1_1 : a5_1_1_1
theorem n5_1_1_1 : d5_1_1_1.map Entry.graph = m4_0_0.flatten := Fast.names_sound h5_1_1_1
theorem t5_1_1 : Listed 3 5 1 1 m5_1_1.flatten := by
  refine step (fun r => match r with
    | 1 => d5_1_1_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n5_1_1_1 ▸ t4_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c5_1_1_1

checked k6_4_3_2 : b6_4_3_2
theorem c6_4_3_2 : ∀ e ∈ d6_4_3_2, e.Ok 3 5 2 m6_4_3.flatten :=
  Fast.all_sound (refute7_sound 6) k6_4_3_2
checked h6_4_3_2 : a6_4_3_2
theorem n6_4_3_2 : d6_4_3_2.map Entry.graph = m5_2_2.flatten := Fast.names_sound h6_4_3_2
checked k6_4_3_3 : b6_4_3_3
theorem c6_4_3_3 : ∀ e ∈ d6_4_3_3, e.Ok 3 5 3 m6_4_3.flatten :=
  Fast.all_sound (refute7_sound 6) k6_4_3_3
checked h6_4_3_3 : a6_4_3_3
theorem n6_4_3_3 : d6_4_3_3.map Entry.graph = m5_1_1.flatten := Fast.names_sound h6_4_3_3
theorem t6_4_3 : Listed 3 6 4 3 m6_4_3.flatten := by
  refine step (fun r => match r with
    | 2 => d6_4_3_2 | 3 => d6_4_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n6_4_3_2 ▸ t5_2_2.widen (by decide)
    · exact n6_4_3_3 ▸ t5_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c6_4_3_2
    · exact c6_4_3_3

checked k5_2_1_1 : b5_2_1_1
theorem c5_2_1_1 : ∀ e ∈ d5_2_1_1, e.Ok 3 4 1 m5_2_1.flatten :=
  Fast.all_sound (refute7_sound 5) k5_2_1_1
checked h5_2_1_1 : a5_2_1_1
theorem n5_2_1_1 : d5_2_1_1.map Entry.graph = m4_1_1.flatten := Fast.names_sound h5_2_1_1
theorem t5_2_1 : Listed 3 5 2 1 m5_2_1.flatten := by
  refine step (fun r => match r with
    | 1 => d5_2_1_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n5_2_1_1 ▸ t4_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c5_2_1_1

checked k6_3_3_1 : b6_3_3_1
theorem c6_3_3_1 : ∀ e ∈ d6_3_3_1, e.Ok 3 5 1 m6_3_3.flatten :=
  Fast.all_sound (refute7_sound 6) k6_3_3_1
checked h6_3_3_1 : a6_3_3_1
theorem n6_3_3_1 : d6_3_3_1.map Entry.graph = m5_2_1.flatten := Fast.names_sound h6_3_3_1
checked k6_3_3_2 : b6_3_3_2
theorem c6_3_3_2 : ∀ e ∈ d6_3_3_2, e.Ok 3 5 2 m6_3_3.flatten :=
  Fast.all_sound (refute7_sound 6) k6_3_3_2
checked h6_3_3_2 : a6_3_3_2
theorem n6_3_3_2 : d6_3_3_2.map Entry.graph = m5_1_1.flatten := Fast.names_sound h6_3_3_2
theorem t6_3_3 : Listed 3 6 3 3 m6_3_3.flatten := by
  refine step (fun r => match r with
    | 1 => d6_3_3_1 | 2 => d6_3_3_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n6_3_3_1 ▸ t5_2_1.widen (by decide)
    · exact n6_3_3_2 ▸ t5_1_1.widen (by decide)
    · exact low3_5 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c6_3_3_1
    · exact c6_3_3_2
    · simp

checked k7_7_4_2 : b7_7_4_2
theorem c7_7_4_2 : ∀ e ∈ d7_7_4_2, e.Ok 3 6 2 m7_7_4.flatten :=
  Fast.all_sound (refute7_sound 7) k7_7_4_2
checked h7_7_4_2 : a7_7_4_2
theorem n7_7_4_2 : d7_7_4_2.map Entry.graph = m6_5_2.flatten := Fast.names_sound h7_7_4_2
checked k7_7_4_3 : b7_7_4_3
theorem c7_7_4_3 : ∀ e ∈ d7_7_4_3, e.Ok 3 6 3 m7_7_4.flatten :=
  Fast.all_sound (refute7_sound 7) k7_7_4_3
checked h7_7_4_3 : a7_7_4_3
theorem n7_7_4_3 : d7_7_4_3.map Entry.graph = m6_4_3.flatten := Fast.names_sound h7_7_4_3
checked k7_7_4_4 : b7_7_4_4
theorem c7_7_4_4 : ∀ e ∈ d7_7_4_4, e.Ok 3 6 4 m7_7_4.flatten :=
  Fast.all_sound (refute7_sound 7) k7_7_4_4
checked h7_7_4_4 : a7_7_4_4
theorem n7_7_4_4 : d7_7_4_4.map Entry.graph = m6_3_3.flatten := Fast.names_sound h7_7_4_4
theorem t7_7_4 : Listed 3 7 7 4 m7_7_4.flatten := by
  refine step (fun r => match r with
    | 2 => d7_7_4_2 | 3 => d7_7_4_3 | 4 => d7_7_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n7_7_4_2 ▸ t6_5_2.widen (by decide)
    · exact n7_7_4_3 ▸ t6_4_3.widen (by decide)
    · exact n7_7_4_4 ▸ t6_3_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c7_7_4_2
    · exact c7_7_4_3
    · exact c7_7_4_4

checked k8_11_4_3 : b8_11_4_3
theorem c8_11_4_3 : ∀ e ∈ d8_11_4_3, e.Ok 3 7 3 m8_11_4.flatten :=
  Fast.all_sound (refute7_sound 8) k8_11_4_3
checked h8_11_4_3 : a8_11_4_3
theorem n8_11_4_3 : d8_11_4_3.map Entry.graph = m7_8_3.flatten := Fast.names_sound h8_11_4_3
checked k8_11_4_4 : b8_11_4_4
theorem c8_11_4_4 : ∀ e ∈ d8_11_4_4, e.Ok 3 7 4 m8_11_4.flatten :=
  Fast.all_sound (refute7_sound 8) k8_11_4_4
checked h8_11_4_4 : a8_11_4_4
theorem n8_11_4_4 : d8_11_4_4.map Entry.graph = m7_7_4.flatten := Fast.names_sound h8_11_4_4
theorem t8_11_4 : Listed 3 8 11 4 m8_11_4.flatten := by
  refine step (fun r => match r with
    | 3 => d8_11_4_3 | 4 => d8_11_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n8_11_4_3 ▸ t7_8_3.widen (by decide)
    · exact n8_11_4_4 ▸ t7_7_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c8_11_4_3
    · exact c8_11_4_4

checked k9_15_4_4 : b9_15_4_4
theorem c9_15_4_4 : ∀ e ∈ d9_15_4_4, e.Ok 3 8 4 m9_15_4.flatten :=
  Fast.all_sound (refute7_sound 9) k9_15_4_4
checked h9_15_4_4 : a9_15_4_4
theorem n9_15_4_4 : d9_15_4_4.map Entry.graph = m8_11_4.flatten := Fast.names_sound h9_15_4_4
theorem t9_15_4 : Listed 3 9 15 4 m9_15_4.flatten := by
  refine step (fun r => match r with
    | 4 => d9_15_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n9_15_4_4 ▸ t8_11_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c9_15_4_4

checked k10_19_9_4 : b10_19_9_4
theorem c10_19_9_4 : ∀ e ∈ d10_19_9_4, e.Ok 3 9 4 m10_19_9.flatten :=
  Fast.all_sound (refute7_sound 10) k10_19_9_4
checked h10_19_9_4 : a10_19_9_4
theorem n10_19_9_4 : d10_19_9_4.map Entry.graph = m9_15_4.flatten := Fast.names_sound h10_19_9_4
theorem t10_19_9 : Listed 3 10 19 9 m10_19_9.flatten := by
  refine step (fun r => match r with
    | 4 => d10_19_9_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n10_19_9_4 ▸ t9_15_4.widen (by decide)
    · exact low3_9 (by decide)
    · exact low3_9 (by decide)
    · exact low3_9 (by decide)
    · exact low3_9 (by decide)
    · exact low3_9 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c10_19_9_4
    · simp
    · simp
    · simp
    · simp
    · simp

end ContactProofs.Enum.S3_10
