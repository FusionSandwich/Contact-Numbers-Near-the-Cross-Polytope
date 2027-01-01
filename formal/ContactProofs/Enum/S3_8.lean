/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S3_8Data

/-! The graph search in dimension 3, checked by the kernel. -/

namespace ContactProofs.Enum.S3_8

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

checked k6_4_2_2 : b6_4_2_2
theorem c6_4_2_2 : ∀ e ∈ d6_4_2_2, e.Ok 3 5 2 m6_4_2.flatten :=
  Fast.all_sound (refute7_sound 6) k6_4_2_2
checked h6_4_2_2 : a6_4_2_2
theorem n6_4_2_2 : d6_4_2_2.map Entry.graph = m5_2_2.flatten := Fast.names_sound h6_4_2_2
theorem t6_4_2 : Listed 3 6 4 2 m6_4_2.flatten := by
  refine step (fun r => match r with
    | 2 => d6_4_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n6_4_2_2 ▸ t5_2_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c6_4_2_2

checked k7_6_2_2 : b7_6_2_2
theorem c7_6_2_2 : ∀ e ∈ d7_6_2_2, e.Ok 3 6 2 m7_6_2.flatten :=
  Fast.all_sound (refute7_sound 7) k7_6_2_2
checked h7_6_2_2 : a7_6_2_2
theorem n7_6_2_2 : d7_6_2_2.map Entry.graph = m6_4_2.flatten := Fast.names_sound h7_6_2_2
theorem t7_6_2 : Listed 3 7 6 2 m7_6_2.flatten := by
  refine step (fun r => match r with
    | 2 => d7_6_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n7_6_2_2 ▸ t6_4_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c7_6_2_2

checked k8_8_7_2 : b8_8_7_2
theorem c8_8_7_2 : ∀ e ∈ d8_8_7_2, e.Ok 3 7 2 m8_8_7.flatten :=
  Fast.all_sound (refute7_sound 8) k8_8_7_2
checked h8_8_7_2 : a8_8_7_2
theorem n8_8_7_2 : d8_8_7_2.map Entry.graph = m7_6_2.flatten := Fast.names_sound h8_8_7_2
theorem t8_8_7 : Listed 3 8 8 7 m8_8_7.flatten := by
  refine step (fun r => match r with
    | 2 => d8_8_7_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_8_7_2 ▸ t7_6_2.widen (by decide)
    · exact low3_7 (by decide)
    · exact low3_7 (by decide)
    · exact low3_7 (by decide)
    · exact low3_7 (by decide)
    · exact low3_7 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_8_7_2
    · simp
    · simp
    · simp
    · simp
    · simp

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

checked k7_6_3_2 : b7_6_3_2
theorem c7_6_3_2 : ∀ e ∈ d7_6_3_2, e.Ok 3 6 2 m7_6_3.flatten :=
  Fast.all_sound (refute7_sound 7) k7_6_3_2
checked h7_6_3_2 : a7_6_3_2
theorem n7_6_3_2 : d7_6_3_2.map Entry.graph = m6_4_2.flatten := Fast.names_sound h7_6_3_2
checked k7_6_3_3 : b7_6_3_3
theorem c7_6_3_3 : ∀ e ∈ d7_6_3_3, e.Ok 3 6 3 m7_6_3.flatten :=
  Fast.all_sound (refute7_sound 7) k7_6_3_3
checked h7_6_3_3 : a7_6_3_3
theorem n7_6_3_3 : d7_6_3_3.map Entry.graph = m6_3_3.flatten := Fast.names_sound h7_6_3_3
theorem t7_6_3 : Listed 3 7 6 3 m7_6_3.flatten := by
  refine step (fun r => match r with
    | 2 => d7_6_3_2 | 3 => d7_6_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n7_6_3_2 ▸ t6_4_2.widen (by decide)
    · exact n7_6_3_3 ▸ t6_3_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c7_6_3_2
    · exact c7_6_3_3

checked k8_9_7_3 : b8_9_7_3
theorem c8_9_7_3 : ∀ e ∈ d8_9_7_3, e.Ok 3 7 3 m8_9_7.flatten :=
  Fast.all_sound (refute7_sound 8) k8_9_7_3
checked h8_9_7_3 : a8_9_7_3
theorem n8_9_7_3 : d8_9_7_3.map Entry.graph = m7_6_3.flatten := Fast.names_sound h8_9_7_3
theorem t8_9_7 : Listed 3 8 9 7 m8_9_7.flatten := by
  refine step (fun r => match r with
    | 3 => d8_9_7_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n8_9_7_3 ▸ t7_6_3.widen (by decide)
    · exact low3_7 (by decide)
    · exact low3_7 (by decide)
    · exact low3_7 (by decide)
    · exact low3_7 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c8_9_7_3
    · simp
    · simp
    · simp
    · simp

end ContactProofs.Enum.S3_8
