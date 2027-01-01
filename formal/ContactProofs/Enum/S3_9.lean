/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S3_9Data

/-! The graph search in dimension 3, checked by the kernel. -/

namespace ContactProofs.Enum.S3_9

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

checked k7_7_3_2 : b7_7_3_2
theorem c7_7_3_2 : ∀ e ∈ d7_7_3_2, e.Ok 3 6 2 m7_7_3.flatten :=
  Fast.all_sound (refute7_sound 7) k7_7_3_2
checked h7_7_3_2 : a7_7_3_2
theorem n7_7_3_2 : d7_7_3_2.map Entry.graph = m6_5_2.flatten := Fast.names_sound h7_7_3_2
checked k7_7_3_3 : b7_7_3_3
theorem c7_7_3_3 : ∀ e ∈ d7_7_3_3, e.Ok 3 6 3 m7_7_3.flatten :=
  Fast.all_sound (refute7_sound 7) k7_7_3_3
checked h7_7_3_3 : a7_7_3_3
theorem n7_7_3_3 : d7_7_3_3.map Entry.graph = m6_4_3.flatten := Fast.names_sound h7_7_3_3
theorem t7_7_3 : Listed 3 7 7 3 m7_7_3.flatten := by
  refine step (fun r => match r with
    | 2 => d7_7_3_2 | 3 => d7_7_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n7_7_3_2 ▸ t6_5_2.widen (by decide)
    · exact n7_7_3_3 ▸ t6_4_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c7_7_3_2
    · exact c7_7_3_3

checked k8_10_3_3 : b8_10_3_3
theorem c8_10_3_3 : ∀ e ∈ d8_10_3_3, e.Ok 3 7 3 m8_10_3.flatten :=
  Fast.all_sound (refute7_sound 8) k8_10_3_3
checked h8_10_3_3 : a8_10_3_3
theorem n8_10_3_3 : d8_10_3_3.map Entry.graph = m7_7_3.flatten := Fast.names_sound h8_10_3_3
theorem t8_10_3 : Listed 3 8 10 3 m8_10_3.flatten := by
  refine step (fun r => match r with
    | 3 => d8_10_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n8_10_3_3 ▸ t7_7_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c8_10_3_3

checked k9_13_8_3 : b9_13_8_3
theorem c9_13_8_3 : ∀ e ∈ d9_13_8_3, e.Ok 3 8 3 m9_13_8.flatten :=
  Fast.all_sound (refute7_sound 9) k9_13_8_3
checked h9_13_8_3 : a9_13_8_3
theorem n9_13_8_3 : d9_13_8_3.map Entry.graph = m8_10_3.flatten := Fast.names_sound h9_13_8_3
theorem t9_13_8 : Listed 3 9 13 8 m9_13_8.flatten := by
  refine step (fun r => match r with
    | 3 => d9_13_8_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n9_13_8_3 ▸ t8_10_3.widen (by decide)
    · exact low3_8 (by decide)
    · exact low3_8 (by decide)
    · exact low3_8 (by decide)
    · exact low3_8 (by decide)
    · exact low3_8 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c9_13_8_3
    · simp
    · simp
    · simp
    · simp
    · simp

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

checked k7_6_4_2 : b7_6_4_2
theorem c7_6_4_2 : ∀ e ∈ d7_6_4_2, e.Ok 3 6 2 m7_6_4.flatten :=
  Fast.all_sound (refute7_sound 7) k7_6_4_2
checked h7_6_4_2 : a7_6_4_2
theorem n7_6_4_2 : d7_6_4_2.map Entry.graph = m6_4_2.flatten := Fast.names_sound h7_6_4_2
checked k7_6_4_3 : b7_6_4_3
theorem c7_6_4_3 : ∀ e ∈ d7_6_4_3, e.Ok 3 6 3 m7_6_4.flatten :=
  Fast.all_sound (refute7_sound 7) k7_6_4_3
checked h7_6_4_3 : a7_6_4_3
theorem n7_6_4_3 : d7_6_4_3.map Entry.graph = m6_3_3.flatten := Fast.names_sound h7_6_4_3
theorem t7_6_4 : Listed 3 7 6 4 m7_6_4.flatten := by
  refine step (fun r => match r with
    | 2 => d7_6_4_2 | 3 => d7_6_4_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n7_6_4_2 ▸ t6_4_2.widen (by decide)
    · exact n7_6_4_3 ▸ t6_3_3.widen (by decide)
    · exact low3_6 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c7_6_4_2
    · exact c7_6_4_3
    · simp

checked k8_10_4_3 : b8_10_4_3
theorem c8_10_4_3 : ∀ e ∈ d8_10_4_3, e.Ok 3 7 3 m8_10_4.flatten :=
  Fast.all_sound (refute7_sound 8) k8_10_4_3
checked h8_10_4_3 : a8_10_4_3
theorem n8_10_4_3 : d8_10_4_3.map Entry.graph = m7_7_3.flatten := Fast.names_sound h8_10_4_3
checked k8_10_4_4 : b8_10_4_4
theorem c8_10_4_4 : ∀ e ∈ d8_10_4_4, e.Ok 3 7 4 m8_10_4.flatten :=
  Fast.all_sound (refute7_sound 8) k8_10_4_4
checked h8_10_4_4 : a8_10_4_4
theorem n8_10_4_4 : d8_10_4_4.map Entry.graph = m7_6_4.flatten := Fast.names_sound h8_10_4_4
theorem t8_10_4 : Listed 3 8 10 4 m8_10_4.flatten := by
  refine step (fun r => match r with
    | 3 => d8_10_4_3 | 4 => d8_10_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n8_10_4_3 ▸ t7_7_3.widen (by decide)
    · exact n8_10_4_4 ▸ t7_6_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c8_10_4_3
    · exact c8_10_4_4

checked k9_14_8_4 : b9_14_8_4
theorem c9_14_8_4 : ∀ e ∈ d9_14_8_4, e.Ok 3 8 4 m9_14_8.flatten :=
  Fast.all_sound (refute7_sound 9) k9_14_8_4
checked h9_14_8_4 : a9_14_8_4
theorem n9_14_8_4 : d9_14_8_4.map Entry.graph = m8_10_4.flatten := Fast.names_sound h9_14_8_4
theorem t9_14_8 : Listed 3 9 14 8 m9_14_8.flatten := by
  refine step (fun r => match r with
    | 4 => d9_14_8_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n9_14_8_4 ▸ t8_10_4.widen (by decide)
    · exact low3_8 (by decide)
    · exact low3_8 (by decide)
    · exact low3_8 (by decide)
    · exact low3_8 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c9_14_8_4
    · simp
    · simp
    · simp
    · simp

end ContactProofs.Enum.S3_9
