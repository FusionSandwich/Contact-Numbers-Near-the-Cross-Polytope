/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S5_14Check1
import ContactProofs.Enum.S5_14Check2
import ContactProofs.Enum.S5_14Check3
import ContactProofs.Enum.S5_14Check4
import ContactProofs.Enum.S5_14Check5
import ContactProofs.Enum.S5_14Check6
import ContactProofs.Enum.S5_14Check7
import ContactProofs.Enum.S5_14Check8

/-! The graph search in dimension 5. -/

namespace ContactProofs.Enum.S5_14

theorem t4_0_0 : Listed 5 4 0 0 m4_0_0.flatten := listed_zero (by decide +kernel)

theorem c5_1_1_1 : ∀ e ∈ d5_1_1_1, e.Ok 5 4 1 m5_1_1.flatten := by
  exact c5_1_1_1_0

theorem t5_1_1 : Listed 5 5 1 1 m5_1_1.flatten := by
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

theorem t5_0_0 : Listed 5 5 0 0 m5_0_0.flatten := listed_zero (by decide +kernel)

theorem c6_2_2_1 : ∀ e ∈ d6_2_2_1, e.Ok 5 5 1 m6_2_2.flatten := by
  exact c6_2_2_1_0

theorem c6_2_2_2 : ∀ e ∈ d6_2_2_2, e.Ok 5 5 2 m6_2_2.flatten := by
  exact c6_2_2_2_0

theorem t6_2_2 : Listed 5 6 2 2 m6_2_2.flatten := by
  refine step (fun r => match r with
    | 1 => d6_2_2_1 | 2 => d6_2_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n6_2_2_1 ▸ t5_1_1.widen (by decide)
    · exact n6_2_2_2 ▸ t5_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c6_2_2_1
    · exact c6_2_2_2

theorem c7_4_2_2 : ∀ e ∈ d7_4_2_2, e.Ok 5 6 2 m7_4_2.flatten := by
  exact c7_4_2_2_0

theorem t7_4_2 : Listed 5 7 4 2 m7_4_2.flatten := by
  refine step (fun r => match r with
    | 2 => d7_4_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n7_4_2_2 ▸ t6_2_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c7_4_2_2

theorem c8_6_2_2 : ∀ e ∈ d8_6_2_2, e.Ok 5 7 2 m8_6_2.flatten := by
  exact c8_6_2_2_0

theorem t8_6_2 : Listed 5 8 6 2 m8_6_2.flatten := by
  refine step (fun r => match r with
    | 2 => d8_6_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_6_2_2 ▸ t7_4_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_6_2_2

theorem c6_2_1_1 : ∀ e ∈ d6_2_1_1, e.Ok 5 5 1 m6_2_1.flatten := by
  exact c6_2_1_1_0

theorem t6_2_1 : Listed 5 6 2 1 m6_2_1.flatten := by
  refine step (fun r => match r with
    | 1 => d6_2_1_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n6_2_1_1 ▸ t5_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c6_2_1_1

theorem c6_1_1_1 : ∀ e ∈ d6_1_1_1, e.Ok 5 5 1 m6_1_1.flatten := by
  exact c6_1_1_1_0

theorem t6_1_1 : Listed 5 6 1 1 m6_1_1.flatten := by
  refine step (fun r => match r with
    | 1 => d6_1_1_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n6_1_1_1 ▸ t5_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c6_1_1_1

theorem c7_3_2_1 : ∀ e ∈ d7_3_2_1, e.Ok 5 6 1 m7_3_2.flatten := by
  exact c7_3_2_1_0

theorem c7_3_2_2 : ∀ e ∈ d7_3_2_2, e.Ok 5 6 2 m7_3_2.flatten := by
  exact c7_3_2_2_0

theorem t7_3_2 : Listed 5 7 3 2 m7_3_2.flatten := by
  refine step (fun r => match r with
    | 1 => d7_3_2_1 | 2 => d7_3_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n7_3_2_1 ▸ t6_2_1.widen (by decide)
    · exact n7_3_2_2 ▸ t6_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c7_3_2_1
    · exact c7_3_2_2

theorem t6_0_0 : Listed 5 6 0 0 m6_0_0.flatten := listed_zero (by decide +kernel)

theorem c7_2_2_1 : ∀ e ∈ d7_2_2_1, e.Ok 5 6 1 m7_2_2.flatten := by
  exact c7_2_2_1_0

theorem c7_2_2_2 : ∀ e ∈ d7_2_2_2, e.Ok 5 6 2 m7_2_2.flatten := by
  exact c7_2_2_2_0

theorem t7_2_2 : Listed 5 7 2 2 m7_2_2.flatten := by
  refine step (fun r => match r with
    | 1 => d7_2_2_1 | 2 => d7_2_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n7_2_2_1 ▸ t6_1_1.widen (by decide)
    · exact n7_2_2_2 ▸ t6_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c7_2_2_1
    · exact c7_2_2_2

theorem c8_5_3_2 : ∀ e ∈ d8_5_3_2, e.Ok 5 7 2 m8_5_3.flatten := by
  exact c8_5_3_2_0

theorem c8_5_3_3 : ∀ e ∈ d8_5_3_3, e.Ok 5 7 3 m8_5_3.flatten := by
  exact c8_5_3_3_0

theorem t8_5_3 : Listed 5 8 5 3 m8_5_3.flatten := by
  refine step (fun r => match r with
    | 2 => d8_5_3_2 | 3 => d8_5_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_5_3_2 ▸ t7_3_2.widen (by decide)
    · exact n8_5_3_3 ▸ t7_2_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_5_3_2
    · exact c8_5_3_3

theorem c9_8_3_2 : ∀ e ∈ d9_8_3_2, e.Ok 5 8 2 m9_8_3.flatten := by
  exact c9_8_3_2_0

theorem c9_8_3_3 : ∀ e ∈ d9_8_3_3, e.Ok 5 8 3 m9_8_3.flatten := by
  exact c9_8_3_3_0

theorem u9_8_3 : Listed 5 9 8 3 m9_8_3.flatten := by
  refine step (fun r => match r with
    | 2 => d9_8_3_2 | 3 => d9_8_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_8_3_2 ▸ t8_6_2.widen (by decide)
    · exact n9_8_3_3 ▸ t8_5_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_8_3_2
    · exact c9_8_3_3

theorem t9_8_3 : Listed 5 9 8 3 l9_8_3.flatten := u9_8_3.kill f9_8_3

theorem c10_11_3_3 : ∀ e ∈ d10_11_3_3, e.Ok 5 9 3 m10_11_3.flatten := by
  intro e he
  simp only [d10_11_3_3, List.mem_append, or_assoc] at he
  rcases he with h | h
  · exact c10_11_3_3_0 e h
  · exact c10_11_3_3_1 e h

theorem u10_11_3 : Listed 5 10 11 3 m10_11_3.flatten := by
  refine step (fun r => match r with
    | 3 => d10_11_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n10_11_3_3 ▸ t9_8_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c10_11_3_3

theorem t10_11_3 : Listed 5 10 11 3 l10_11_3.flatten := u10_11_3.kill f10_11_3

theorem c11_14_3_3 : ∀ e ∈ d11_14_3_3, e.Ok 5 10 3 m11_14_3.flatten := by
  intro e he
  simp only [d11_14_3_3, List.mem_append, or_assoc] at he
  rcases he with h | h
  · exact c11_14_3_3_0 e h
  · exact c11_14_3_3_1 e h

theorem t11_14_3 : Listed 5 11 14 3 m11_14_3.flatten := by
  refine step (fun r => match r with
    | 3 => d11_14_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n11_14_3_3 ▸ t10_11_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c11_14_3_3

theorem c9_8_2_2 : ∀ e ∈ d9_8_2_2, e.Ok 5 8 2 m9_8_2.flatten := by
  exact c9_8_2_2_0

theorem u9_8_2 : Listed 5 9 8 2 m9_8_2.flatten := by
  refine step (fun r => match r with
    | 2 => d9_8_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_8_2_2 ▸ t8_6_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_8_2_2

theorem t9_8_2 : Listed 5 9 8 2 l9_8_2.flatten := u9_8_2.kill f9_8_2

theorem c8_5_2_2 : ∀ e ∈ d8_5_2_2, e.Ok 5 7 2 m8_5_2.flatten := by
  exact c8_5_2_2_0

theorem t8_5_2 : Listed 5 8 5 2 m8_5_2.flatten := by
  refine step (fun r => match r with
    | 2 => d8_5_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_5_2_2 ▸ t7_3_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_5_2_2

theorem c7_3_1_1 : ∀ e ∈ d7_3_1_1, e.Ok 5 6 1 m7_3_1.flatten := by
  exact c7_3_1_1_0

theorem t7_3_1 : Listed 5 7 3 1 m7_3_1.flatten := by
  refine step (fun r => match r with
    | 1 => d7_3_1_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n7_3_1_1 ▸ t6_2_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c7_3_1_1

theorem c7_1_1_1 : ∀ e ∈ d7_1_1_1, e.Ok 5 6 1 m7_1_1.flatten := by
  exact c7_1_1_1_0

theorem t7_1_1 : Listed 5 7 1 1 m7_1_1.flatten := by
  refine step (fun r => match r with
    | 1 => d7_1_1_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n7_1_1_1 ▸ t6_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c7_1_1_1

theorem c8_4_3_1 : ∀ e ∈ d8_4_3_1, e.Ok 5 7 1 m8_4_3.flatten := by
  exact c8_4_3_1_0

theorem c8_4_3_2 : ∀ e ∈ d8_4_3_2, e.Ok 5 7 2 m8_4_3.flatten := by
  exact c8_4_3_2_0

theorem c8_4_3_3 : ∀ e ∈ d8_4_3_3, e.Ok 5 7 3 m8_4_3.flatten := by
  exact c8_4_3_3_0

theorem t8_4_3 : Listed 5 8 4 3 m8_4_3.flatten := by
  refine step (fun r => match r with
    | 1 => d8_4_3_1 | 2 => d8_4_3_2 | 3 => d8_4_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n8_4_3_1 ▸ t7_3_1.widen (by decide)
    · exact n8_4_3_2 ▸ t7_2_2.widen (by decide)
    · exact n8_4_3_3 ▸ t7_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c8_4_3_1
    · exact c8_4_3_2
    · exact c8_4_3_3

theorem c9_7_3_2 : ∀ e ∈ d9_7_3_2, e.Ok 5 8 2 m9_7_3.flatten := by
  exact c9_7_3_2_0

theorem c9_7_3_3 : ∀ e ∈ d9_7_3_3, e.Ok 5 8 3 m9_7_3.flatten := by
  exact c9_7_3_3_0

theorem u9_7_3 : Listed 5 9 7 3 m9_7_3.flatten := by
  refine step (fun r => match r with
    | 2 => d9_7_3_2 | 3 => d9_7_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_7_3_2 ▸ t8_5_2.widen (by decide)
    · exact n9_7_3_3 ▸ t8_4_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_7_3_2
    · exact c9_7_3_3

theorem t9_7_3 : Listed 5 9 7 3 l9_7_3.flatten := u9_7_3.kill f9_7_3

theorem c10_10_3_2 : ∀ e ∈ d10_10_3_2, e.Ok 5 9 2 m10_10_3.flatten := by
  exact c10_10_3_2_0

theorem c10_10_3_3 : ∀ e ∈ d10_10_3_3, e.Ok 5 9 3 m10_10_3.flatten := by
  exact c10_10_3_3_0

theorem u10_10_3 : Listed 5 10 10 3 m10_10_3.flatten := by
  refine step (fun r => match r with
    | 2 => d10_10_3_2 | 3 => d10_10_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_10_3_2 ▸ t9_8_2.widen (by decide)
    · exact n10_10_3_3 ▸ t9_7_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_10_3_2
    · exact c10_10_3_3

theorem t10_10_3 : Listed 5 10 10 3 l10_10_3.flatten := u10_10_3.kill f10_10_3

theorem c9_7_2_2 : ∀ e ∈ d9_7_2_2, e.Ok 5 8 2 m9_7_2.flatten := by
  exact c9_7_2_2_0

theorem u9_7_2 : Listed 5 9 7 2 m9_7_2.flatten := by
  refine step (fun r => match r with
    | 2 => d9_7_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_7_2_2 ▸ t8_5_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_7_2_2

theorem t9_7_2 : Listed 5 9 7 2 l9_7_2.flatten := u9_7_2.kill f9_7_2

theorem c8_4_2_1 : ∀ e ∈ d8_4_2_1, e.Ok 5 7 1 m8_4_2.flatten := by
  exact c8_4_2_1_0

theorem c8_4_2_2 : ∀ e ∈ d8_4_2_2, e.Ok 5 7 2 m8_4_2.flatten := by
  exact c8_4_2_2_0

theorem t8_4_2 : Listed 5 8 4 2 m8_4_2.flatten := by
  refine step (fun r => match r with
    | 1 => d8_4_2_1 | 2 => d8_4_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n8_4_2_1 ▸ t7_3_1.widen (by decide)
    · exact n8_4_2_2 ▸ t7_2_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c8_4_2_1
    · exact c8_4_2_2

theorem c7_2_1_1 : ∀ e ∈ d7_2_1_1, e.Ok 5 6 1 m7_2_1.flatten := by
  exact c7_2_1_1_0

theorem t7_2_1 : Listed 5 7 2 1 m7_2_1.flatten := by
  refine step (fun r => match r with
    | 1 => d7_2_1_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n7_2_1_1 ▸ t6_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c7_2_1_1

theorem c8_3_3_1 : ∀ e ∈ d8_3_3_1, e.Ok 5 7 1 m8_3_3.flatten := by
  exact c8_3_3_1_0

theorem c8_3_3_2 : ∀ e ∈ d8_3_3_2, e.Ok 5 7 2 m8_3_3.flatten := by
  exact c8_3_3_2_0

theorem t8_3_3 : Listed 5 8 3 3 m8_3_3.flatten := by
  refine step (fun r => match r with
    | 1 => d8_3_3_1 | 2 => d8_3_3_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n8_3_3_1 ▸ t7_2_1.widen (by decide)
    · exact n8_3_3_2 ▸ t7_1_1.widen (by decide)
    · exact low5_7 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c8_3_3_1
    · exact c8_3_3_2
    · simp

theorem c9_6_3_2 : ∀ e ∈ d9_6_3_2, e.Ok 5 8 2 m9_6_3.flatten := by
  exact c9_6_3_2_0

theorem c9_6_3_3 : ∀ e ∈ d9_6_3_3, e.Ok 5 8 3 m9_6_3.flatten := by
  exact c9_6_3_3_0

theorem u9_6_3 : Listed 5 9 6 3 m9_6_3.flatten := by
  refine step (fun r => match r with
    | 2 => d9_6_3_2 | 3 => d9_6_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_6_3_2 ▸ t8_4_2.widen (by decide)
    · exact n9_6_3_3 ▸ t8_3_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_6_3_2
    · exact c9_6_3_3

theorem t9_6_3 : Listed 5 9 6 3 l9_6_3.flatten := u9_6_3.kill f9_6_3

theorem c8_3_2_1 : ∀ e ∈ d8_3_2_1, e.Ok 5 7 1 m8_3_2.flatten := by
  exact c8_3_2_1_0

theorem c8_3_2_2 : ∀ e ∈ d8_3_2_2, e.Ok 5 7 2 m8_3_2.flatten := by
  exact c8_3_2_2_0

theorem t8_3_2 : Listed 5 8 3 2 m8_3_2.flatten := by
  refine step (fun r => match r with
    | 1 => d8_3_2_1 | 2 => d8_3_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n8_3_2_1 ▸ t7_2_1.widen (by decide)
    · exact n8_3_2_2 ▸ t7_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c8_3_2_1
    · exact c8_3_2_2

theorem c9_5_4_2 : ∀ e ∈ d9_5_4_2, e.Ok 5 8 2 m9_5_4.flatten := by
  exact c9_5_4_2_0

theorem t9_5_4 : Listed 5 9 5 4 m9_5_4.flatten := by
  refine step (fun r => match r with
    | 2 => d9_5_4_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_5_4_2 ▸ t8_3_2.widen (by decide)
    · exact low5_8 (by decide)
    · exact low5_8 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_5_4_2
    · simp
    · simp

theorem c10_9_4_2 : ∀ e ∈ d10_9_4_2, e.Ok 5 9 2 m10_9_4.flatten := by
  exact c10_9_4_2_0

theorem c10_9_4_3 : ∀ e ∈ d10_9_4_3, e.Ok 5 9 3 m10_9_4.flatten := by
  exact c10_9_4_3_0

theorem c10_9_4_4 : ∀ e ∈ d10_9_4_4, e.Ok 5 9 4 m10_9_4.flatten := by
  exact c10_9_4_4_0

theorem u10_9_4 : Listed 5 10 9 4 m10_9_4.flatten := by
  refine step (fun r => match r with
    | 2 => d10_9_4_2 | 3 => d10_9_4_3 | 4 => d10_9_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_9_4_2 ▸ t9_7_2.widen (by decide)
    · exact n10_9_4_3 ▸ t9_6_3.widen (by decide)
    · exact n10_9_4_4 ▸ t9_5_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_9_4_2
    · exact c10_9_4_3
    · exact c10_9_4_4

theorem t10_9_4 : Listed 5 10 9 4 l10_9_4.flatten := u10_9_4.kill f10_9_4

theorem c11_13_4_3 : ∀ e ∈ d11_13_4_3, e.Ok 5 10 3 m11_13_4.flatten := by
  exact c11_13_4_3_0

theorem c11_13_4_4 : ∀ e ∈ d11_13_4_4, e.Ok 5 10 4 m11_13_4.flatten := by
  exact c11_13_4_4_0

theorem t11_13_4 : Listed 5 11 13 4 m11_13_4.flatten := by
  refine step (fun r => match r with
    | 3 => d11_13_4_3 | 4 => d11_13_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n11_13_4_3 ▸ t10_10_3.widen (by decide)
    · exact n11_13_4_4 ▸ t10_9_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c11_13_4_3
    · exact c11_13_4_4

theorem c12_17_4_3 : ∀ e ∈ d12_17_4_3, e.Ok 5 11 3 m12_17_4.flatten := by
  exact c12_17_4_3_0

theorem c12_17_4_4 : ∀ e ∈ d12_17_4_4, e.Ok 5 11 4 m12_17_4.flatten := by
  exact c12_17_4_4_0

theorem u12_17_4 : Listed 5 12 17 4 m12_17_4.flatten := by
  refine step (fun r => match r with
    | 3 => d12_17_4_3 | 4 => d12_17_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n12_17_4_3 ▸ t11_14_3.widen (by decide)
    · exact n12_17_4_4 ▸ t11_13_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c12_17_4_3
    · exact c12_17_4_4

theorem t12_17_4 : Listed 5 12 17 4 l12_17_4.flatten := u12_17_4.kill f12_17_4

theorem c13_21_4_4 : ∀ e ∈ d13_21_4_4, e.Ok 5 12 4 m13_21_4.flatten := by
  exact c13_21_4_4_0

theorem u13_21_4 : Listed 5 13 21 4 m13_21_4.flatten := by
  refine step (fun r => match r with
    | 4 => d13_21_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n13_21_4_4 ▸ t12_17_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c13_21_4_4

theorem t13_21_4 : Listed 5 13 21 4 l13_21_4.flatten := u13_21_4.kill f13_21_4

theorem c14_25_13_4 : ∀ e ∈ d14_25_13_4, e.Ok 5 13 4 m14_25_13.flatten := by
  exact c14_25_13_4_0

theorem u14_25_13 : Listed 5 14 25 13 m14_25_13.flatten := by
  refine step (fun r => match r with
    | 4 => d14_25_13_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n14_25_13_4 ▸ t13_21_4.widen (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c14_25_13_4
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp

theorem t14_25_13 : Listed 5 14 25 13 l14_25_13.flatten := u14_25_13.kill f14_25_13

theorem t3_0_0 : Listed 5 3 0 0 m3_0_0.flatten := listed_zero (by decide +kernel)

theorem c4_1_1_1 : ∀ e ∈ d4_1_1_1, e.Ok 5 3 1 m4_1_1.flatten := by
  exact c4_1_1_1_0

theorem t4_1_1 : Listed 5 4 1 1 m4_1_1.flatten := by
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

theorem c5_2_1_1 : ∀ e ∈ d5_2_1_1, e.Ok 5 4 1 m5_2_1.flatten := by
  exact c5_2_1_1_0

theorem t5_2_1 : Listed 5 5 2 1 m5_2_1.flatten := by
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

theorem c6_3_2_1 : ∀ e ∈ d6_3_2_1, e.Ok 5 5 1 m6_3_2.flatten := by
  exact c6_3_2_1_0

theorem c6_3_2_2 : ∀ e ∈ d6_3_2_2, e.Ok 5 5 2 m6_3_2.flatten := by
  exact c6_3_2_2_0

theorem t6_3_2 : Listed 5 6 3 2 m6_3_2.flatten := by
  refine step (fun r => match r with
    | 1 => d6_3_2_1 | 2 => d6_3_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n6_3_2_1 ▸ t5_2_1.widen (by decide)
    · exact n6_3_2_2 ▸ t5_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c6_3_2_1
    · exact c6_3_2_2

theorem c7_5_2_2 : ∀ e ∈ d7_5_2_2, e.Ok 5 6 2 m7_5_2.flatten := by
  exact c7_5_2_2_0

theorem t7_5_2 : Listed 5 7 5 2 m7_5_2.flatten := by
  refine step (fun r => match r with
    | 2 => d7_5_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n7_5_2_2 ▸ t6_3_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c7_5_2_2

theorem c8_7_2_2 : ∀ e ∈ d8_7_2_2, e.Ok 5 7 2 m8_7_2.flatten := by
  exact c8_7_2_2_0

theorem t8_7_2 : Listed 5 8 7 2 m8_7_2.flatten := by
  refine step (fun r => match r with
    | 2 => d8_7_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_7_2_2 ▸ t7_5_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_7_2_2

theorem c7_3_3_1 : ∀ e ∈ d7_3_3_1, e.Ok 5 6 1 m7_3_3.flatten := by
  exact c7_3_3_1_0

theorem c7_3_3_2 : ∀ e ∈ d7_3_3_2, e.Ok 5 6 2 m7_3_3.flatten := by
  exact c7_3_3_2_0

theorem c7_3_3_3 : ∀ e ∈ d7_3_3_3, e.Ok 5 6 3 m7_3_3.flatten := by
  exact c7_3_3_3_0

theorem t7_3_3 : Listed 5 7 3 3 m7_3_3.flatten := by
  refine step (fun r => match r with
    | 1 => d7_3_3_1 | 2 => d7_3_3_2 | 3 => d7_3_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n7_3_3_1 ▸ t6_2_1.widen (by decide)
    · exact n7_3_3_2 ▸ t6_1_1.widen (by decide)
    · exact n7_3_3_3 ▸ t6_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c7_3_3_1
    · exact c7_3_3_2
    · exact c7_3_3_3

theorem c8_6_3_2 : ∀ e ∈ d8_6_3_2, e.Ok 5 7 2 m8_6_3.flatten := by
  exact c8_6_3_2_0

theorem c8_6_3_3 : ∀ e ∈ d8_6_3_3, e.Ok 5 7 3 m8_6_3.flatten := by
  exact c8_6_3_3_0

theorem u8_6_3 : Listed 5 8 6 3 m8_6_3.flatten := by
  refine step (fun r => match r with
    | 2 => d8_6_3_2 | 3 => d8_6_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_6_3_2 ▸ t7_4_2.widen (by decide)
    · exact n8_6_3_3 ▸ t7_3_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_6_3_2
    · exact c8_6_3_3

theorem t8_6_3 : Listed 5 8 6 3 l8_6_3.flatten := u8_6_3.kill f8_6_3

theorem c9_9_3_2 : ∀ e ∈ d9_9_3_2, e.Ok 5 8 2 m9_9_3.flatten := by
  exact c9_9_3_2_0

theorem c9_9_3_3 : ∀ e ∈ d9_9_3_3, e.Ok 5 8 3 m9_9_3.flatten := by
  exact c9_9_3_3_0

theorem u9_9_3 : Listed 5 9 9 3 m9_9_3.flatten := by
  refine step (fun r => match r with
    | 2 => d9_9_3_2 | 3 => d9_9_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_9_3_2 ▸ t8_7_2.widen (by decide)
    · exact n9_9_3_3 ▸ t8_6_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_9_3_2
    · exact c9_9_3_3

theorem t9_9_3 : Listed 5 9 9 3 l9_9_3.flatten := u9_9_3.kill f9_9_3

theorem c10_12_3_3 : ∀ e ∈ d10_12_3_3, e.Ok 5 9 3 m10_12_3.flatten := by
  intro e he
  simp only [d10_12_3_3, List.mem_append, or_assoc] at he
  rcases he with h | h | h
  · exact c10_12_3_3_0 e h
  · exact c10_12_3_3_1 e h
  · exact c10_12_3_3_2 e h

theorem u10_12_3 : Listed 5 10 12 3 m10_12_3.flatten := by
  refine step (fun r => match r with
    | 3 => d10_12_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n10_12_3_3 ▸ t9_9_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c10_12_3_3

theorem t10_12_3 : Listed 5 10 12 3 l10_12_3.flatten := u10_12_3.kill f10_12_3

theorem c11_15_3_3 : ∀ e ∈ d11_15_3_3, e.Ok 5 10 3 m11_15_3.flatten := by
  intro e he
  simp only [d11_15_3_3, List.mem_append, or_assoc] at he
  rcases he with h | h | h | h
  · exact c11_15_3_3_0 e h
  · exact c11_15_3_3_1 e h
  · exact c11_15_3_3_2 e h
  · exact c11_15_3_3_3 e h

theorem u11_15_3 : Listed 5 11 15 3 m11_15_3.flatten := by
  refine step (fun r => match r with
    | 3 => d11_15_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n11_15_3_3 ▸ t10_12_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c11_15_3_3

theorem t11_15_3 : Listed 5 11 15 3 l11_15_3.flatten := u11_15_3.kill f11_15_3

theorem c9_6_4_2 : ∀ e ∈ d9_6_4_2, e.Ok 5 8 2 m9_6_4.flatten := by
  exact c9_6_4_2_0

theorem c9_6_4_3 : ∀ e ∈ d9_6_4_3, e.Ok 5 8 3 m9_6_4.flatten := by
  exact c9_6_4_3_0

theorem u9_6_4 : Listed 5 9 6 4 m9_6_4.flatten := by
  refine step (fun r => match r with
    | 2 => d9_6_4_2 | 3 => d9_6_4_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_6_4_2 ▸ t8_4_2.widen (by decide)
    · exact n9_6_4_3 ▸ t8_3_3.widen (by decide)
    · exact low5_8 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_6_4_2
    · exact c9_6_4_3
    · simp

theorem t9_6_4 : Listed 5 9 6 4 l9_6_4.flatten := u9_6_4.kill f9_6_4

theorem c10_10_4_2 : ∀ e ∈ d10_10_4_2, e.Ok 5 9 2 m10_10_4.flatten := by
  exact c10_10_4_2_0

theorem c10_10_4_3 : ∀ e ∈ d10_10_4_3, e.Ok 5 9 3 m10_10_4.flatten := by
  exact c10_10_4_3_0

theorem c10_10_4_4 : ∀ e ∈ d10_10_4_4, e.Ok 5 9 4 m10_10_4.flatten := by
  exact c10_10_4_4_0

theorem u10_10_4 : Listed 5 10 10 4 m10_10_4.flatten := by
  refine step (fun r => match r with
    | 2 => d10_10_4_2 | 3 => d10_10_4_3 | 4 => d10_10_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_10_4_2 ▸ t9_8_2.widen (by decide)
    · exact n10_10_4_3 ▸ t9_7_3.widen (by decide)
    · exact n10_10_4_4 ▸ t9_6_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_10_4_2
    · exact c10_10_4_3
    · exact c10_10_4_4

theorem t10_10_4 : Listed 5 10 10 4 l10_10_4.flatten := u10_10_4.kill f10_10_4

theorem c11_14_4_3 : ∀ e ∈ d11_14_4_3, e.Ok 5 10 3 m11_14_4.flatten := by
  intro e he
  simp only [d11_14_4_3, List.mem_append, or_assoc] at he
  rcases he with h | h
  · exact c11_14_4_3_0 e h
  · exact c11_14_4_3_1 e h

theorem c11_14_4_4 : ∀ e ∈ d11_14_4_4, e.Ok 5 10 4 m11_14_4.flatten := by
  intro e he
  simp only [d11_14_4_4, List.mem_append, or_assoc] at he
  rcases he with h | h
  · exact c11_14_4_4_0 e h
  · exact c11_14_4_4_1 e h

theorem u11_14_4 : Listed 5 11 14 4 m11_14_4.flatten := by
  refine step (fun r => match r with
    | 3 => d11_14_4_3 | 4 => d11_14_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n11_14_4_3 ▸ t10_11_3.widen (by decide)
    · exact n11_14_4_4 ▸ t10_10_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c11_14_4_3
    · exact c11_14_4_4

theorem t11_14_4 : Listed 5 11 14 4 l11_14_4.flatten := u11_14_4.kill f11_14_4

theorem c12_18_4_3 : ∀ e ∈ d12_18_4_3, e.Ok 5 11 3 m12_18_4.flatten := by
  intro e he
  simp only [d12_18_4_3, List.mem_append, or_assoc] at he
  rcases he with h | h
  · exact c12_18_4_3_0 e h
  · exact c12_18_4_3_1 e h

theorem c12_18_4_4 : ∀ e ∈ d12_18_4_4, e.Ok 5 11 4 m12_18_4.flatten := by
  intro e he
  simp only [d12_18_4_4, List.mem_append, or_assoc] at he
  rcases he with h | h | h | h | h
  · exact c12_18_4_4_0 e h
  · exact c12_18_4_4_1 e h
  · exact c12_18_4_4_2 e h
  · exact c12_18_4_4_3 e h
  · exact c12_18_4_4_4 e h

theorem u12_18_4 : Listed 5 12 18 4 m12_18_4.flatten := by
  refine step (fun r => match r with
    | 3 => d12_18_4_3 | 4 => d12_18_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n12_18_4_3 ▸ t11_15_3.widen (by decide)
    · exact n12_18_4_4 ▸ t11_14_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c12_18_4_3
    · exact c12_18_4_4

theorem t12_18_4 : Listed 5 12 18 4 l12_18_4.flatten := u12_18_4.kill f12_18_4

theorem c13_22_4_4 : ∀ e ∈ d13_22_4_4, e.Ok 5 12 4 m13_22_4.flatten := by
  intro e he
  simp only [d13_22_4_4, List.mem_append, or_assoc] at he
  rcases he with h | h | h | h | h
  · exact c13_22_4_4_0 e h
  · exact c13_22_4_4_1 e h
  · exact c13_22_4_4_2 e h
  · exact c13_22_4_4_3 e h
  · exact c13_22_4_4_4 e h

theorem u13_22_4 : Listed 5 13 22 4 m13_22_4.flatten := by
  refine step (fun r => match r with
    | 4 => d13_22_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n13_22_4_4 ▸ t12_18_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c13_22_4_4

theorem t13_22_4 : Listed 5 13 22 4 l13_22_4.flatten := u13_22_4.kill f13_22_4

theorem c11_13_3_3 : ∀ e ∈ d11_13_3_3, e.Ok 5 10 3 m11_13_3.flatten := by
  exact c11_13_3_3_0

theorem t11_13_3 : Listed 5 11 13 3 m11_13_3.flatten := by
  refine step (fun r => match r with
    | 3 => d11_13_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n11_13_3_3 ▸ t10_10_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c11_13_3_3

theorem c10_9_3_2 : ∀ e ∈ d10_9_3_2, e.Ok 5 9 2 m10_9_3.flatten := by
  exact c10_9_3_2_0

theorem c10_9_3_3 : ∀ e ∈ d10_9_3_3, e.Ok 5 9 3 m10_9_3.flatten := by
  exact c10_9_3_3_0

theorem u10_9_3 : Listed 5 10 9 3 m10_9_3.flatten := by
  refine step (fun r => match r with
    | 2 => d10_9_3_2 | 3 => d10_9_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_9_3_2 ▸ t9_7_2.widen (by decide)
    · exact n10_9_3_3 ▸ t9_6_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_9_3_2
    · exact c10_9_3_3

theorem t10_9_3 : Listed 5 10 9 3 l10_9_3.flatten := u10_9_3.kill f10_9_3

theorem c9_6_2_2 : ∀ e ∈ d9_6_2_2, e.Ok 5 8 2 m9_6_2.flatten := by
  exact c9_6_2_2_0

theorem u9_6_2 : Listed 5 9 6 2 m9_6_2.flatten := by
  refine step (fun r => match r with
    | 2 => d9_6_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_6_2_2 ▸ t8_4_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_6_2_2

theorem t9_6_2 : Listed 5 9 6 2 l9_6_2.flatten := u9_6_2.kill f9_6_2

theorem c9_5_3_2 : ∀ e ∈ d9_5_3_2, e.Ok 5 8 2 m9_5_3.flatten := by
  exact c9_5_3_2_0

theorem t9_5_3 : Listed 5 9 5 3 m9_5_3.flatten := by
  refine step (fun r => match r with
    | 2 => d9_5_3_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_5_3_2 ▸ t8_3_2.widen (by decide)
    · exact low5_8 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_5_3_2
    · simp

theorem c8_3_1_1 : ∀ e ∈ d8_3_1_1, e.Ok 5 7 1 m8_3_1.flatten := by
  exact c8_3_1_1_0

theorem t8_3_1 : Listed 5 8 3 1 m8_3_1.flatten := by
  refine step (fun r => match r with
    | 1 => d8_3_1_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n8_3_1_1 ▸ t7_2_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c8_3_1_1

theorem c9_4_4_1 : ∀ e ∈ d9_4_4_1, e.Ok 5 8 1 m9_4_4.flatten := by
  exact c9_4_4_1_0

theorem t9_4_4 : Listed 5 9 4 4 m9_4_4.flatten := by
  refine step (fun r => match r with
    | 1 => d9_4_4_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n9_4_4_1 ▸ t8_3_1.widen (by decide)
    · exact low5_8 (by decide)
    · exact low5_8 (by decide)
    · exact low5_8 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c9_4_4_1
    · simp
    · simp
    · simp

theorem c10_8_4_2 : ∀ e ∈ d10_8_4_2, e.Ok 5 9 2 m10_8_4.flatten := by
  exact c10_8_4_2_0

theorem c10_8_4_3 : ∀ e ∈ d10_8_4_3, e.Ok 5 9 3 m10_8_4.flatten := by
  exact c10_8_4_3_0

theorem c10_8_4_4 : ∀ e ∈ d10_8_4_4, e.Ok 5 9 4 m10_8_4.flatten := by
  exact c10_8_4_4_0

theorem u10_8_4 : Listed 5 10 8 4 m10_8_4.flatten := by
  refine step (fun r => match r with
    | 2 => d10_8_4_2 | 3 => d10_8_4_3 | 4 => d10_8_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_8_4_2 ▸ t9_6_2.widen (by decide)
    · exact n10_8_4_3 ▸ t9_5_3.widen (by decide)
    · exact n10_8_4_4 ▸ t9_4_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_8_4_2
    · exact c10_8_4_3
    · exact c10_8_4_4

theorem t10_8_4 : Listed 5 10 8 4 l10_8_4.flatten := u10_8_4.kill f10_8_4

theorem c11_12_4_3 : ∀ e ∈ d11_12_4_3, e.Ok 5 10 3 m11_12_4.flatten := by
  exact c11_12_4_3_0

theorem c11_12_4_4 : ∀ e ∈ d11_12_4_4, e.Ok 5 10 4 m11_12_4.flatten := by
  exact c11_12_4_4_0

theorem t11_12_4 : Listed 5 11 12 4 m11_12_4.flatten := by
  refine step (fun r => match r with
    | 3 => d11_12_4_3 | 4 => d11_12_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n11_12_4_3 ▸ t10_9_3.widen (by decide)
    · exact n11_12_4_4 ▸ t10_8_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c11_12_4_3
    · exact c11_12_4_4

theorem c10_9_2_2 : ∀ e ∈ d10_9_2_2, e.Ok 5 9 2 m10_9_2.flatten := by
  exact c10_9_2_2_0

theorem t10_9_2 : Listed 5 10 9 2 m10_9_2.flatten := by
  refine step (fun r => match r with
    | 2 => d10_9_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_9_2_2 ▸ t9_7_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_9_2_2

theorem c10_8_3_2 : ∀ e ∈ d10_8_3_2, e.Ok 5 9 2 m10_8_3.flatten := by
  exact c10_8_3_2_0

theorem c10_8_3_3 : ∀ e ∈ d10_8_3_3, e.Ok 5 9 3 m10_8_3.flatten := by
  exact c10_8_3_3_0

theorem u10_8_3 : Listed 5 10 8 3 m10_8_3.flatten := by
  refine step (fun r => match r with
    | 2 => d10_8_3_2 | 3 => d10_8_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_8_3_2 ▸ t9_6_2.widen (by decide)
    · exact n10_8_3_3 ▸ t9_5_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_8_3_2
    · exact c10_8_3_3

theorem t10_8_3 : Listed 5 10 8 3 l10_8_3.flatten := u10_8_3.kill f10_8_3

theorem c9_5_2_2 : ∀ e ∈ d9_5_2_2, e.Ok 5 8 2 m9_5_2.flatten := by
  exact c9_5_2_2_0

theorem t9_5_2 : Listed 5 9 5 2 m9_5_2.flatten := by
  refine step (fun r => match r with
    | 2 => d9_5_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_5_2_2 ▸ t8_3_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_5_2_2

theorem c9_4_3_1 : ∀ e ∈ d9_4_3_1, e.Ok 5 8 1 m9_4_3.flatten := by
  exact c9_4_3_1_0

theorem t9_4_3 : Listed 5 9 4 3 m9_4_3.flatten := by
  refine step (fun r => match r with
    | 1 => d9_4_3_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n9_4_3_1 ▸ t8_3_1.widen (by decide)
    · exact low5_8 (by decide)
    · exact low5_8 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c9_4_3_1
    · simp
    · simp

theorem c10_7_4_2 : ∀ e ∈ d10_7_4_2, e.Ok 5 9 2 m10_7_4.flatten := by
  exact c10_7_4_2_0

theorem c10_7_4_3 : ∀ e ∈ d10_7_4_3, e.Ok 5 9 3 m10_7_4.flatten := by
  exact c10_7_4_3_0

theorem u10_7_4 : Listed 5 10 7 4 m10_7_4.flatten := by
  refine step (fun r => match r with
    | 2 => d10_7_4_2 | 3 => d10_7_4_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_7_4_2 ▸ t9_5_2.widen (by decide)
    · exact n10_7_4_3 ▸ t9_4_3.widen (by decide)
    · exact low5_9 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_7_4_2
    · exact c10_7_4_3
    · simp

theorem t10_7_4 : Listed 5 10 7 4 l10_7_4.flatten := u10_7_4.kill f10_7_4

theorem c9_4_2_1 : ∀ e ∈ d9_4_2_1, e.Ok 5 8 1 m9_4_2.flatten := by
  exact c9_4_2_1_0

theorem t9_4_2 : Listed 5 9 4 2 m9_4_2.flatten := by
  refine step (fun r => match r with
    | 1 => d9_4_2_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n9_4_2_1 ▸ t8_3_1.widen (by decide)
    · exact low5_8 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c9_4_2_1
    · simp

theorem c10_6_5_2 : ∀ e ∈ d10_6_5_2, e.Ok 5 9 2 m10_6_5.flatten := by
  exact c10_6_5_2_0

theorem t10_6_5 : Listed 5 10 6 5 m10_6_5.flatten := by
  refine step (fun r => match r with
    | 2 => d10_6_5_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_6_5_2 ▸ t9_4_2.widen (by decide)
    · exact low5_9 (by decide)
    · exact low5_9 (by decide)
    · exact low5_9 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_6_5_2
    · simp
    · simp
    · simp

theorem c11_11_5_2 : ∀ e ∈ d11_11_5_2, e.Ok 5 10 2 m11_11_5.flatten := by
  exact c11_11_5_2_0

theorem c11_11_5_3 : ∀ e ∈ d11_11_5_3, e.Ok 5 10 3 m11_11_5.flatten := by
  exact c11_11_5_3_0

theorem c11_11_5_4 : ∀ e ∈ d11_11_5_4, e.Ok 5 10 4 m11_11_5.flatten := by
  exact c11_11_5_4_0

theorem c11_11_5_5 : ∀ e ∈ d11_11_5_5, e.Ok 5 10 5 m11_11_5.flatten := by
  exact c11_11_5_5_0

theorem t11_11_5 : Listed 5 11 11 5 m11_11_5.flatten := by
  refine step (fun r => match r with
    | 2 => d11_11_5_2 | 3 => d11_11_5_3 | 4 => d11_11_5_4 | 5 => d11_11_5_5 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n11_11_5_2 ▸ t10_9_2.widen (by decide)
    · exact n11_11_5_3 ▸ t10_8_3.widen (by decide)
    · exact n11_11_5_4 ▸ t10_7_4.widen (by decide)
    · exact n11_11_5_5 ▸ t10_6_5.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c11_11_5_2
    · exact c11_11_5_3
    · exact c11_11_5_4
    · exact c11_11_5_5

theorem c12_16_5_3 : ∀ e ∈ d12_16_5_3, e.Ok 5 11 3 m12_16_5.flatten := by
  exact c12_16_5_3_0

theorem c12_16_5_4 : ∀ e ∈ d12_16_5_4, e.Ok 5 11 4 m12_16_5.flatten := by
  exact c12_16_5_4_0

theorem c12_16_5_5 : ∀ e ∈ d12_16_5_5, e.Ok 5 11 5 m12_16_5.flatten := by
  exact c12_16_5_5_0

theorem u12_16_5 : Listed 5 12 16 5 m12_16_5.flatten := by
  refine step (fun r => match r with
    | 3 => d12_16_5_3 | 4 => d12_16_5_4 | 5 => d12_16_5_5 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n12_16_5_3 ▸ t11_13_3.widen (by decide)
    · exact n12_16_5_4 ▸ t11_12_4.widen (by decide)
    · exact n12_16_5_5 ▸ t11_11_5.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c12_16_5_3
    · exact c12_16_5_4
    · exact c12_16_5_5

theorem t12_16_5 : Listed 5 12 16 5 l12_16_5.flatten := u12_16_5.kill f12_16_5

theorem c13_21_5_4 : ∀ e ∈ d13_21_5_4, e.Ok 5 12 4 m13_21_5.flatten := by
  exact c13_21_5_4_0

theorem c13_21_5_5 : ∀ e ∈ d13_21_5_5, e.Ok 5 12 5 m13_21_5.flatten := by
  exact c13_21_5_5_0

theorem u13_21_5 : Listed 5 13 21 5 m13_21_5.flatten := by
  refine step (fun r => match r with
    | 4 => d13_21_5_4 | 5 => d13_21_5_5 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n13_21_5_4 ▸ t12_17_4.widen (by decide)
    · exact n13_21_5_5 ▸ t12_16_5.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c13_21_5_4
    · exact c13_21_5_5

theorem t13_21_5 : Listed 5 13 21 5 l13_21_5.flatten := u13_21_5.kill f13_21_5

theorem c14_26_13_4 : ∀ e ∈ d14_26_13_4, e.Ok 5 13 4 m14_26_13.flatten := by
  exact c14_26_13_4_0

theorem c14_26_13_5 : ∀ e ∈ d14_26_13_5, e.Ok 5 13 5 m14_26_13.flatten := by
  exact c14_26_13_5_0

theorem u14_26_13 : Listed 5 14 26 13 m14_26_13.flatten := by
  refine step (fun r => match r with
    | 4 => d14_26_13_4 | 5 => d14_26_13_5 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n14_26_13_4 ▸ t13_22_4.widen (by decide)
    · exact n14_26_13_5 ▸ t13_21_5.widen (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
    · exact low5_13 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c14_26_13_4
    · exact c14_26_13_5
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp

theorem t14_26_13 : Listed 5 14 26 13 l14_26_13.flatten := u14_26_13.kill f14_26_13


end ContactProofs.Enum.S5_14
