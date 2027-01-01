/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S4_12Check1
import ContactProofs.Enum.S4_12Check2
import ContactProofs.Enum.S4_12Check3
import ContactProofs.Enum.S4_12Check4

/-! The graph search in dimension 4. -/

namespace ContactProofs.Enum.S4_12

theorem both {α : Type} {A B : List α} {P : α → Prop} (h : ∀ e ∈ A, P e) (g : ∀ e ∈ B, P e) :
    ∀ e ∈ A ++ B, P e :=
  fun e he => (List.mem_append.1 he).elim (h e) (g e)

theorem t3_0_0 : Listed 4 3 0 0 m3_0_0.flatten := listed_zero (by decide +kernel)

theorem c4_1_1_1 : ∀ e ∈ d4_1_1_1, e.Ok 4 3 1 m4_1_1.flatten := by
  exact c4_1_1_1_0

theorem t4_1_1 : Listed 4 4 1 1 m4_1_1.flatten := by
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

theorem t4_0_0 : Listed 4 4 0 0 m4_0_0.flatten := listed_zero (by decide +kernel)

theorem c5_2_2_1 : ∀ e ∈ d5_2_2_1, e.Ok 4 4 1 m5_2_2.flatten := by
  exact c5_2_2_1_0

theorem c5_2_2_2 : ∀ e ∈ d5_2_2_2, e.Ok 4 4 2 m5_2_2.flatten := by
  exact c5_2_2_2_0

theorem t5_2_2 : Listed 4 5 2 2 m5_2_2.flatten := by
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

theorem c6_4_2_2 : ∀ e ∈ d6_4_2_2, e.Ok 4 5 2 m6_4_2.flatten := by
  exact c6_4_2_2_0

theorem t6_4_2 : Listed 4 6 4 2 m6_4_2.flatten := by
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

theorem c7_6_2_2 : ∀ e ∈ d7_6_2_2, e.Ok 4 6 2 m7_6_2.flatten := by
  exact c7_6_2_2_0

theorem u7_6_2 : Listed 4 7 6 2 m7_6_2.flatten := by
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

theorem t7_6_2 : Listed 4 7 6 2 l7_6_2.flatten := u7_6_2.kill4 (by decide) f7_6_2

theorem c5_2_1_1 : ∀ e ∈ d5_2_1_1, e.Ok 4 4 1 m5_2_1.flatten := by
  exact c5_2_1_1_0

theorem t5_2_1 : Listed 4 5 2 1 m5_2_1.flatten := by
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

theorem c5_1_1_1 : ∀ e ∈ d5_1_1_1, e.Ok 4 4 1 m5_1_1.flatten := by
  exact c5_1_1_1_0

theorem t5_1_1 : Listed 4 5 1 1 m5_1_1.flatten := by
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

theorem c6_3_2_1 : ∀ e ∈ d6_3_2_1, e.Ok 4 5 1 m6_3_2.flatten := by
  exact c6_3_2_1_0

theorem c6_3_2_2 : ∀ e ∈ d6_3_2_2, e.Ok 4 5 2 m6_3_2.flatten := by
  exact c6_3_2_2_0

theorem t6_3_2 : Listed 4 6 3 2 m6_3_2.flatten := by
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

theorem t5_0_0 : Listed 4 5 0 0 m5_0_0.flatten := listed_zero (by decide +kernel)

theorem c6_2_2_1 : ∀ e ∈ d6_2_2_1, e.Ok 4 5 1 m6_2_2.flatten := by
  exact c6_2_2_1_0

theorem c6_2_2_2 : ∀ e ∈ d6_2_2_2, e.Ok 4 5 2 m6_2_2.flatten := by
  exact c6_2_2_2_0

theorem t6_2_2 : Listed 4 6 2 2 m6_2_2.flatten := by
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

theorem c7_5_3_2 : ∀ e ∈ d7_5_3_2, e.Ok 4 6 2 m7_5_3.flatten := by
  exact c7_5_3_2_0

theorem c7_5_3_3 : ∀ e ∈ d7_5_3_3, e.Ok 4 6 3 m7_5_3.flatten := by
  exact c7_5_3_3_0

theorem t7_5_3 : Listed 4 7 5 3 m7_5_3.flatten := by
  refine step (fun r => match r with
    | 2 => d7_5_3_2 | 3 => d7_5_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n7_5_3_2 ▸ t6_3_2.widen (by decide)
    · exact n7_5_3_3 ▸ t6_2_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c7_5_3_2
    · exact c7_5_3_3

theorem c8_8_3_2 : ∀ e ∈ d8_8_3_2, e.Ok 4 7 2 m8_8_3.flatten := by
  exact c8_8_3_2_0

theorem c8_8_3_3 : ∀ e ∈ d8_8_3_3, e.Ok 4 7 3 m8_8_3.flatten := by
  exact c8_8_3_3_0

theorem u8_8_3 : Listed 4 8 8 3 m8_8_3.flatten := by
  refine step (fun r => match r with
    | 2 => d8_8_3_2 | 3 => d8_8_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_8_3_2 ▸ t7_6_2.widen (by decide)
    · exact n8_8_3_3 ▸ t7_5_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_8_3_2
    · exact c8_8_3_3

theorem t8_8_3 : Listed 4 8 8 3 l8_8_3.flatten := u8_8_3.kill4 (by decide) f8_8_3

theorem c9_11_3_3 : ∀ e ∈ d9_11_3_3, e.Ok 4 8 3 m9_11_3.flatten := by
  exact (both c9_11_3_3_0
    c9_11_3_3_1)

theorem u9_11_3 : Listed 4 9 11 3 m9_11_3.flatten := by
  refine step (fun r => match r with
    | 3 => d9_11_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n9_11_3_3 ▸ t8_8_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c9_11_3_3

theorem t9_11_3 : Listed 4 9 11 3 l9_11_3.flatten := u9_11_3.kill4 (by decide) f9_11_3

theorem c7_5_2_2 : ∀ e ∈ d7_5_2_2, e.Ok 4 6 2 m7_5_2.flatten := by
  exact c7_5_2_2_0

theorem t7_5_2 : Listed 4 7 5 2 m7_5_2.flatten := by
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

theorem c6_1_1_1 : ∀ e ∈ d6_1_1_1, e.Ok 4 5 1 m6_1_1.flatten := by
  exact c6_1_1_1_0

theorem t6_1_1 : Listed 4 6 1 1 m6_1_1.flatten := by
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

theorem c7_4_3_2 : ∀ e ∈ d7_4_3_2, e.Ok 4 6 2 m7_4_3.flatten := by
  exact c7_4_3_2_0

theorem c7_4_3_3 : ∀ e ∈ d7_4_3_3, e.Ok 4 6 3 m7_4_3.flatten := by
  exact c7_4_3_3_0

theorem t7_4_3 : Listed 4 7 4 3 m7_4_3.flatten := by
  refine step (fun r => match r with
    | 2 => d7_4_3_2 | 3 => d7_4_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n7_4_3_2 ▸ t6_2_2.widen (by decide)
    · exact n7_4_3_3 ▸ t6_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c7_4_3_2
    · exact c7_4_3_3

theorem c8_7_3_2 : ∀ e ∈ d8_7_3_2, e.Ok 4 7 2 m8_7_3.flatten := by
  exact c8_7_3_2_0

theorem c8_7_3_3 : ∀ e ∈ d8_7_3_3, e.Ok 4 7 3 m8_7_3.flatten := by
  exact c8_7_3_3_0

theorem u8_7_3 : Listed 4 8 7 3 m8_7_3.flatten := by
  refine step (fun r => match r with
    | 2 => d8_7_3_2 | 3 => d8_7_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_7_3_2 ▸ t7_5_2.widen (by decide)
    · exact n8_7_3_3 ▸ t7_4_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_7_3_2
    · exact c8_7_3_3

theorem t8_7_3 : Listed 4 8 7 3 l8_7_3.flatten := u8_7_3.kill4 (by decide) f8_7_3

theorem c7_4_2_2 : ∀ e ∈ d7_4_2_2, e.Ok 4 6 2 m7_4_2.flatten := by
  exact c7_4_2_2_0

theorem t7_4_2 : Listed 4 7 4 2 m7_4_2.flatten := by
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

theorem c6_2_1_1 : ∀ e ∈ d6_2_1_1, e.Ok 4 5 1 m6_2_1.flatten := by
  exact c6_2_1_1_0

theorem t6_2_1 : Listed 4 6 2 1 m6_2_1.flatten := by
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

theorem c7_3_3_1 : ∀ e ∈ d7_3_3_1, e.Ok 4 6 1 m7_3_3.flatten := by
  exact c7_3_3_1_0

theorem c7_3_3_2 : ∀ e ∈ d7_3_3_2, e.Ok 4 6 2 m7_3_3.flatten := by
  exact c7_3_3_2_0

theorem t7_3_3 : Listed 4 7 3 3 m7_3_3.flatten := by
  refine step (fun r => match r with
    | 1 => d7_3_3_1 | 2 => d7_3_3_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n7_3_3_1 ▸ t6_2_1.widen (by decide)
    · exact n7_3_3_2 ▸ t6_1_1.widen (by decide)
    · exact low4_6 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c7_3_3_1
    · exact c7_3_3_2
    · simp

theorem c8_6_4_2 : ∀ e ∈ d8_6_4_2, e.Ok 4 7 2 m8_6_4.flatten := by
  exact c8_6_4_2_0

theorem c8_6_4_3 : ∀ e ∈ d8_6_4_3, e.Ok 4 7 3 m8_6_4.flatten := by
  exact c8_6_4_3_0

theorem u8_6_4 : Listed 4 8 6 4 m8_6_4.flatten := by
  refine step (fun r => match r with
    | 2 => d8_6_4_2 | 3 => d8_6_4_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_6_4_2 ▸ t7_4_2.widen (by decide)
    · exact n8_6_4_3 ▸ t7_3_3.widen (by decide)
    · exact low4_7 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_6_4_2
    · exact c8_6_4_3
    · simp

theorem t8_6_4 : Listed 4 8 6 4 l8_6_4.flatten := u8_6_4.kill4 (by decide) f8_6_4

theorem c9_10_4_3 : ∀ e ∈ d9_10_4_3, e.Ok 4 8 3 m9_10_4.flatten := by
  exact c9_10_4_3_0

theorem c9_10_4_4 : ∀ e ∈ d9_10_4_4, e.Ok 4 8 4 m9_10_4.flatten := by
  exact c9_10_4_4_0

theorem u9_10_4 : Listed 4 9 10 4 m9_10_4.flatten := by
  refine step (fun r => match r with
    | 3 => d9_10_4_3 | 4 => d9_10_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n9_10_4_3 ▸ t8_7_3.widen (by decide)
    · exact n9_10_4_4 ▸ t8_6_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c9_10_4_3
    · exact c9_10_4_4

theorem t9_10_4 : Listed 4 9 10 4 l9_10_4.flatten := u9_10_4.kill4 (by decide) f9_10_4

theorem c10_14_4_3 : ∀ e ∈ d10_14_4_3, e.Ok 4 9 3 m10_14_4.flatten := by
  exact (both (both c10_14_4_3_0
    c10_14_4_3_1)
    c10_14_4_3_2)

theorem c10_14_4_4 : ∀ e ∈ d10_14_4_4, e.Ok 4 9 4 m10_14_4.flatten := by
  exact (both (both (both (both c10_14_4_4_0
    c10_14_4_4_1)
    c10_14_4_4_2)
    c10_14_4_4_3)
    c10_14_4_4_4)

theorem u10_14_4 : Listed 4 10 14 4 m10_14_4.flatten := by
  refine step (fun r => match r with
    | 3 => d10_14_4_3 | 4 => d10_14_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n10_14_4_3 ▸ t9_11_3.widen (by decide)
    · exact n10_14_4_4 ▸ t9_10_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c10_14_4_3
    · exact c10_14_4_4

theorem t10_14_4 : Listed 4 10 14 4 l10_14_4.flatten := u10_14_4.kill4 (by decide) f10_14_4

theorem c11_18_4_4 : ∀ e ∈ d11_18_4_4, e.Ok 4 10 4 m11_18_4.flatten := by
  exact (both (both (both (both (both (both (both (both (both c11_18_4_4_0
    c11_18_4_4_1)
    c11_18_4_4_2)
    c11_18_4_4_3)
    c11_18_4_4_4)
    c11_18_4_4_5)
    c11_18_4_4_6)
    c11_18_4_4_7)
    c11_18_4_4_8)
    c11_18_4_4_9)

theorem u11_18_4 : Listed 4 11 18 4 m11_18_4.flatten := by
  refine step (fun r => match r with
    | 4 => d11_18_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n11_18_4_4 ▸ t10_14_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c11_18_4_4

theorem t11_18_4 : Listed 4 11 18 4 l11_18_4.flatten := u11_18_4.kill4 (by decide) f11_18_4

theorem c12_22_11_4 : ∀ e ∈ d12_22_11_4, e.Ok 4 11 4 m12_22_11.flatten := by
  exact c12_22_11_4_0

theorem t12_22_11 : Listed 4 12 22 11 m12_22_11.flatten := by
  refine step (fun r => match r with
    | 4 => d12_22_11_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n12_22_11_4 ▸ t11_18_4.widen (by decide)
    · exact low4_11 (by decide)
    · exact low4_11 (by decide)
    · exact low4_11 (by decide)
    · exact low4_11 (by decide)
    · exact low4_11 (by decide)
    · exact low4_11 (by decide)
    · exact low4_11 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c12_22_11_4
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp

theorem c6_3_3_1 : ∀ e ∈ d6_3_3_1, e.Ok 4 5 1 m6_3_3.flatten := by
  exact c6_3_3_1_0

theorem c6_3_3_2 : ∀ e ∈ d6_3_3_2, e.Ok 4 5 2 m6_3_3.flatten := by
  exact c6_3_3_2_0

theorem c6_3_3_3 : ∀ e ∈ d6_3_3_3, e.Ok 4 5 3 m6_3_3.flatten := by
  exact c6_3_3_3_0

theorem t6_3_3 : Listed 4 6 3 3 m6_3_3.flatten := by
  refine step (fun r => match r with
    | 1 => d6_3_3_1 | 2 => d6_3_3_2 | 3 => d6_3_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n6_3_3_1 ▸ t5_2_1.widen (by decide)
    · exact n6_3_3_2 ▸ t5_1_1.widen (by decide)
    · exact n6_3_3_3 ▸ t5_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c6_3_3_1
    · exact c6_3_3_2
    · exact c6_3_3_3

theorem c7_6_3_2 : ∀ e ∈ d7_6_3_2, e.Ok 4 6 2 m7_6_3.flatten := by
  exact c7_6_3_2_0

theorem c7_6_3_3 : ∀ e ∈ d7_6_3_3, e.Ok 4 6 3 m7_6_3.flatten := by
  exact c7_6_3_3_0

theorem u7_6_3 : Listed 4 7 6 3 m7_6_3.flatten := by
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

theorem t7_6_3 : Listed 4 7 6 3 l7_6_3.flatten := u7_6_3.kill4 (by decide) f7_6_3

theorem c8_9_3_3 : ∀ e ∈ d8_9_3_3, e.Ok 4 7 3 m8_9_3.flatten := by
  exact c8_9_3_3_0

theorem u8_9_3 : Listed 4 8 9 3 m8_9_3.flatten := by
  refine step (fun r => match r with
    | 3 => d8_9_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n8_9_3_3 ▸ t7_6_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c8_9_3_3

theorem t8_9_3 : Listed 4 8 9 3 l8_9_3.flatten := u8_9_3.kill4 (by decide) f8_9_3

theorem c9_12_3_3 : ∀ e ∈ d9_12_3_3, e.Ok 4 8 3 m9_12_3.flatten := by
  exact (both (both c9_12_3_3_0
    c9_12_3_3_1)
    c9_12_3_3_2)

theorem u9_12_3 : Listed 4 9 12 3 m9_12_3.flatten := by
  refine step (fun r => match r with
    | 3 => d9_12_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n9_12_3_3 ▸ t8_9_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c9_12_3_3

theorem t9_12_3 : Listed 4 9 12 3 l9_12_3.flatten := u9_12_3.kill4 (by decide) f9_12_3

theorem c8_7_4_2 : ∀ e ∈ d8_7_4_2, e.Ok 4 7 2 m8_7_4.flatten := by
  exact c8_7_4_2_0

theorem c8_7_4_3 : ∀ e ∈ d8_7_4_3, e.Ok 4 7 3 m8_7_4.flatten := by
  exact c8_7_4_3_0

theorem c8_7_4_4 : ∀ e ∈ d8_7_4_4, e.Ok 4 7 4 m8_7_4.flatten := by
  exact c8_7_4_4_0

theorem u8_7_4 : Listed 4 8 7 4 m8_7_4.flatten := by
  refine step (fun r => match r with
    | 2 => d8_7_4_2 | 3 => d8_7_4_3 | 4 => d8_7_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_7_4_2 ▸ t7_5_2.widen (by decide)
    · exact n8_7_4_3 ▸ t7_4_3.widen (by decide)
    · exact n8_7_4_4 ▸ t7_3_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_7_4_2
    · exact c8_7_4_3
    · exact c8_7_4_4

theorem t8_7_4 : Listed 4 8 7 4 l8_7_4.flatten := u8_7_4.kill4 (by decide) f8_7_4

theorem c9_11_4_3 : ∀ e ∈ d9_11_4_3, e.Ok 4 8 3 m9_11_4.flatten := by
  exact (both c9_11_4_3_0
    c9_11_4_3_1)

theorem c9_11_4_4 : ∀ e ∈ d9_11_4_4, e.Ok 4 8 4 m9_11_4.flatten := by
  exact (both c9_11_4_4_0
    c9_11_4_4_1)

theorem u9_11_4 : Listed 4 9 11 4 m9_11_4.flatten := by
  refine step (fun r => match r with
    | 3 => d9_11_4_3 | 4 => d9_11_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n9_11_4_3 ▸ t8_8_3.widen (by decide)
    · exact n9_11_4_4 ▸ t8_7_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c9_11_4_3
    · exact c9_11_4_4

theorem t9_11_4 : Listed 4 9 11 4 l9_11_4.flatten := u9_11_4.kill4 (by decide) f9_11_4

theorem c10_15_4_3 : ∀ e ∈ d10_15_4_3, e.Ok 4 9 3 m10_15_4.flatten := by
  exact (both (both (both c10_15_4_3_0
    c10_15_4_3_1)
    c10_15_4_3_2)
    c10_15_4_3_3)

theorem c10_15_4_4 : ∀ e ∈ d10_15_4_4, e.Ok 4 9 4 m10_15_4.flatten := by
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both c10_15_4_4_0
    c10_15_4_4_1)
    c10_15_4_4_2)
    c10_15_4_4_3)
    c10_15_4_4_4)
    c10_15_4_4_5)
    c10_15_4_4_6)
    c10_15_4_4_7)
    c10_15_4_4_8)
    c10_15_4_4_9)
    c10_15_4_4_10)
    c10_15_4_4_11)
    c10_15_4_4_12)
    c10_15_4_4_13)
    c10_15_4_4_14)
    c10_15_4_4_15)
    c10_15_4_4_16)
    c10_15_4_4_17)
    c10_15_4_4_18)
    c10_15_4_4_19)
    c10_15_4_4_20)
    c10_15_4_4_21)
    c10_15_4_4_22)
    c10_15_4_4_23)
    c10_15_4_4_24)
    c10_15_4_4_25)
    c10_15_4_4_26)
    c10_15_4_4_27)

theorem u10_15_4 : Listed 4 10 15 4 m10_15_4.flatten := by
  refine step (fun r => match r with
    | 3 => d10_15_4_3 | 4 => d10_15_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n10_15_4_3 ▸ t9_12_3.widen (by decide)
    · exact n10_15_4_4 ▸ t9_11_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c10_15_4_3
    · exact c10_15_4_4

theorem t10_15_4 : Listed 4 10 15 4 l10_15_4.flatten := u10_15_4.kill4 (by decide) f10_15_4

theorem c11_19_4_4 : ∀ e ∈ d11_19_4_4, e.Ok 4 10 4 m11_19_4.flatten := by
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both c11_19_4_4_0
    c11_19_4_4_1)
    c11_19_4_4_2)
    c11_19_4_4_3)
    c11_19_4_4_4)
    c11_19_4_4_5)
    c11_19_4_4_6)
    c11_19_4_4_7)
    c11_19_4_4_8)
    c11_19_4_4_9)
    c11_19_4_4_10)
    c11_19_4_4_11)
    c11_19_4_4_12)
    c11_19_4_4_13)
    c11_19_4_4_14)
    c11_19_4_4_15)
    c11_19_4_4_16)
    c11_19_4_4_17)
    c11_19_4_4_18)
    c11_19_4_4_19)
    c11_19_4_4_20)
    c11_19_4_4_21)
    c11_19_4_4_22)
    c11_19_4_4_23)
    c11_19_4_4_24)
    c11_19_4_4_25)
    c11_19_4_4_26)
    c11_19_4_4_27)
    c11_19_4_4_28)
    c11_19_4_4_29)
    c11_19_4_4_30)
    c11_19_4_4_31)
    c11_19_4_4_32)
    c11_19_4_4_33)
    c11_19_4_4_34)
    c11_19_4_4_35)
    c11_19_4_4_36)
    c11_19_4_4_37)
    c11_19_4_4_38)
    c11_19_4_4_39)
    c11_19_4_4_40)
    c11_19_4_4_41)
    c11_19_4_4_42)
    c11_19_4_4_43)
    c11_19_4_4_44)
    c11_19_4_4_45)
    c11_19_4_4_46)
    c11_19_4_4_47)
    c11_19_4_4_48)
    c11_19_4_4_49)
    c11_19_4_4_50)
    c11_19_4_4_51)
    c11_19_4_4_52)
    c11_19_4_4_53)
    c11_19_4_4_54)
    c11_19_4_4_55)
    c11_19_4_4_56)
    c11_19_4_4_57)
    c11_19_4_4_58)
    c11_19_4_4_59)
    c11_19_4_4_60)
    c11_19_4_4_61)
    c11_19_4_4_62)
    c11_19_4_4_63)
    c11_19_4_4_64)
    c11_19_4_4_65)
    c11_19_4_4_66)
    c11_19_4_4_67)
    c11_19_4_4_68)
    c11_19_4_4_69)
    c11_19_4_4_70)
    c11_19_4_4_71)
    c11_19_4_4_72)
    c11_19_4_4_73)
    c11_19_4_4_74)
    c11_19_4_4_75)
    c11_19_4_4_76)
    c11_19_4_4_77)
    c11_19_4_4_78)
    c11_19_4_4_79)
    c11_19_4_4_80)
    c11_19_4_4_81)
    c11_19_4_4_82)
    c11_19_4_4_83)
    c11_19_4_4_84)
    c11_19_4_4_85)
    c11_19_4_4_86)
    c11_19_4_4_87)
    c11_19_4_4_88)
    c11_19_4_4_89)
    c11_19_4_4_90)
    c11_19_4_4_91)
    c11_19_4_4_92)
    c11_19_4_4_93)
    c11_19_4_4_94)
    c11_19_4_4_95)
    c11_19_4_4_96)
    c11_19_4_4_97)
    c11_19_4_4_98)
    c11_19_4_4_99)
    c11_19_4_4_100)
    c11_19_4_4_101)
    c11_19_4_4_102)
    c11_19_4_4_103)
    c11_19_4_4_104)
    c11_19_4_4_105)
    c11_19_4_4_106)
    c11_19_4_4_107)
    c11_19_4_4_108)
    c11_19_4_4_109)
    c11_19_4_4_110)
    c11_19_4_4_111)
    c11_19_4_4_112)
    c11_19_4_4_113)
    c11_19_4_4_114)
    c11_19_4_4_115)
    c11_19_4_4_116)

theorem u11_19_4 : Listed 4 11 19 4 m11_19_4.flatten := by
  refine step (fun r => match r with
    | 4 => d11_19_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n11_19_4_4 ▸ t10_15_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c11_19_4_4

theorem t11_19_4 : Listed 4 11 19 4 l11_19_4.flatten := u11_19_4.kill4 (by decide) f11_19_4

theorem c9_10_3_3 : ∀ e ∈ d9_10_3_3, e.Ok 4 8 3 m9_10_3.flatten := by
  exact c9_10_3_3_0

theorem u9_10_3 : Listed 4 9 10 3 m9_10_3.flatten := by
  refine step (fun r => match r with
    | 3 => d9_10_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n9_10_3_3 ▸ t8_7_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c9_10_3_3

theorem t9_10_3 : Listed 4 9 10 3 l9_10_3.flatten := u9_10_3.kill4 (by decide) f9_10_3

theorem c8_7_2_2 : ∀ e ∈ d8_7_2_2, e.Ok 4 7 2 m8_7_2.flatten := by
  exact c8_7_2_2_0

theorem u8_7_2 : Listed 4 8 7 2 m8_7_2.flatten := by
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

theorem t8_7_2 : Listed 4 8 7 2 l8_7_2.flatten := u8_7_2.kill4 (by decide) f8_7_2

theorem c8_6_3_2 : ∀ e ∈ d8_6_3_2, e.Ok 4 7 2 m8_6_3.flatten := by
  exact c8_6_3_2_0

theorem c8_6_3_3 : ∀ e ∈ d8_6_3_3, e.Ok 4 7 3 m8_6_3.flatten := by
  exact c8_6_3_3_0

theorem u8_6_3 : Listed 4 8 6 3 m8_6_3.flatten := by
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

theorem t8_6_3 : Listed 4 8 6 3 l8_6_3.flatten := u8_6_3.kill4 (by decide) f8_6_3

theorem c7_3_2_1 : ∀ e ∈ d7_3_2_1, e.Ok 4 6 1 m7_3_2.flatten := by
  exact c7_3_2_1_0

theorem c7_3_2_2 : ∀ e ∈ d7_3_2_2, e.Ok 4 6 2 m7_3_2.flatten := by
  exact c7_3_2_2_0

theorem t7_3_2 : Listed 4 7 3 2 m7_3_2.flatten := by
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

theorem c8_5_4_2 : ∀ e ∈ d8_5_4_2, e.Ok 4 7 2 m8_5_4.flatten := by
  exact c8_5_4_2_0

theorem u8_5_4 : Listed 4 8 5 4 m8_5_4.flatten := by
  refine step (fun r => match r with
    | 2 => d8_5_4_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_5_4_2 ▸ t7_3_2.widen (by decide)
    · exact low4_7 (by decide)
    · exact low4_7 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_5_4_2
    · simp
    · simp

theorem t8_5_4 : Listed 4 8 5 4 l8_5_4.flatten := u8_5_4.kill4 (by decide) f8_5_4

theorem c9_9_4_2 : ∀ e ∈ d9_9_4_2, e.Ok 4 8 2 m9_9_4.flatten := by
  exact c9_9_4_2_0

theorem c9_9_4_3 : ∀ e ∈ d9_9_4_3, e.Ok 4 8 3 m9_9_4.flatten := by
  exact c9_9_4_3_0

theorem c9_9_4_4 : ∀ e ∈ d9_9_4_4, e.Ok 4 8 4 m9_9_4.flatten := by
  exact c9_9_4_4_0

theorem u9_9_4 : Listed 4 9 9 4 m9_9_4.flatten := by
  refine step (fun r => match r with
    | 2 => d9_9_4_2 | 3 => d9_9_4_3 | 4 => d9_9_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_9_4_2 ▸ t8_7_2.widen (by decide)
    · exact n9_9_4_3 ▸ t8_6_3.widen (by decide)
    · exact n9_9_4_4 ▸ t8_5_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_9_4_2
    · exact c9_9_4_3
    · exact c9_9_4_4

theorem t9_9_4 : Listed 4 9 9 4 l9_9_4.flatten := u9_9_4.kill4 (by decide) f9_9_4

theorem c8_6_2_2 : ∀ e ∈ d8_6_2_2, e.Ok 4 7 2 m8_6_2.flatten := by
  exact c8_6_2_2_0

theorem u8_6_2 : Listed 4 8 6 2 m8_6_2.flatten := by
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

theorem t8_6_2 : Listed 4 8 6 2 l8_6_2.flatten := u8_6_2.kill4 (by decide) f8_6_2

theorem c8_5_3_2 : ∀ e ∈ d8_5_3_2, e.Ok 4 7 2 m8_5_3.flatten := by
  exact c8_5_3_2_0

theorem u8_5_3 : Listed 4 8 5 3 m8_5_3.flatten := by
  refine step (fun r => match r with
    | 2 => d8_5_3_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n8_5_3_2 ▸ t7_3_2.widen (by decide)
    · exact low4_7 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c8_5_3_2
    · simp

theorem t8_5_3 : Listed 4 8 5 3 l8_5_3.flatten := u8_5_3.kill4 (by decide) f8_5_3

theorem c7_3_1_1 : ∀ e ∈ d7_3_1_1, e.Ok 4 6 1 m7_3_1.flatten := by
  exact c7_3_1_1_0

theorem t7_3_1 : Listed 4 7 3 1 m7_3_1.flatten := by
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

theorem c8_4_4_1 : ∀ e ∈ d8_4_4_1, e.Ok 4 7 1 m8_4_4.flatten := by
  exact c8_4_4_1_0

theorem t8_4_4 : Listed 4 8 4 4 m8_4_4.flatten := by
  refine step (fun r => match r with
    | 1 => d8_4_4_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n8_4_4_1 ▸ t7_3_1.widen (by decide)
    · exact low4_7 (by decide)
    · exact low4_7 (by decide)
    · exact low4_7 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c8_4_4_1
    · simp
    · simp
    · simp

theorem c9_8_5_2 : ∀ e ∈ d9_8_5_2, e.Ok 4 8 2 m9_8_5.flatten := by
  exact c9_8_5_2_0

theorem c9_8_5_3 : ∀ e ∈ d9_8_5_3, e.Ok 4 8 3 m9_8_5.flatten := by
  exact c9_8_5_3_0

theorem c9_8_5_4 : ∀ e ∈ d9_8_5_4, e.Ok 4 8 4 m9_8_5.flatten := by
  exact c9_8_5_4_0

theorem u9_8_5 : Listed 4 9 8 5 m9_8_5.flatten := by
  refine step (fun r => match r with
    | 2 => d9_8_5_2 | 3 => d9_8_5_3 | 4 => d9_8_5_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_8_5_2 ▸ t8_6_2.widen (by decide)
    · exact n9_8_5_3 ▸ t8_5_3.widen (by decide)
    · exact n9_8_5_4 ▸ t8_4_4.widen (by decide)
    · exact low4_8 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_8_5_2
    · exact c9_8_5_3
    · exact c9_8_5_4
    · simp

theorem t9_8_5 : Listed 4 9 8 5 l9_8_5.flatten := u9_8_5.kill4 (by decide) f9_8_5

theorem c10_13_5_3 : ∀ e ∈ d10_13_5_3, e.Ok 4 9 3 m10_13_5.flatten := by
  exact c10_13_5_3_0

theorem c10_13_5_4 : ∀ e ∈ d10_13_5_4, e.Ok 4 9 4 m10_13_5.flatten := by
  exact c10_13_5_4_0

theorem c10_13_5_5 : ∀ e ∈ d10_13_5_5, e.Ok 4 9 5 m10_13_5.flatten := by
  exact c10_13_5_5_0

theorem u10_13_5 : Listed 4 10 13 5 m10_13_5.flatten := by
  refine step (fun r => match r with
    | 3 => d10_13_5_3 | 4 => d10_13_5_4 | 5 => d10_13_5_5 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n10_13_5_3 ▸ t9_10_3.widen (by decide)
    · exact n10_13_5_4 ▸ t9_9_4.widen (by decide)
    · exact n10_13_5_5 ▸ t9_8_5.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c10_13_5_3
    · exact c10_13_5_4
    · exact c10_13_5_5

theorem t10_13_5 : Listed 4 10 13 5 l10_13_5.flatten := u10_13_5.kill4 (by decide) f10_13_5

theorem c11_18_5_4 : ∀ e ∈ d11_18_5_4, e.Ok 4 10 4 m11_18_5.flatten := by
  exact (both (both (both (both (both (both (both (both (both c11_18_5_4_0
    c11_18_5_4_1)
    c11_18_5_4_2)
    c11_18_5_4_3)
    c11_18_5_4_4)
    c11_18_5_4_5)
    c11_18_5_4_6)
    c11_18_5_4_7)
    c11_18_5_4_8)
    c11_18_5_4_9)

theorem c11_18_5_5 : ∀ e ∈ d11_18_5_5, e.Ok 4 10 5 m11_18_5.flatten := by
  exact (both c11_18_5_5_0
    c11_18_5_5_1)

theorem u11_18_5 : Listed 4 11 18 5 m11_18_5.flatten := by
  refine step (fun r => match r with
    | 4 => d11_18_5_4 | 5 => d11_18_5_5 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n11_18_5_4 ▸ t10_14_4.widen (by decide)
    · exact n11_18_5_5 ▸ t10_13_5.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c11_18_5_4
    · exact c11_18_5_5

theorem t11_18_5 : Listed 4 11 18 5 l11_18_5.flatten := u11_18_5.kill4 (by decide) f11_18_5

theorem c12_23_11_4 : ∀ e ∈ d12_23_11_4, e.Ok 4 11 4 m12_23_11.flatten := by
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both c12_23_11_4_0
    c12_23_11_4_1)
    c12_23_11_4_2)
    c12_23_11_4_3)
    c12_23_11_4_4)
    c12_23_11_4_5)
    c12_23_11_4_6)
    c12_23_11_4_7)
    c12_23_11_4_8)
    c12_23_11_4_9)
    c12_23_11_4_10)
    c12_23_11_4_11)
    c12_23_11_4_12)
    c12_23_11_4_13)
    c12_23_11_4_14)
    c12_23_11_4_15)
    c12_23_11_4_16)
    c12_23_11_4_17)
    c12_23_11_4_18)
    c12_23_11_4_19)
    c12_23_11_4_20)
    c12_23_11_4_21)
    c12_23_11_4_22)
    c12_23_11_4_23)
    c12_23_11_4_24)

theorem c12_23_11_5 : ∀ e ∈ d12_23_11_5, e.Ok 4 11 5 m12_23_11.flatten := by
  exact (both (both (both (both c12_23_11_5_0
    c12_23_11_5_1)
    c12_23_11_5_2)
    c12_23_11_5_3)
    c12_23_11_5_4)

theorem u12_23_11 : Listed 4 12 23 11 m12_23_11.flatten := by
  refine step (fun r => match r with
    | 4 => d12_23_11_4 | 5 => d12_23_11_5 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n12_23_11_4 ▸ t11_19_4.widen (by decide)
    · exact n12_23_11_5 ▸ t11_18_5.widen (by decide)
    · exact low4_11 (by decide)
    · exact low4_11 (by decide)
    · exact low4_11 (by decide)
    · exact low4_11 (by decide)
    · exact low4_11 (by decide)
    · exact low4_11 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c12_23_11_4
    · exact c12_23_11_5
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp

theorem t12_23_11 : Listed 4 12 23 11 l12_23_11.flatten := u12_23_11.kill4 (by decide) f12_23_11


end ContactProofs.Enum.S4_12
