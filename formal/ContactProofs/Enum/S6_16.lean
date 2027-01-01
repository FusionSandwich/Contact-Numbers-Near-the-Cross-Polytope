/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S6_16Check1
import ContactProofs.Enum.S6_16Check2
import ContactProofs.Enum.S6_16Check3
import ContactProofs.Enum.S6_16Check4
import ContactProofs.Enum.S6_16Check5
import ContactProofs.Enum.S6_16Check6
import ContactProofs.Enum.S6_16Check7
import ContactProofs.Enum.S6_16Check8
import ContactProofs.Enum.S6_16Check9
import ContactProofs.Enum.S6_16Check10
import ContactProofs.Enum.S6_16Check11
import ContactProofs.Enum.S6_16Check12

/-! The graph search in dimension 6. -/

set_option maxRecDepth 100000
namespace ContactProofs.Enum.S6_16

theorem t4_0_0 : Listed 6 4 0 0 m4_0_0.flatten := listed_zero (by decide +kernel)

theorem both {α : Type} {A B : List α} {P : α → Prop} (h : ∀ e ∈ A, P e) (g : ∀ e ∈ B, P e) :
    ∀ e ∈ A ++ B, P e :=
  fun e he => (List.mem_append.1 he).elim (h e) (g e)

theorem c5_1_1_1 : ∀ e ∈ d5_1_1_1, e.Ok 6 4 1 m5_1_1.flatten := by
  exact c5_1_1_1_0

theorem t5_1_1 : Listed 6 5 1 1 m5_1_1.flatten := by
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

theorem c6_2_1_1 : ∀ e ∈ d6_2_1_1, e.Ok 6 5 1 m6_2_1.flatten := by
  exact c6_2_1_1_0

theorem t6_2_1 : Listed 6 6 2 1 m6_2_1.flatten := by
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

theorem t5_0_0 : Listed 6 5 0 0 m5_0_0.flatten := listed_zero (by decide +kernel)

theorem c6_1_1_1 : ∀ e ∈ d6_1_1_1, e.Ok 6 5 1 m6_1_1.flatten := by
  exact c6_1_1_1_0

theorem t6_1_1 : Listed 6 6 1 1 m6_1_1.flatten := by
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

theorem c7_3_2_1 : ∀ e ∈ d7_3_2_1, e.Ok 6 6 1 m7_3_2.flatten := by
  exact c7_3_2_1_0

theorem c7_3_2_2 : ∀ e ∈ d7_3_2_2, e.Ok 6 6 2 m7_3_2.flatten := by
  exact c7_3_2_2_0

theorem t7_3_2 : Listed 6 7 3 2 m7_3_2.flatten := by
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

theorem c8_5_2_2 : ∀ e ∈ d8_5_2_2, e.Ok 6 7 2 m8_5_2.flatten := by
  exact c8_5_2_2_0

theorem t8_5_2 : Listed 6 8 5 2 m8_5_2.flatten := by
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

theorem c9_7_2_2 : ∀ e ∈ d9_7_2_2, e.Ok 6 8 2 m9_7_2.flatten := by
  exact c9_7_2_2_0

theorem t9_7_2 : Listed 6 9 7 2 m9_7_2.flatten := by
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

theorem c7_3_1_1 : ∀ e ∈ d7_3_1_1, e.Ok 6 6 1 m7_3_1.flatten := by
  exact c7_3_1_1_0

theorem t7_3_1 : Listed 6 7 3 1 m7_3_1.flatten := by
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

theorem t6_0_0 : Listed 6 6 0 0 m6_0_0.flatten := listed_zero (by decide +kernel)

theorem c7_2_2_1 : ∀ e ∈ d7_2_2_1, e.Ok 6 6 1 m7_2_2.flatten := by
  exact c7_2_2_1_0

theorem c7_2_2_2 : ∀ e ∈ d7_2_2_2, e.Ok 6 6 2 m7_2_2.flatten := by
  exact c7_2_2_2_0

theorem t7_2_2 : Listed 6 7 2 2 m7_2_2.flatten := by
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

theorem c8_4_2_1 : ∀ e ∈ d8_4_2_1, e.Ok 6 7 1 m8_4_2.flatten := by
  exact c8_4_2_1_0

theorem c8_4_2_2 : ∀ e ∈ d8_4_2_2, e.Ok 6 7 2 m8_4_2.flatten := by
  exact c8_4_2_2_0

theorem t8_4_2 : Listed 6 8 4 2 m8_4_2.flatten := by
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

theorem c7_2_1_1 : ∀ e ∈ d7_2_1_1, e.Ok 6 6 1 m7_2_1.flatten := by
  exact c7_2_1_1_0

theorem t7_2_1 : Listed 6 7 2 1 m7_2_1.flatten := by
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

theorem c7_1_1_1 : ∀ e ∈ d7_1_1_1, e.Ok 6 6 1 m7_1_1.flatten := by
  exact c7_1_1_1_0

theorem t7_1_1 : Listed 6 7 1 1 m7_1_1.flatten := by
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

theorem t7_0_0 : Listed 6 7 0 0 m7_0_0.flatten := listed_zero (by decide +kernel)

theorem c8_3_3_1 : ∀ e ∈ d8_3_3_1, e.Ok 6 7 1 m8_3_3.flatten := by
  exact c8_3_3_1_0

theorem c8_3_3_2 : ∀ e ∈ d8_3_3_2, e.Ok 6 7 2 m8_3_3.flatten := by
  exact c8_3_3_2_0

theorem c8_3_3_3 : ∀ e ∈ d8_3_3_3, e.Ok 6 7 3 m8_3_3.flatten := by
  exact c8_3_3_3_0

theorem t8_3_3 : Listed 6 8 3 3 m8_3_3.flatten := by
  refine step (fun r => match r with
    | 1 => d8_3_3_1 | 2 => d8_3_3_2 | 3 => d8_3_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n8_3_3_1 ▸ t7_2_1.widen (by decide)
    · exact n8_3_3_2 ▸ t7_1_1.widen (by decide)
    · exact n8_3_3_3 ▸ t7_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c8_3_3_1
    · exact c8_3_3_2
    · exact c8_3_3_3

theorem c9_6_3_2 : ∀ e ∈ d9_6_3_2, e.Ok 6 8 2 m9_6_3.flatten := by
  exact c9_6_3_2_0

theorem c9_6_3_3 : ∀ e ∈ d9_6_3_3, e.Ok 6 8 3 m9_6_3.flatten := by
  exact c9_6_3_3_0

theorem u9_6_3 : Listed 6 9 6 3 m9_6_3.flatten := by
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

theorem t9_6_3 : Listed 6 9 6 3 l9_6_3.flatten := u9_6_3.kill f9_6_3

theorem c10_9_3_2 : ∀ e ∈ d10_9_3_2, e.Ok 6 9 2 m10_9_3.flatten := by
  exact c10_9_3_2_0

theorem c10_9_3_3 : ∀ e ∈ d10_9_3_3, e.Ok 6 9 3 m10_9_3.flatten := by
  exact (both (both c10_9_3_3_0
    c10_9_3_3_1)
    c10_9_3_3_2)

theorem u10_9_3 : Listed 6 10 9 3 m10_9_3.flatten := by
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

theorem t10_9_3 : Listed 6 10 9 3 l10_9_3.flatten := u10_9_3.kill f10_9_3

theorem c11_12_3_3 : ∀ e ∈ d11_12_3_3, e.Ok 6 10 3 m11_12_3.flatten := by
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both c11_12_3_3_0
    c11_12_3_3_1)
    c11_12_3_3_2)
    c11_12_3_3_3)
    c11_12_3_3_4)
    c11_12_3_3_5)
    c11_12_3_3_6)
    c11_12_3_3_7)
    c11_12_3_3_8)
    c11_12_3_3_9)
    c11_12_3_3_10)
    c11_12_3_3_11)
    c11_12_3_3_12)
    c11_12_3_3_13)
    c11_12_3_3_14)
    c11_12_3_3_15)
    c11_12_3_3_16)
    c11_12_3_3_17)
    c11_12_3_3_18)

theorem u11_12_3 : Listed 6 11 12 3 m11_12_3.flatten := by
  refine step (fun r => match r with
    | 3 => d11_12_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n11_12_3_3 ▸ t10_9_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c11_12_3_3

theorem t11_12_3 : Listed 6 11 12 3 l11_12_3.flatten := u11_12_3.kill f11_12_3

theorem c12_15_3_3 : ∀ e ∈ d12_15_3_3, e.Ok 6 11 3 m12_15_3.flatten := by
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both c12_15_3_3_0
    c12_15_3_3_1)
    c12_15_3_3_2)
    c12_15_3_3_3)
    c12_15_3_3_4)
    c12_15_3_3_5)
    c12_15_3_3_6)
    c12_15_3_3_7)
    c12_15_3_3_8)
    c12_15_3_3_9)
    c12_15_3_3_10)
    c12_15_3_3_11)
    c12_15_3_3_12)
    c12_15_3_3_13)
    c12_15_3_3_14)
    c12_15_3_3_15)
    c12_15_3_3_16)
    c12_15_3_3_17)
    c12_15_3_3_18)
    c12_15_3_3_19)
    c12_15_3_3_20)
    c12_15_3_3_21)
    c12_15_3_3_22)
    c12_15_3_3_23)
    c12_15_3_3_24)
    c12_15_3_3_25)
    c12_15_3_3_26)
    c12_15_3_3_27)
    c12_15_3_3_28)
    c12_15_3_3_29)
    c12_15_3_3_30)
    c12_15_3_3_31)
    c12_15_3_3_32)
    c12_15_3_3_33)
    c12_15_3_3_34)
    c12_15_3_3_35)
    c12_15_3_3_36)
    c12_15_3_3_37)
    c12_15_3_3_38)
    c12_15_3_3_39)

theorem u12_15_3 : Listed 6 12 15 3 m12_15_3.flatten := by
  refine step (fun r => match r with
    | 3 => d12_15_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n12_15_3_3 ▸ t11_12_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c12_15_3_3

theorem t12_15_3 : Listed 6 12 15 3 l12_15_3.flatten := u12_15_3.kill f12_15_3

theorem c10_9_2_2 : ∀ e ∈ d10_9_2_2, e.Ok 6 9 2 m10_9_2.flatten := by
  exact c10_9_2_2_0

theorem u10_9_2 : Listed 6 10 9 2 m10_9_2.flatten := by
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

theorem t10_9_2 : Listed 6 10 9 2 l10_9_2.flatten := u10_9_2.kill f10_9_2

theorem c9_6_2_2 : ∀ e ∈ d9_6_2_2, e.Ok 6 8 2 m9_6_2.flatten := by
  exact c9_6_2_2_0

theorem t9_6_2 : Listed 6 9 6 2 m9_6_2.flatten := by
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

theorem c8_3_2_1 : ∀ e ∈ d8_3_2_1, e.Ok 6 7 1 m8_3_2.flatten := by
  exact c8_3_2_1_0

theorem c8_3_2_2 : ∀ e ∈ d8_3_2_2, e.Ok 6 7 2 m8_3_2.flatten := by
  exact c8_3_2_2_0

theorem t8_3_2 : Listed 6 8 3 2 m8_3_2.flatten := by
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

theorem c8_2_2_1 : ∀ e ∈ d8_2_2_1, e.Ok 6 7 1 m8_2_2.flatten := by
  exact c8_2_2_1_0

theorem c8_2_2_2 : ∀ e ∈ d8_2_2_2, e.Ok 6 7 2 m8_2_2.flatten := by
  exact c8_2_2_2_0

theorem t8_2_2 : Listed 6 8 2 2 m8_2_2.flatten := by
  refine step (fun r => match r with
    | 1 => d8_2_2_1 | 2 => d8_2_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n8_2_2_1 ▸ t7_1_1.widen (by decide)
    · exact n8_2_2_2 ▸ t7_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c8_2_2_1
    · exact c8_2_2_2

theorem c9_5_3_2 : ∀ e ∈ d9_5_3_2, e.Ok 6 8 2 m9_5_3.flatten := by
  exact c9_5_3_2_0

theorem c9_5_3_3 : ∀ e ∈ d9_5_3_3, e.Ok 6 8 3 m9_5_3.flatten := by
  exact c9_5_3_3_0

theorem t9_5_3 : Listed 6 9 5 3 m9_5_3.flatten := by
  refine step (fun r => match r with
    | 2 => d9_5_3_2 | 3 => d9_5_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n9_5_3_2 ▸ t8_3_2.widen (by decide)
    · exact n9_5_3_3 ▸ t8_2_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c9_5_3_2
    · exact c9_5_3_3

theorem c10_8_3_2 : ∀ e ∈ d10_8_3_2, e.Ok 6 9 2 m10_8_3.flatten := by
  exact c10_8_3_2_0

theorem c10_8_3_3 : ∀ e ∈ d10_8_3_3, e.Ok 6 9 3 m10_8_3.flatten := by
  exact (both c10_8_3_3_0
    c10_8_3_3_1)

theorem u10_8_3 : Listed 6 10 8 3 m10_8_3.flatten := by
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

theorem t10_8_3 : Listed 6 10 8 3 l10_8_3.flatten := u10_8_3.kill f10_8_3

theorem c11_11_3_2 : ∀ e ∈ d11_11_3_2, e.Ok 6 10 2 m11_11_3.flatten := by
  exact c11_11_3_2_0

theorem c11_11_3_3 : ∀ e ∈ d11_11_3_3, e.Ok 6 10 3 m11_11_3.flatten := by
  exact (both (both (both (both (both (both c11_11_3_3_0
    c11_11_3_3_1)
    c11_11_3_3_2)
    c11_11_3_3_3)
    c11_11_3_3_4)
    c11_11_3_3_5)
    c11_11_3_3_6)

theorem u11_11_3 : Listed 6 11 11 3 m11_11_3.flatten := by
  refine step (fun r => match r with
    | 2 => d11_11_3_2 | 3 => d11_11_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n11_11_3_2 ▸ t10_9_2.widen (by decide)
    · exact n11_11_3_3 ▸ t10_8_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c11_11_3_2
    · exact c11_11_3_3

theorem t11_11_3 : Listed 6 11 11 3 l11_11_3.flatten := u11_11_3.kill f11_11_3

theorem c10_8_2_2 : ∀ e ∈ d10_8_2_2, e.Ok 6 9 2 m10_8_2.flatten := by
  exact c10_8_2_2_0

theorem u10_8_2 : Listed 6 10 8 2 m10_8_2.flatten := by
  refine step (fun r => match r with
    | 2 => d10_8_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_8_2_2 ▸ t9_6_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_8_2_2

theorem t10_8_2 : Listed 6 10 8 2 l10_8_2.flatten := u10_8_2.kill f10_8_2

theorem c9_5_2_2 : ∀ e ∈ d9_5_2_2, e.Ok 6 8 2 m9_5_2.flatten := by
  exact c9_5_2_2_0

theorem t9_5_2 : Listed 6 9 5 2 m9_5_2.flatten := by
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

theorem c8_3_1_1 : ∀ e ∈ d8_3_1_1, e.Ok 6 7 1 m8_3_1.flatten := by
  exact c8_3_1_1_0

theorem t8_3_1 : Listed 6 8 3 1 m8_3_1.flatten := by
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

theorem c8_1_1_1 : ∀ e ∈ d8_1_1_1, e.Ok 6 7 1 m8_1_1.flatten := by
  exact c8_1_1_1_0

theorem t8_1_1 : Listed 6 8 1 1 m8_1_1.flatten := by
  refine step (fun r => match r with
    | 1 => d8_1_1_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n8_1_1_1 ▸ t7_0_0.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c8_1_1_1

theorem c9_4_3_1 : ∀ e ∈ d9_4_3_1, e.Ok 6 8 1 m9_4_3.flatten := by
  exact c9_4_3_1_0

theorem c9_4_3_2 : ∀ e ∈ d9_4_3_2, e.Ok 6 8 2 m9_4_3.flatten := by
  exact c9_4_3_2_0

theorem c9_4_3_3 : ∀ e ∈ d9_4_3_3, e.Ok 6 8 3 m9_4_3.flatten := by
  exact c9_4_3_3_0

theorem t9_4_3 : Listed 6 9 4 3 m9_4_3.flatten := by
  refine step (fun r => match r with
    | 1 => d9_4_3_1 | 2 => d9_4_3_2 | 3 => d9_4_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n9_4_3_1 ▸ t8_3_1.widen (by decide)
    · exact n9_4_3_2 ▸ t8_2_2.widen (by decide)
    · exact n9_4_3_3 ▸ t8_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c9_4_3_1
    · exact c9_4_3_2
    · exact c9_4_3_3

theorem c10_7_3_2 : ∀ e ∈ d10_7_3_2, e.Ok 6 9 2 m10_7_3.flatten := by
  exact c10_7_3_2_0

theorem c10_7_3_3 : ∀ e ∈ d10_7_3_3, e.Ok 6 9 3 m10_7_3.flatten := by
  exact c10_7_3_3_0

theorem u10_7_3 : Listed 6 10 7 3 m10_7_3.flatten := by
  refine step (fun r => match r with
    | 2 => d10_7_3_2 | 3 => d10_7_3_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_7_3_2 ▸ t9_5_2.widen (by decide)
    · exact n10_7_3_3 ▸ t9_4_3.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_7_3_2
    · exact c10_7_3_3

theorem t10_7_3 : Listed 6 10 7 3 l10_7_3.flatten := u10_7_3.kill f10_7_3

theorem c9_4_2_1 : ∀ e ∈ d9_4_2_1, e.Ok 6 8 1 m9_4_2.flatten := by
  exact c9_4_2_1_0

theorem c9_4_2_2 : ∀ e ∈ d9_4_2_2, e.Ok 6 8 2 m9_4_2.flatten := by
  exact c9_4_2_2_0

theorem t9_4_2 : Listed 6 9 4 2 m9_4_2.flatten := by
  refine step (fun r => match r with
    | 1 => d9_4_2_1 | 2 => d9_4_2_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n9_4_2_1 ▸ t8_3_1.widen (by decide)
    · exact n9_4_2_2 ▸ t8_2_2.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c9_4_2_1
    · exact c9_4_2_2

theorem c8_2_1_1 : ∀ e ∈ d8_2_1_1, e.Ok 6 7 1 m8_2_1.flatten := by
  exact c8_2_1_1_0

theorem t8_2_1 : Listed 6 8 2 1 m8_2_1.flatten := by
  refine step (fun r => match r with
    | 1 => d8_2_1_1 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n8_2_1_1 ▸ t7_1_1.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c8_2_1_1

theorem c9_3_3_1 : ∀ e ∈ d9_3_3_1, e.Ok 6 8 1 m9_3_3.flatten := by
  exact c9_3_3_1_0

theorem c9_3_3_2 : ∀ e ∈ d9_3_3_2, e.Ok 6 8 2 m9_3_3.flatten := by
  exact c9_3_3_2_0

theorem t9_3_3 : Listed 6 9 3 3 m9_3_3.flatten := by
  refine step (fun r => match r with
    | 1 => d9_3_3_1 | 2 => d9_3_3_2 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact n9_3_3_1 ▸ t8_2_1.widen (by decide)
    · exact n9_3_3_2 ▸ t8_1_1.widen (by decide)
    · exact low6_8 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · exact c9_3_3_1
    · exact c9_3_3_2
    · simp

theorem c10_6_4_2 : ∀ e ∈ d10_6_4_2, e.Ok 6 9 2 m10_6_4.flatten := by
  exact c10_6_4_2_0

theorem c10_6_4_3 : ∀ e ∈ d10_6_4_3, e.Ok 6 9 3 m10_6_4.flatten := by
  exact c10_6_4_3_0

theorem u10_6_4 : Listed 6 10 6 4 m10_6_4.flatten := by
  refine step (fun r => match r with
    | 2 => d10_6_4_2 | 3 => d10_6_4_3 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n10_6_4_2 ▸ t9_4_2.widen (by decide)
    · exact n10_6_4_3 ▸ t9_3_3.widen (by decide)
    · exact low6_9 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c10_6_4_2
    · exact c10_6_4_3
    · simp

theorem t10_6_4 : Listed 6 10 6 4 l10_6_4.flatten := u10_6_4.kill f10_6_4

theorem c11_10_4_2 : ∀ e ∈ d11_10_4_2, e.Ok 6 10 2 m11_10_4.flatten := by
  exact c11_10_4_2_0

theorem c11_10_4_3 : ∀ e ∈ d11_10_4_3, e.Ok 6 10 3 m11_10_4.flatten := by
  exact (both (both c11_10_4_3_0
    c11_10_4_3_1)
    c11_10_4_3_2)

theorem c11_10_4_4 : ∀ e ∈ d11_10_4_4, e.Ok 6 10 4 m11_10_4.flatten := by
  exact (both c11_10_4_4_0
    c11_10_4_4_1)

theorem u11_10_4 : Listed 6 11 10 4 m11_10_4.flatten := by
  refine step (fun r => match r with
    | 2 => d11_10_4_2 | 3 => d11_10_4_3 | 4 => d11_10_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact n11_10_4_2 ▸ t10_8_2.widen (by decide)
    · exact n11_10_4_3 ▸ t10_7_3.widen (by decide)
    · exact n11_10_4_4 ▸ t10_6_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · exact c11_10_4_2
    · exact c11_10_4_3
    · exact c11_10_4_4

theorem t11_10_4 : Listed 6 11 10 4 l11_10_4.flatten := u11_10_4.kill f11_10_4

theorem c12_14_4_3 : ∀ e ∈ d12_14_4_3, e.Ok 6 11 3 m12_14_4.flatten := by
  exact (both (both (both (both (both (both (both (both (both (both (both (both c12_14_4_3_0
    c12_14_4_3_1)
    c12_14_4_3_2)
    c12_14_4_3_3)
    c12_14_4_3_4)
    c12_14_4_3_5)
    c12_14_4_3_6)
    c12_14_4_3_7)
    c12_14_4_3_8)
    c12_14_4_3_9)
    c12_14_4_3_10)
    c12_14_4_3_11)
    c12_14_4_3_12)

theorem c12_14_4_4 : ∀ e ∈ d12_14_4_4, e.Ok 6 11 4 m12_14_4.flatten := by
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both c12_14_4_4_0
    c12_14_4_4_1)
    c12_14_4_4_2)
    c12_14_4_4_3)
    c12_14_4_4_4)
    c12_14_4_4_5)
    c12_14_4_4_6)
    c12_14_4_4_7)
    c12_14_4_4_8)
    c12_14_4_4_9)
    c12_14_4_4_10)
    c12_14_4_4_11)
    c12_14_4_4_12)
    c12_14_4_4_13)
    c12_14_4_4_14)
    c12_14_4_4_15)
    c12_14_4_4_16)
    c12_14_4_4_17)
    c12_14_4_4_18)

theorem u12_14_4 : Listed 6 12 14 4 m12_14_4.flatten := by
  refine step (fun r => match r with
    | 3 => d12_14_4_3 | 4 => d12_14_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n12_14_4_3 ▸ t11_11_3.widen (by decide)
    · exact n12_14_4_4 ▸ t11_10_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c12_14_4_3
    · exact c12_14_4_4

theorem t12_14_4 : Listed 6 12 14 4 l12_14_4.flatten := u12_14_4.kill f12_14_4

theorem c13_18_4_3 : ∀ e ∈ d13_18_4_3, e.Ok 6 12 3 m13_18_4.flatten := by
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both c13_18_4_3_0
    c13_18_4_3_1)
    c13_18_4_3_2)
    c13_18_4_3_3)
    c13_18_4_3_4)
    c13_18_4_3_5)
    c13_18_4_3_6)
    c13_18_4_3_7)
    c13_18_4_3_8)
    c13_18_4_3_9)
    c13_18_4_3_10)
    c13_18_4_3_11)
    c13_18_4_3_12)
    c13_18_4_3_13)
    c13_18_4_3_14)
    c13_18_4_3_15)
    c13_18_4_3_16)
    c13_18_4_3_17)
    c13_18_4_3_18)
    c13_18_4_3_19)
    c13_18_4_3_20)
    c13_18_4_3_21)
    c13_18_4_3_22)
    c13_18_4_3_23)
    c13_18_4_3_24)
    c13_18_4_3_25)
    c13_18_4_3_26)

theorem c13_18_4_4 : ∀ e ∈ d13_18_4_4, e.Ok 6 12 4 m13_18_4.flatten := by
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both c13_18_4_4_0
    c13_18_4_4_1)
    c13_18_4_4_2)
    c13_18_4_4_3)
    c13_18_4_4_4)
    c13_18_4_4_5)
    c13_18_4_4_6)
    c13_18_4_4_7)
    c13_18_4_4_8)
    c13_18_4_4_9)
    c13_18_4_4_10)
    c13_18_4_4_11)
    c13_18_4_4_12)
    c13_18_4_4_13)
    c13_18_4_4_14)
    c13_18_4_4_15)
    c13_18_4_4_16)
    c13_18_4_4_17)
    c13_18_4_4_18)
    c13_18_4_4_19)
    c13_18_4_4_20)
    c13_18_4_4_21)
    c13_18_4_4_22)
    c13_18_4_4_23)
    c13_18_4_4_24)
    c13_18_4_4_25)
    c13_18_4_4_26)
    c13_18_4_4_27)
    c13_18_4_4_28)
    c13_18_4_4_29)
    c13_18_4_4_30)
    c13_18_4_4_31)
    c13_18_4_4_32)
    c13_18_4_4_33)
    c13_18_4_4_34)
    c13_18_4_4_35)
    c13_18_4_4_36)
    c13_18_4_4_37)
    c13_18_4_4_38)
    c13_18_4_4_39)
    c13_18_4_4_40)
    c13_18_4_4_41)
    c13_18_4_4_42)
    c13_18_4_4_43)
    c13_18_4_4_44)
    c13_18_4_4_45)
    c13_18_4_4_46)
    c13_18_4_4_47)
    c13_18_4_4_48)
    c13_18_4_4_49)
    c13_18_4_4_50)
    c13_18_4_4_51)
    c13_18_4_4_52)
    c13_18_4_4_53)
    c13_18_4_4_54)
    c13_18_4_4_55)
    c13_18_4_4_56)
    c13_18_4_4_57)
    c13_18_4_4_58)
    c13_18_4_4_59)
    c13_18_4_4_60)
    c13_18_4_4_61)
    c13_18_4_4_62)
    c13_18_4_4_63)
    c13_18_4_4_64)
    c13_18_4_4_65)
    c13_18_4_4_66)
    c13_18_4_4_67)
    c13_18_4_4_68)
    c13_18_4_4_69)
    c13_18_4_4_70)
    c13_18_4_4_71)
    c13_18_4_4_72)
    c13_18_4_4_73)
    c13_18_4_4_74)
    c13_18_4_4_75)
    c13_18_4_4_76)
    c13_18_4_4_77)
    c13_18_4_4_78)
    c13_18_4_4_79)
    c13_18_4_4_80)
    c13_18_4_4_81)
    c13_18_4_4_82)
    c13_18_4_4_83)
    c13_18_4_4_84)
    c13_18_4_4_85)
    c13_18_4_4_86)
    c13_18_4_4_87)
    c13_18_4_4_88)
    c13_18_4_4_89)
    c13_18_4_4_90)
    c13_18_4_4_91)
    c13_18_4_4_92)
    c13_18_4_4_93)
    c13_18_4_4_94)
    c13_18_4_4_95)
    c13_18_4_4_96)
    c13_18_4_4_97)
    c13_18_4_4_98)
    c13_18_4_4_99)
    c13_18_4_4_100)
    c13_18_4_4_101)
    c13_18_4_4_102)
    c13_18_4_4_103)
    c13_18_4_4_104)
    c13_18_4_4_105)
    c13_18_4_4_106)
    c13_18_4_4_107)
    c13_18_4_4_108)
    c13_18_4_4_109)
    c13_18_4_4_110)
    c13_18_4_4_111)
    c13_18_4_4_112)
    c13_18_4_4_113)
    c13_18_4_4_114)
    c13_18_4_4_115)
    c13_18_4_4_116)
    c13_18_4_4_117)
    c13_18_4_4_118)
    c13_18_4_4_119)
    c13_18_4_4_120)
    c13_18_4_4_121)
    c13_18_4_4_122)
    c13_18_4_4_123)

theorem u13_18_4 : Listed 6 13 18 4 m13_18_4.flatten := by
  refine step (fun r => match r with
    | 3 => d13_18_4_3 | 4 => d13_18_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact n13_18_4_3 ▸ t12_15_3.widen (by decide)
    · exact n13_18_4_4 ▸ t12_14_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · exact c13_18_4_3
    · exact c13_18_4_4

theorem t13_18_4 : Listed 6 13 18 4 l13_18_4.flatten := u13_18_4.kill f13_18_4

theorem c14_22_4_4 : ∀ e ∈ d14_22_4_4, e.Ok 6 13 4 m14_22_4.flatten := by
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both c14_22_4_4_0
    c14_22_4_4_1)
    c14_22_4_4_2)
    c14_22_4_4_3)
    c14_22_4_4_4)
    c14_22_4_4_5)
    c14_22_4_4_6)
    c14_22_4_4_7)
    c14_22_4_4_8)
    c14_22_4_4_9)
    c14_22_4_4_10)
    c14_22_4_4_11)
    c14_22_4_4_12)
    c14_22_4_4_13)
    c14_22_4_4_14)
    c14_22_4_4_15)
    c14_22_4_4_16)
    c14_22_4_4_17)
    c14_22_4_4_18)
    c14_22_4_4_19)
    c14_22_4_4_20)
    c14_22_4_4_21)
    c14_22_4_4_22)
    c14_22_4_4_23)
    c14_22_4_4_24)
    c14_22_4_4_25)
    c14_22_4_4_26)
    c14_22_4_4_27)
    c14_22_4_4_28)
    c14_22_4_4_29)
    c14_22_4_4_30)
    c14_22_4_4_31)
    c14_22_4_4_32)
    c14_22_4_4_33)
    c14_22_4_4_34)
    c14_22_4_4_35)
    c14_22_4_4_36)
    c14_22_4_4_37)
    c14_22_4_4_38)
    c14_22_4_4_39)
    c14_22_4_4_40)
    c14_22_4_4_41)
    c14_22_4_4_42)
    c14_22_4_4_43)
    c14_22_4_4_44)
    c14_22_4_4_45)
    c14_22_4_4_46)
    c14_22_4_4_47)
    c14_22_4_4_48)
    c14_22_4_4_49)
    c14_22_4_4_50)
    c14_22_4_4_51)
    c14_22_4_4_52)
    c14_22_4_4_53)
    c14_22_4_4_54)
    c14_22_4_4_55)
    c14_22_4_4_56)
    c14_22_4_4_57)
    c14_22_4_4_58)
    c14_22_4_4_59)
    c14_22_4_4_60)
    c14_22_4_4_61)
    c14_22_4_4_62)
    c14_22_4_4_63)
    c14_22_4_4_64)
    c14_22_4_4_65)
    c14_22_4_4_66)
    c14_22_4_4_67)
    c14_22_4_4_68)
    c14_22_4_4_69)
    c14_22_4_4_70)
    c14_22_4_4_71)
    c14_22_4_4_72)
    c14_22_4_4_73)
    c14_22_4_4_74)
    c14_22_4_4_75)
    c14_22_4_4_76)
    c14_22_4_4_77)
    c14_22_4_4_78)
    c14_22_4_4_79)
    c14_22_4_4_80)
    c14_22_4_4_81)
    c14_22_4_4_82)
    c14_22_4_4_83)
    c14_22_4_4_84)
    c14_22_4_4_85)
    c14_22_4_4_86)
    c14_22_4_4_87)
    c14_22_4_4_88)
    c14_22_4_4_89)
    c14_22_4_4_90)
    c14_22_4_4_91)
    c14_22_4_4_92)
    c14_22_4_4_93)
    c14_22_4_4_94)
    c14_22_4_4_95)
    c14_22_4_4_96)
    c14_22_4_4_97)
    c14_22_4_4_98)
    c14_22_4_4_99)
    c14_22_4_4_100)
    c14_22_4_4_101)
    c14_22_4_4_102)
    c14_22_4_4_103)
    c14_22_4_4_104)
    c14_22_4_4_105)
    c14_22_4_4_106)
    c14_22_4_4_107)
    c14_22_4_4_108)
    c14_22_4_4_109)
    c14_22_4_4_110)
    c14_22_4_4_111)
    c14_22_4_4_112)
    c14_22_4_4_113)
    c14_22_4_4_114)
    c14_22_4_4_115)
    c14_22_4_4_116)
    c14_22_4_4_117)
    c14_22_4_4_118)
    c14_22_4_4_119)
    c14_22_4_4_120)
    c14_22_4_4_121)
    c14_22_4_4_122)
    c14_22_4_4_123)
    c14_22_4_4_124)
    c14_22_4_4_125)
    c14_22_4_4_126)
    c14_22_4_4_127)
    c14_22_4_4_128)
    c14_22_4_4_129)
    c14_22_4_4_130)
    c14_22_4_4_131)
    c14_22_4_4_132)
    c14_22_4_4_133)
    c14_22_4_4_134)
    c14_22_4_4_135)
    c14_22_4_4_136)
    c14_22_4_4_137)
    c14_22_4_4_138)
    c14_22_4_4_139)
    c14_22_4_4_140)
    c14_22_4_4_141)
    c14_22_4_4_142)
    c14_22_4_4_143)
    c14_22_4_4_144)
    c14_22_4_4_145)
    c14_22_4_4_146)
    c14_22_4_4_147)
    c14_22_4_4_148)
    c14_22_4_4_149)
    c14_22_4_4_150)
    c14_22_4_4_151)
    c14_22_4_4_152)
    c14_22_4_4_153)
    c14_22_4_4_154)
    c14_22_4_4_155)
    c14_22_4_4_156)
    c14_22_4_4_157)
    c14_22_4_4_158)
    c14_22_4_4_159)
    c14_22_4_4_160)
    c14_22_4_4_161)
    c14_22_4_4_162)
    c14_22_4_4_163)
    c14_22_4_4_164)
    c14_22_4_4_165)
    c14_22_4_4_166)
    c14_22_4_4_167)
    c14_22_4_4_168)
    c14_22_4_4_169)
    c14_22_4_4_170)
    c14_22_4_4_171)
    c14_22_4_4_172)
    c14_22_4_4_173)
    c14_22_4_4_174)
    c14_22_4_4_175)
    c14_22_4_4_176)
    c14_22_4_4_177)
    c14_22_4_4_178)
    c14_22_4_4_179)
    c14_22_4_4_180)
    c14_22_4_4_181)
    c14_22_4_4_182)
    c14_22_4_4_183)
    c14_22_4_4_184)
    c14_22_4_4_185)
    c14_22_4_4_186)
    c14_22_4_4_187)
    c14_22_4_4_188)
    c14_22_4_4_189)
    c14_22_4_4_190)
    c14_22_4_4_191)
    c14_22_4_4_192)
    c14_22_4_4_193)
    c14_22_4_4_194)
    c14_22_4_4_195)
    c14_22_4_4_196)
    c14_22_4_4_197)
    c14_22_4_4_198)
    c14_22_4_4_199)
    c14_22_4_4_200)
    c14_22_4_4_201)
    c14_22_4_4_202)
    c14_22_4_4_203)

theorem u14_22_4 : Listed 6 14 22 4 m14_22_4.flatten := by
  refine step (fun r => match r with
    | 4 => d14_22_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n14_22_4_4 ▸ t13_18_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c14_22_4_4

theorem t14_22_4 : Listed 6 14 22 4 l14_22_4.flatten := u14_22_4.kill f14_22_4

theorem c15_26_4_4 : ∀ e ∈ d15_26_4_4, e.Ok 6 14 4 m15_26_4.flatten := by
  exact (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both (both c15_26_4_4_0
    c15_26_4_4_1)
    c15_26_4_4_2)
    c15_26_4_4_3)
    c15_26_4_4_4)
    c15_26_4_4_5)
    c15_26_4_4_6)
    c15_26_4_4_7)
    c15_26_4_4_8)
    c15_26_4_4_9)
    c15_26_4_4_10)
    c15_26_4_4_11)
    c15_26_4_4_12)
    c15_26_4_4_13)
    c15_26_4_4_14)
    c15_26_4_4_15)
    c15_26_4_4_16)
    c15_26_4_4_17)
    c15_26_4_4_18)
    c15_26_4_4_19)
    c15_26_4_4_20)
    c15_26_4_4_21)
    c15_26_4_4_22)
    c15_26_4_4_23)
    c15_26_4_4_24)
    c15_26_4_4_25)
    c15_26_4_4_26)
    c15_26_4_4_27)
    c15_26_4_4_28)
    c15_26_4_4_29)
    c15_26_4_4_30)
    c15_26_4_4_31)
    c15_26_4_4_32)
    c15_26_4_4_33)
    c15_26_4_4_34)
    c15_26_4_4_35)
    c15_26_4_4_36)
    c15_26_4_4_37)
    c15_26_4_4_38)
    c15_26_4_4_39)
    c15_26_4_4_40)
    c15_26_4_4_41)
    c15_26_4_4_42)
    c15_26_4_4_43)
    c15_26_4_4_44)
    c15_26_4_4_45)
    c15_26_4_4_46)
    c15_26_4_4_47)

theorem u15_26_4 : Listed 6 15 26 4 m15_26_4.flatten := by
  refine step (fun r => match r with
    | 4 => d15_26_4_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n15_26_4_4 ▸ t14_22_4.widen (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c15_26_4_4

theorem t15_26_4 : Listed 6 15 26 4 l15_26_4.flatten := u15_26_4.kill f15_26_4

theorem c16_30_15_4 : ∀ e ∈ d16_30_15_4, e.Ok 6 15 4 m16_30_15.flatten := by
  exact c16_30_15_4_0

theorem t16_30_15 : Listed 6 16 30 15 m16_30_15.flatten := by
  refine step (fun r => match r with
    | 4 => d16_30_15_4 | _ => []) ?_ ?_
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact n16_30_15_4 ▸ t15_26_4.widen (by decide)
    · exact low6_15 (by decide)
    · exact low6_15 (by decide)
    · exact low6_15 (by decide)
    · exact low6_15 (by decide)
    · exact low6_15 (by decide)
    · exact low6_15 (by decide)
    · exact low6_15 (by decide)
    · exact low6_15 (by decide)
    · exact low6_15 (by decide)
    · exact low6_15 (by decide)
    · exact low6_15 (by decide)
  · intro r h1 h2 h3 h4
    interval_cases r
    · omega
    · omega
    · omega
    · omega
    · exact c16_30_15_4
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp
    · simp


end ContactProofs.Enum.S6_16
