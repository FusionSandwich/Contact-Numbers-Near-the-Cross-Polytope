/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Data.K0_0
import ContactProofs.Search.Data.K1_0
import ContactProofs.Search.Data.K2_0
import ContactProofs.Search.Data.K3_0
import ContactProofs.Search.Data.K4_0
import ContactProofs.Search.Data.K5_0
import ContactProofs.Search.Data.K6_0
import ContactProofs.Search.Data.K7_0
import ContactProofs.Search.Data.K8_0
import ContactProofs.Search.Data.K9_0
import ContactProofs.Search.Data.K9_1
import ContactProofs.Search.Data.K9_2
import ContactProofs.Search.Data.K9_3
import ContactProofs.Search.Data.K9_4
import ContactProofs.Search.Data.K9_5
import ContactProofs.Search.Data.K9_6
import ContactProofs.Search.Data.K9_7
import ContactProofs.Search.Data.K9_8
import ContactProofs.Search.Data.K10_0
import ContactProofs.Search.Data.K10_1
import ContactProofs.Search.Data.K10_2
import ContactProofs.Search.Data.K10_3
import ContactProofs.Search.Data.K10_4
import ContactProofs.Search.Data.K10_5
import ContactProofs.Search.Data.K10_6
import ContactProofs.Search.Data.K10_7
import ContactProofs.Search.Data.K10_8
import ContactProofs.Search.Data.K10_9
import ContactProofs.Search.Data.K10_10
import ContactProofs.Search.Data.K10_11
import ContactProofs.Search.Data.K10_12
import ContactProofs.Search.Data.K10_13
import ContactProofs.Search.Data.K10_14
import ContactProofs.Search.Data.K10_15
import ContactProofs.Search.Data.K10_16
import ContactProofs.Search.Data.K10_17
import ContactProofs.Search.Data.K10_18
import ContactProofs.Search.Data.K10_19
import ContactProofs.Search.Data.K10_20
import ContactProofs.Search.Data.K10_21
import ContactProofs.Search.Data.K10_22
import ContactProofs.Search.Data.K10_23
import ContactProofs.Search.Data.K10_24
import ContactProofs.Search.Data.K10_25
import ContactProofs.Search.Data.K10_26
import ContactProofs.Search.Data.K10_27
import ContactProofs.Search.Data.K10_28
import ContactProofs.Search.Data.K10_29
import ContactProofs.Search.Data.K11_0
import ContactProofs.Search.Data.K11_1
import ContactProofs.Search.Data.K11_2
import ContactProofs.Search.Data.K11_3
import ContactProofs.Search.Data.K11_4
import ContactProofs.Search.Data.K11_5
import ContactProofs.Search.Data.K11_6
import ContactProofs.Search.Data.K11_7
import ContactProofs.Search.Data.K11_8
import ContactProofs.Search.Data.K11_9
import ContactProofs.Search.Data.K11_10
import ContactProofs.Search.Data.K11_11
import ContactProofs.Search.Data.K11_12
import ContactProofs.Search.Data.K11_13
import ContactProofs.Search.Data.K11_14
import ContactProofs.Search.Data.K11_15
import ContactProofs.Search.Data.K11_16
import ContactProofs.Search.Data.K11_17
import ContactProofs.Search.Data.K11_18
import ContactProofs.Search.Data.K11_19
import ContactProofs.Search.Data.K11_20
import ContactProofs.Search.Data.K11_21
import ContactProofs.Search.Data.K11_22
import ContactProofs.Search.Data.K11_23
import ContactProofs.Search.Data.K11_24
import ContactProofs.Search.Data.K11_25
import ContactProofs.Search.Data.K11_26
import ContactProofs.Search.Data.K11_27
import ContactProofs.Search.Data.K12_0
import ContactProofs.Search.Data.K12_1
import ContactProofs.Search.Data.K12_2

/-! # All graphs with degrees at most four up to thirteen labels -/

namespace ContactProofs.Search

theorem small0 : Covers₄ 2 0 0 1 S0 := covers₄_zero (by decide +kernel)

theorem step0 : ∀ k < 1, Good₄ 2 0 0 1 S1 (S0.get k) := by
  have l0 : K0_0.length = 1 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K0_0 0 H0_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem small1 : Covers₄ 2 1 0 1 S1 :=
  covers₄_next (small0.free (by norm_num) 1) step0 (by omega)

theorem step1 : ∀ k < 1, Good₄ 2 1 0 1 S2 (S1.get k) := by
  have l0 : K1_0.length = 1 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K1_0 0 H1_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem small2 : Covers₄ 2 2 0 1 S2 :=
  covers₄_next (small1.free (by norm_num) 1) step1 (by omega)

theorem step2 : ∀ k < 1, Good₄ 2 2 0 1 S3 (S2.get k) := by
  have l0 : K2_0.length = 1 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K2_0 0 H2_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem small3 : Covers₄ 2 3 0 1 S3 :=
  covers₄_next (small2.free (by norm_num) 1) step2 (by omega)

theorem step3 : ∀ k < 1, Good₄ 2 3 0 1 S4 (S3.get k) := by
  have l0 : K3_0.length = 1 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K3_0 0 H3_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem small4 : Covers₄ 2 4 0 1 S4 :=
  covers₄_next (small3.free (by norm_num) 1) step3 (by omega)

theorem step4 : ∀ k < 1, Good₄ 2 4 2 2 S5 (S4.get k) := by
  have l0 : K4_0.length = 1 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K4_0 0 H4_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem small5 : Covers₄ 2 5 2 2 S5 :=
  covers₄_next (small4.free (by norm_num) 1) step4 (by omega)

theorem step5 : ∀ k < 2, Good₄ 2 5 4 4 S6 (S5.get k) := by
  have l0 : K5_0.length = 2 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K5_0 0 H5_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem small6 : Covers₄ 2 6 4 4 S6 :=
  covers₄_next (small5.free (by norm_num) 1) step5 (by omega)

theorem step6 : ∀ k < 4, Good₄ 2 6 8 18 S7 (S6.get k) := by
  have l0 : K6_0.length = 4 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K6_0 0 H6_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem small7 : Covers₄ 2 7 8 18 S7 :=
  covers₄_next (small6.free (by norm_num) 1) step6 (by omega)

theorem step7 : ∀ k < 18, Good₄ 2 7 12 82 S8 (S7.get k) := by
  have l0 : K7_0.length = 18 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K7_0 0 H7_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem small8 : Covers₄ 2 8 12 82 S8 :=
  covers₄_next (small7.free (by norm_num) 1) step7 (by omega)

theorem step8 : ∀ k < 82, Good₄ 2 8 16 340 S9 (S8.get k) := by
  have l0 : K8_0.length = 82 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K8_0 0 H8_0
  intro k hk
  exact c0 k (by omega) (by omega)

theorem small9 : Covers₄ 2 9 16 340 S9 :=
  covers₄_next (small8.free (by norm_num) 1) step8 (by omega)

theorem step9 : ∀ k < 340, Good₄ 3 9 22 2054 S10 (S9.get k) := by
  have l0 : K9_0.length = 49 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K9_0 0 H9_0
  have l1 : K9_1.length = 25 := by decide +kernel
  have c1 := run₄_sound (by norm_num) K9_1 49 H9_1
  have l2 : K9_2.length = 13 := by decide +kernel
  have c2 := run₄_sound (by norm_num) K9_2 74 H9_2
  have l3 : K9_3.length = 49 := by decide +kernel
  have c3 := run₄_sound (by norm_num) K9_3 87 H9_3
  have l4 : K9_4.length = 22 := by decide +kernel
  have c4 := run₄_sound (by norm_num) K9_4 136 H9_4
  have l5 : K9_5.length = 41 := by decide +kernel
  have c5 := run₄_sound (by norm_num) K9_5 158 H9_5
  have l6 : K9_6.length = 48 := by decide +kernel
  have c6 := run₄_sound (by norm_num) K9_6 199 H9_6
  have l7 : K9_7.length = 77 := by decide +kernel
  have c7 := run₄_sound (by norm_num) K9_7 247 H9_7
  have l8 : K9_8.length = 16 := by decide +kernel
  have c8 := run₄_sound (by norm_num) K9_8 324 H9_8
  intro k hk
  rcases Nat.lt_or_ge k 49 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 74 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 87 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 136 with h | h
  · exact c3 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 158 with h | h
  · exact c4 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 199 with h | h
  · exact c5 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 247 with h | h
  · exact c6 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 324 with h | h
  · exact c7 k (by omega) (by omega)
  exact c8 k (by omega) (by omega)

theorem small10 : Covers₄ 3 10 22 2054 S10 :=
  covers₄_next small9 step9 (by omega)

theorem step10 : ∀ k < 2054, Good₄ 4 10 28 2241 S11 (S10.get k) := by
  have l0 : K10_0.length = 159 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K10_0 0 H10_0
  have l1 : K10_1.length = 70 := by decide +kernel
  have c1 := run₄_sound (by norm_num) K10_1 159 H10_1
  have l2 : K10_2.length = 17 := by decide +kernel
  have c2 := run₄_sound (by norm_num) K10_2 229 H10_2
  have l3 : K10_3.length = 74 := by decide +kernel
  have c3 := run₄_sound (by norm_num) K10_3 246 H10_3
  have l4 : K10_4.length = 92 := by decide +kernel
  have c4 := run₄_sound (by norm_num) K10_4 320 H10_4
  have l5 : K10_5.length = 40 := by decide +kernel
  have c5 := run₄_sound (by norm_num) K10_5 412 H10_5
  have l6 : K10_6.length = 71 := by decide +kernel
  have c6 := run₄_sound (by norm_num) K10_6 452 H10_6
  have l7 : K10_7.length = 28 := by decide +kernel
  have c7 := run₄_sound (by norm_num) K10_7 523 H10_7
  have l8 : K10_8.length = 146 := by decide +kernel
  have c8 := run₄_sound (by norm_num) K10_8 551 H10_8
  have l9 : K10_9.length = 45 := by decide +kernel
  have c9 := run₄_sound (by norm_num) K10_9 697 H10_9
  have l10 : K10_10.length = 62 := by decide +kernel
  have c10 := run₄_sound (by norm_num) K10_10 742 H10_10
  have l11 : K10_11.length = 24 := by decide +kernel
  have c11 := run₄_sound (by norm_num) K10_11 804 H10_11
  have l12 : K10_12.length = 220 := by decide +kernel
  have c12 := run₄_sound (by norm_num) K10_12 828 H10_12
  have l13 : K10_13.length = 80 := by decide +kernel
  have c13 := run₄_sound (by norm_num) K10_13 1048 H10_13
  have l14 : K10_14.length = 50 := by decide +kernel
  have c14 := run₄_sound (by norm_num) K10_14 1128 H10_14
  have l15 : K10_15.length = 99 := by decide +kernel
  have c15 := run₄_sound (by norm_num) K10_15 1178 H10_15
  have l16 : K10_16.length = 51 := by decide +kernel
  have c16 := run₄_sound (by norm_num) K10_16 1277 H10_16
  have l17 : K10_17.length = 35 := by decide +kernel
  have c17 := run₄_sound (by norm_num) K10_17 1328 H10_17
  have l18 : K10_18.length = 53 := by decide +kernel
  have c18 := run₄_sound (by norm_num) K10_18 1363 H10_18
  have l19 : K10_19.length = 87 := by decide +kernel
  have c19 := run₄_sound (by norm_num) K10_19 1416 H10_19
  have l20 : K10_20.length = 92 := by decide +kernel
  have c20 := run₄_sound (by norm_num) K10_20 1503 H10_20
  have l21 : K10_21.length = 20 := by decide +kernel
  have c21 := run₄_sound (by norm_num) K10_21 1595 H10_21
  have l22 : K10_22.length = 61 := by decide +kernel
  have c22 := run₄_sound (by norm_num) K10_22 1615 H10_22
  have l23 : K10_23.length = 49 := by decide +kernel
  have c23 := run₄_sound (by norm_num) K10_23 1676 H10_23
  have l24 : K10_24.length = 120 := by decide +kernel
  have c24 := run₄_sound (by norm_num) K10_24 1725 H10_24
  have l25 : K10_25.length = 120 := by decide +kernel
  have c25 := run₄_sound (by norm_num) K10_25 1845 H10_25
  have l26 : K10_26.length = 23 := by decide +kernel
  have c26 := run₄_sound (by norm_num) K10_26 1965 H10_26
  have l27 : K10_27.length = 23 := by decide +kernel
  have c27 := run₄_sound (by norm_num) K10_27 1988 H10_27
  have l28 : K10_28.length = 40 := by decide +kernel
  have c28 := run₄_sound (by norm_num) K10_28 2011 H10_28
  have l29 : K10_29.length = 3 := by decide +kernel
  have c29 := run₄_sound (by norm_num) K10_29 2051 H10_29
  intro k hk
  rcases Nat.lt_or_ge k 159 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 229 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 246 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 320 with h | h
  · exact c3 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 412 with h | h
  · exact c4 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 452 with h | h
  · exact c5 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 523 with h | h
  · exact c6 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 551 with h | h
  · exact c7 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 697 with h | h
  · exact c8 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 742 with h | h
  · exact c9 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 804 with h | h
  · exact c10 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 828 with h | h
  · exact c11 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1048 with h | h
  · exact c12 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1128 with h | h
  · exact c13 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1178 with h | h
  · exact c14 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1277 with h | h
  · exact c15 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1328 with h | h
  · exact c16 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1363 with h | h
  · exact c17 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1416 with h | h
  · exact c18 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1503 with h | h
  · exact c19 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1595 with h | h
  · exact c20 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1615 with h | h
  · exact c21 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1676 with h | h
  · exact c22 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1725 with h | h
  · exact c23 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1845 with h | h
  · exact c24 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1965 with h | h
  · exact c25 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1988 with h | h
  · exact c26 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2011 with h | h
  · exact c27 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2051 with h | h
  · exact c28 k (by omega) (by omega)
  exact c29 k (by omega) (by omega)

theorem small11 : Covers₄ 4 11 28 2241 S11 :=
  covers₄_next small10 step10 (by omega)

theorem step11 : ∀ k < 2241, Good₄ 5 11 34 145 S12 (S11.get k) := by
  have l0 : K11_0.length = 157 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K11_0 0 H11_0
  have l1 : K11_1.length = 235 := by decide +kernel
  have c1 := run₄_sound (by norm_num) K11_1 157 H11_1
  have l2 : K11_2.length = 20 := by decide +kernel
  have c2 := run₄_sound (by norm_num) K11_2 392 H11_2
  have l3 : K11_3.length = 40 := by decide +kernel
  have c3 := run₄_sound (by norm_num) K11_3 412 H11_3
  have l4 : K11_4.length = 117 := by decide +kernel
  have c4 := run₄_sound (by norm_num) K11_4 452 H11_4
  have l5 : K11_5.length = 144 := by decide +kernel
  have c5 := run₄_sound (by norm_num) K11_5 569 H11_5
  have l6 : K11_6.length = 35 := by decide +kernel
  have c6 := run₄_sound (by norm_num) K11_6 713 H11_6
  have l7 : K11_7.length = 104 := by decide +kernel
  have c7 := run₄_sound (by norm_num) K11_7 748 H11_7
  have l8 : K11_8.length = 218 := by decide +kernel
  have c8 := run₄_sound (by norm_num) K11_8 852 H11_8
  have l9 : K11_9.length = 106 := by decide +kernel
  have c9 := run₄_sound (by norm_num) K11_9 1070 H11_9
  have l10 : K11_10.length = 78 := by decide +kernel
  have c10 := run₄_sound (by norm_num) K11_10 1176 H11_10
  have l11 : K11_11.length = 29 := by decide +kernel
  have c11 := run₄_sound (by norm_num) K11_11 1254 H11_11
  have l12 : K11_12.length = 238 := by decide +kernel
  have c12 := run₄_sound (by norm_num) K11_12 1283 H11_12
  have l13 : K11_13.length = 146 := by decide +kernel
  have c13 := run₄_sound (by norm_num) K11_13 1521 H11_13
  have l14 : K11_14.length = 34 := by decide +kernel
  have c14 := run₄_sound (by norm_num) K11_14 1667 H11_14
  have l15 : K11_15.length = 23 := by decide +kernel
  have c15 := run₄_sound (by norm_num) K11_15 1701 H11_15
  have l16 : K11_16.length = 60 := by decide +kernel
  have c16 := run₄_sound (by norm_num) K11_16 1724 H11_16
  have l17 : K11_17.length = 43 := by decide +kernel
  have c17 := run₄_sound (by norm_num) K11_17 1784 H11_17
  have l18 : K11_18.length = 55 := by decide +kernel
  have c18 := run₄_sound (by norm_num) K11_18 1827 H11_18
  have l19 : K11_19.length = 65 := by decide +kernel
  have c19 := run₄_sound (by norm_num) K11_19 1882 H11_19
  have l20 : K11_20.length = 45 := by decide +kernel
  have c20 := run₄_sound (by norm_num) K11_20 1947 H11_20
  have l21 : K11_21.length = 33 := by decide +kernel
  have c21 := run₄_sound (by norm_num) K11_21 1992 H11_21
  have l22 : K11_22.length = 162 := by decide +kernel
  have c22 := run₄_sound (by norm_num) K11_22 2025 H11_22
  have l23 : K11_23.length = 14 := by decide +kernel
  have c23 := run₄_sound (by norm_num) K11_23 2187 H11_23
  have l24 : K11_24.length = 8 := by decide +kernel
  have c24 := run₄_sound (by norm_num) K11_24 2201 H11_24
  have l25 : K11_25.length = 17 := by decide +kernel
  have c25 := run₄_sound (by norm_num) K11_25 2209 H11_25
  have l26 : K11_26.length = 10 := by decide +kernel
  have c26 := run₄_sound (by norm_num) K11_26 2226 H11_26
  have l27 : K11_27.length = 5 := by decide +kernel
  have c27 := run₄_sound (by norm_num) K11_27 2236 H11_27
  intro k hk
  rcases Nat.lt_or_ge k 157 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 392 with h | h
  · exact c1 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 412 with h | h
  · exact c2 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 452 with h | h
  · exact c3 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 569 with h | h
  · exact c4 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 713 with h | h
  · exact c5 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 748 with h | h
  · exact c6 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 852 with h | h
  · exact c7 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1070 with h | h
  · exact c8 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1176 with h | h
  · exact c9 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1254 with h | h
  · exact c10 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1283 with h | h
  · exact c11 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1521 with h | h
  · exact c12 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1667 with h | h
  · exact c13 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1701 with h | h
  · exact c14 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1724 with h | h
  · exact c15 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1784 with h | h
  · exact c16 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1827 with h | h
  · exact c17 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1882 with h | h
  · exact c18 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1947 with h | h
  · exact c19 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 1992 with h | h
  · exact c20 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2025 with h | h
  · exact c21 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2187 with h | h
  · exact c22 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2201 with h | h
  · exact c23 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2209 with h | h
  · exact c24 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2226 with h | h
  · exact c25 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 2236 with h | h
  · exact c26 k (by omega) (by omega)
  exact c27 k (by omega) (by omega)

theorem small12 : Covers₄ 5 12 34 145 S12 :=
  covers₄_next small11 step11 (by omega)

theorem step12 : ∀ k < 145, Good₄ 6 12 42 46 S13 (S12.get k) := by
  have l0 : K12_0.length = 44 := by decide +kernel
  have c0 := run₄_sound (by norm_num) K12_0 0 H12_0
  have l1 : K12_1.length = 79 := by decide +kernel
  have c1 := run₄_sound (by norm_num) K12_1 44 H12_1
  have l2 : K12_2.length = 22 := by decide +kernel
  have c2 := run₄_sound (by norm_num) K12_2 123 H12_2
  intro k hk
  rcases Nat.lt_or_ge k 44 with h | h
  · exact c0 k (by omega) (by omega)
  rcases Nat.lt_or_ge k 123 with h | h
  · exact c1 k (by omega) (by omega)
  exact c2 k (by omega) (by omega)

theorem small13 : Covers₄ 6 13 42 46 S13 :=
  covers₄_next small12 step12 (by omega)

#print axioms small13
end ContactProofs.Search
