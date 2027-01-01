/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Fast
import ContactProofs.PaperA.FourTrees
import ContactProofs.PaperA.SecondValue

/-! Known bounds in dimensions five and six, as empty lists. -/

namespace ContactProofs.Enum

theorem near_nil {d n k c : ℕ} (hd : 1 ≤ d) (hn : d + 3 ≤ n) (h : k < n - d) :
    Listed d n k c [] := by
  have hc : n - d ≤ n.choose 2 := by
    have h1 : n - 1 ≤ n.choose 2 := by
      rw [Nat.choose_two_right]
      refine (Nat.le_div_iff_mul_le (by decide)).2 ?_
      rw [Nat.mul_comm n]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  refine listed_nil (m := n.choose 2 - (n - d)) ?_ (by omega)
  rintro e ⟨X, hX, hs, rfl⟩
  have := Values.nearClique_proof d n hd hn X hX hs
  omega

theorem low5_7 {k c : ℕ} (h : k < 1) : Listed 5 7 k c [] :=
  listed_nil (fun _ he => (Values.bipyramid_proof 5 (by decide)).2 he) (by simp [Nat.choose]; omega)
theorem low5_8 {k c : ℕ} (h : k < 3) : Listed 5 8 k c [] := near_nil (by decide) (by decide) h
theorem low5_9 {k c : ℕ} (h : k < 4) : Listed 5 9 k c [] := near_nil (by decide) (by decide) h
theorem low5_10 {k c : ℕ} (h : k < 5) : Listed 5 10 k c [] := near_nil (by decide) (by decide) h
theorem low5_11 {k c : ℕ} (h : k < 10) : Listed 5 11 k c [] :=
  listed_nil (fun _ he => (PaperA.first_value (d := 5) (by decide)).2 he)
    (by simp [Nat.choose]; omega)

theorem no_odd {d : ℕ} (h : d < 8) : ¬ Values.OddSquare d := by
  rintro ⟨m, hm, e⟩
  have : 1 * (1 + 1) ≤ m * (m + 1) := Nat.mul_le_mul hm (by omega)
  rw [Nat.mul_assoc] at e; omega

theorem low5_12 {k c : ℕ} (h : k < 16) : Listed 5 12 k c [] :=
  listed_nil (m := 50) (fun _ he => by
    have := (PaperA.second_value (d := 5) (by decide)).2 he
    simpa [PaperA.twoMoreValue, no_odd] using this) (by simp [Nat.choose]; omega)
theorem low5_13 {k c : ℕ} (h : k < 21) : Listed 5 13 k c [] :=
  listed_nil (m := 57) (fun _ he => by
    have := (PaperA.three_all 5 (by decide)).2 he
    simpa [Values.twoDPlusThreeValue] using this) (by simp [Nat.choose]; omega)

theorem low6_8 {k c : ℕ} (h : k < 1) : Listed 6 8 k c [] :=
  listed_nil (fun _ he => (Values.bipyramid_proof 6 (by decide)).2 he) (by simp [Nat.choose]; omega)
theorem low6_9 {k c : ℕ} (h : k < 3) : Listed 6 9 k c [] := near_nil (by decide) (by decide) h
theorem low6_10 {k c : ℕ} (h : k < 4) : Listed 6 10 k c [] := near_nil (by decide) (by decide) h
theorem low6_11 {k c : ℕ} (h : k < 5) : Listed 6 11 k c [] := near_nil (by decide) (by decide) h
theorem low6_12 {k c : ℕ} (h : k < 6) : Listed 6 12 k c [] := near_nil (by decide) (by decide) h
theorem low6_13 {k c : ℕ} (h : k < 12) : Listed 6 13 k c [] :=
  listed_nil (fun _ he => (PaperA.first_value (d := 6) (by decide)).2 he)
    (by simp [Nat.choose]; omega)
theorem low6_14 {k c : ℕ} (h : k < 19) : Listed 6 14 k c [] :=
  listed_nil (m := 72) (fun _ he => by
    have := (PaperA.second_value (d := 6) (by decide)).2 he
    simpa [PaperA.twoMoreValue, no_odd] using this) (by simp [Nat.choose]; omega)
theorem low6_15 {k c : ℕ} (h : k < 26) : Listed 6 15 k c [] :=
  listed_nil (m := 79) (fun _ he => by
    have := (PaperA.three_all 6 (by decide)).2 he
    simpa [Values.twoDPlusThreeValue, no_odd] using this) (by simp [Nat.choose]; omega)

end ContactProofs.Enum
