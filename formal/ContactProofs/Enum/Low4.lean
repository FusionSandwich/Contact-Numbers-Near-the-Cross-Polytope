/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Low5
import ContactProofs.PaperA.SmallDims

/-! Known bounds in dimension four, as empty lists. -/

namespace ContactProofs.Enum

theorem low4_6 {k c : ℕ} (h : k < 1) : Listed 4 6 k c [] :=
  listed_nil (fun _ he => (Values.bipyramid_proof 4 (by decide)).2 he) (by simp [Nat.choose]; omega)
theorem low4_7 {k c : ℕ} (h : k < 3) : Listed 4 7 k c [] := near_nil (by decide) (by decide) h
theorem low4_8 {k c : ℕ} (h : k < 4) : Listed 4 8 k c [] := near_nil (by decide) (by decide) h
theorem low4_9 {k c : ℕ} (h : k < 8) : Listed 4 9 k c [] :=
  listed_nil (fun _ he => (PaperA.first_value (d := 4) (by decide)).2 he)
    (by simp [Nat.choose]; omega)
theorem low4_10 {k c : ℕ} (h : k < 13) : Listed 4 10 k c [] :=
  listed_nil (m := 32) (fun _ he => by
    have := (PaperA.second_value (d := 4) (by decide)).2 he
    simpa [PaperA.twoMoreValue, no_odd] using this) (by simp [Nat.choose]; omega)
theorem low4_11 {k c : ℕ} (h : k < 18) : Listed 4 11 k c [] :=
  listed_nil (m := 37) (fun _ he => PaperA.four_eleven.2 he) (by simp [Nat.choose]; omega)

end ContactProofs.Enum
