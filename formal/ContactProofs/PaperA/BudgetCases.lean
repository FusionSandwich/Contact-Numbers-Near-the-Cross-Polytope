/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The numerical alternatives in the proof of Theorem `th:contain` -/

namespace ContactProofs.PaperA

/-- At the two ends of the size interval there is at most one spare
noncontact. An interior point costs at least one more noncontact. -/
theorem budget_cases {d i a e : ℕ} (hd : 4 ≤ d) (hi : 2 ≤ i) (hu : i + 1 ≤ d)
    (ha : d + 2 ≤ a + i) (hb : (i + 1) * a ≤ e) (he : e ≤ 3 * d + 1) :
    i = 2 ∨ (d = 5 ∧ i = 3 ∧ a = 4 ∧ e = 16) ∨ (i + 1 = d ∧ a = 3) := by
  by_cases h : i = 2
  · exact Or.inl h
  right
  by_cases h' : i + 1 = d
  · right
    refine ⟨h', ?_⟩
    by_contra hne
    have h₄ : 4 ≤ a := by omega
    have hh := Nat.mul_le_mul_left (i + 1) h₄
    omega
  left
  have hl : 3 ≤ i := by omega
  have hr : i + 2 ≤ d := by omega
  have hp : i * d + i + 1 ≤ i ^ 2 + 2 * d := by
    nlinarith only [Nat.mul_le_mul_left (i + 1) ha, hb, he]
  have hii : i = 3 := by
    by_contra hne
    have h₄ : 4 ≤ i := by omega
    nlinarith only [hp, h₄, hr, Nat.mul_le_mul_left (i - 2) hr,
      Nat.sub_add_cancel (show 2 ≤ i by omega),
      Nat.mul_le_mul_right d (Nat.sub_add_cancel (show 2 ≤ i by omega)).le,
      Nat.mul_le_mul_right i (Nat.sub_add_cancel (show 2 ≤ i by omega)).ge]
  subst i
  norm_num at hp hb
  omega

#print axioms budget_cases

end ContactProofs.PaperA
