/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Caps
import ContactProofs.PaperA.Cross
import ContactProofs.PaperA.Gains
import ContactProofs.PaperA.Masks

/-! # The lower bounds from one, two and three caps -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- A cap touches exactly one endpoint on each axis. -/
theorem cap_degree (hd : 1 ≤ d) (s : Finset (Fin d)) : degree (cross d) (cap s) = d := by
  rw [degree_cross]
  have hn : 1 + 2 * capUnit d ≠ 1 := by linarith [unit_pos hd]
  calc
    _ = ∑ _i : Fin d, (1 : ℕ) := by
      apply sum_congr rfl
      intro i _
      obtain ⟨h, h'⟩ := cap_axis hd s i
      by_cases hi : i ∈ s <;> simp [contact_sq, h, h', hi, hn]
    _ = d := by simp

theorem core_plus_two (hd : 1 ≤ d) :
    2 * d * (d - 1) + d + d = 2 * d ^ 2 := by
  calc
    _ = 2 * d * (d - 1 + 1) := by ring
    _ = _ := by rw [Nat.sub_add_cancel hd]; ring

/-- A single cap attains the lower bound of Theorem `th:values`. -/
theorem one_cap_spec (hd : 1 ≤ d) (s : Finset (Fin d)) :
    (insert (cap s) (cross d)).card = 2 * d + 1 ∧
    Separated (insert (cap s) (cross d)) ∧
    contacts (insert (cap s) (cross d)) = 2 * d ^ 2 - d := by
  obtain ⟨hn, hs, he⟩ := add_point (cross_separated d) (cap_separated hd s)
  rw [cross_card] at hn
  rw [cross_contacts, cap_degree hd] at he
  exact ⟨hn, hs, by have := core_plus_two hd; omega⟩

theorem lower_one (hd : 1 ≤ d) : 2 * d ^ 2 - d ∈ contactCounts d (2 * d + 1) :=
  ⟨_, one_cap_spec hd ∅⟩

/-- The two-cap count includes the possible edge between the caps. -/
theorem two_cap_spec (hd : 1 ≤ d) (s t : Finset (Fin d))
    (hst : threshold d ≤ hamming s t) :
    (insert (cap t) (insert (cap s) (cross d))).card = 2 * d + 2 ∧
    Separated (insert (cap t) (insert (cap s) (cross d))) ∧
    contacts (insert (cap t) (insert (cap s) (cross d))) =
      2 * d ^ 2 + (if threshold d = hamming s t then 1 else 0) := by
  have h := pair_spec (cross_separated d) (cap_separated hd s) (cap_separated hd t)
    ((cap_sep_iff hd s t).mpr hst)
  simpa only [cross_card, cross_contacts, cap_degree hd, core_plus_two hd, cap_contact_iff hd]
    using h

/-- Every allowed Hamming distance is realized, including the threshold itself
when integral. This gives all cap-pair candidates of Theorem `th:list`. -/
theorem cap_pair_at (hd : 1 ≤ d) {k : ℕ} (hk : k ≤ d) (hl : threshold d ≤ k) :
    ∃ s t : Finset (Fin d), hamming s t = k ∧
      (insert (cap t) (insert (cap s) (cross d))).card = 2 * d + 2 ∧
      Separated (insert (cap t) (insert (cap s) (cross d))) ∧
      contacts (insert (cap t) (insert (cap s) (cross d))) =
        2 * d ^ 2 + (if threshold d = k then 1 else 0) := by
  obtain ⟨t, _, ht⟩ := exists_subset_card_eq (s := (univ : Finset (Fin d)))
    (n := k) (by simpa using hk)
  have he : hamming ∅ t = k := by simp [hamming, ht]
  have h := two_cap_spec hd ∅ t (by rw [he]; exact hl)
  rw [he] at h
  exact ⟨∅, t, he, h⟩

/-- Opposite caps realize the unaugmented value in all dimensions. -/
theorem lower_opposite (hd : 1 ≤ d) : 2 * d ^ 2 ∈ contactCounts d (2 * d + 2) := by
  have hlt : threshold d < (hamming (∅ : Finset (Fin d)) univ : ℝ) := by
    simp only [hamming, empty_sdiff, sdiff_empty, empty_union, card_univ, Fintype.card_fin]
    linarith [threshold_lt_half hd, threshold_pos hd]
  have h := two_cap_spec hd ∅ univ hlt.le
  rw [ite_eq_right hlt.ne, add_zero] at h
  exact ⟨_, h⟩

theorem lower_four_ten : 32 ∈ contactCounts 4 10 := lower_opposite (d := 4) (by decide)

/-- Integral threshold. Three disjoint masks of size `m²` give three mutual contacts. -/
theorem touching_masks (ho : Values.OddSquare d) :
    ∃ s t u : Finset (Fin d), dist (cap s) (cap t) = 1 ∧
      dist (cap u) (cap s) = 1 ∧ dist (cap u) (cap t) = 1 := by
  obtain ⟨m, hm, rfl⟩ := ho
  let D := 4 * m * (m + 1)
  have hd : 1 ≤ D := by dsimp [D]; nlinarith
  have hfit : 3 * m ^ 2 ≤ (univ : Finset (Fin D)).card := by
    rw [card_univ, Fintype.card_fin]
    dsimp [D]
    nlinarith
  obtain ⟨s, t, u, hs, ht, hu, hst, hsu, htu⟩ := three_masks univ _ hfit
  have edge (a b : Finset (Fin D)) (ha : a.card = m ^ 2) (hb : b.card = m ^ 2)
      (hab : Disjoint a b) : dist (cap a) (cap b) = 1 := by
    rw [cap_contact_iff hd, hamming_disjoint hab, ha, hb, ← two_mul]
    exact threshold_odd m
  exact ⟨s, t, u, edge s t hs ht hst, edge u s hu hs hsu.symm, edge u t hu ht htu.symm⟩

theorem lower_touching (hd : 1 ≤ d) (ho : Values.OddSquare d) :
    2 * d ^ 2 + 1 ∈ contactCounts d (2 * d + 2) := by
  obtain ⟨s, t, _, hst, _, _⟩ := touching_masks ho
  have he := (cap_contact_iff hd s t).mp hst
  have h := two_cap_spec hd s t he.le
  rw [ite_eq_left he] at h
  exact ⟨_, h⟩

/-- Lower bound at three additions in odd-square dimensions. -/
theorem lower_three_odd (hd : 1 ≤ d) (ho : Values.OddSquare d) :
    2 * d ^ 2 + d + 3 ∈ contactCounts d (2 * d + 3) := by
  obtain ⟨s, t, u, hst, hus, hut⟩ := touching_masks ho
  have h := triple_counts (cross_separated d) (cap_separated hd s)
    (cap_separated hd t) (cap_separated hd u) hst.ge hus hut
  rw [cross_card, cross_contacts, cap_degree hd, cap_degree hd, cap_degree hd,
    core_plus_two hd, ite_eq_left hst] at h
  exact h

#print axioms lower_one
#print axioms lower_opposite
#print axioms lower_four_ten
#print axioms lower_touching
#print axioms lower_three_odd

end ContactProofs.PaperA
