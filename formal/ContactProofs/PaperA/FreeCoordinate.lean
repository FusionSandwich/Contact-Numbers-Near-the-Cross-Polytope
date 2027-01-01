/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CapCriterion

/-! # The unique unsaturated coordinate in a hybrid -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {v : Fin d → ℝ}

/-- Exactly one coordinate is free when there are d−1 incidences. -/
theorem free_coordinate (hd : 1 ≤ d) (hv : ∀ i, |v i| ≤ height v)
    (hc : degree (cross d) (site v) = d - 1) :
    ∃ e : Fin d, |v e| < height v ∧ ∀ i, i ≠ e → |v i| = height v := by
  let A := univ.filter (fun i => |v i| = height v)
  have ha : A.card = d - 1 := (degree_site hd hv).symm.trans hc
  have hn : (univ \ A).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ A),card_univ,Fintype.card_fin,ha]
    omega
  obtain ⟨e,he⟩ := card_eq_one.mp hn
  have hh (i : Fin d) : |v i| ≠ height v ↔ i = e := by
    have h : i ∈ univ \ A ↔ i ∈ ({e} : Finset (Fin d)) := by rw [he]
    simpa [A] using h
  refine ⟨e,lt_of_le_of_ne (hv e) ((hh e).mpr rfl),fun i hi => ?_⟩
  exact of_not_not (fun h => hi ((hh i).mp h))

/-- The norm sum before flipping signs. -/
theorem height_equation (v : Fin d → ℝ) :
    (∑ i, v i ^ 2) = 1 + 2 * height v := by
  unfold height
  ring

#print axioms free_coordinate

end ContactProofs.PaperA
