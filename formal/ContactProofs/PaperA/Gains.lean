/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Counting

/-! # Contact gains from two and three additions -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)} {x y z : E d}

theorem pair_spec (hX : Separated X) (hx : ∀ a ∈ X, 1 ≤ dist x a)
    (hy : ∀ a ∈ X, 1 ≤ dist y a) (hxy : 1 ≤ dist x y) :
    (insert y (insert x X)).card = X.card + 2 ∧ Separated (insert y (insert x X)) ∧
    contacts (insert y (insert x X)) =
      contacts X + degree X x + degree X y + (if dist x y = 1 then 1 else 0) := by
  obtain ⟨h1, h2, h3⟩ := add_point hX hx
  have hy' : ∀ a ∈ insert x X, 1 ≤ dist y a := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · rw [dist_comm]
      exact hxy
    · exact hy a ha
  obtain ⟨h4, h5, h6⟩ := add_point h2 hy'
  refine ⟨by rw [h4, h1], h5, ?_⟩
  rw [h6, h3, degree_insert (fresh hx), dist_comm y x]
  omega

/-- The final addition touches both of the first two. -/
theorem triple_counts (hX : Separated X) (hx : ∀ a ∈ X, 1 ≤ dist x a)
    (hy : ∀ a ∈ X, 1 ≤ dist y a) (hz : ∀ a ∈ X, 1 ≤ dist z a)
    (hxy : 1 ≤ dist x y) (hzx : dist z x = 1) (hzy : dist z y = 1) :
    contacts X + degree X x + degree X y + degree X z +
      (if dist x y = 1 then 1 else 0) + 2 ∈ contactCounts d (X.card + 3) := by
  obtain ⟨h1, h2, h3⟩ := pair_spec hX hx hy hxy
  have hz' : ∀ a ∈ insert y (insert x X), 1 ≤ dist z a := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact hzy.ge
    rcases mem_insert.mp ha with rfl | ha
    · exact hzx.ge
    · exact hz a ha
  have hy' : y ∉ insert x X := by
    intro h
    rcases mem_insert.mp h with he | h
    · rw [he, dist_self] at hxy
      norm_num at hxy
    · exact fresh hy h
  obtain ⟨h4, h5, h6⟩ := add_point h2 hz'
  refine ⟨_, by rw [h4, h1], h5, ?_⟩
  rw [h6, h3, degree_insert hy', degree_insert (fresh hx), ite_eq_left hzy,
    ite_eq_left hzx]
  omega

#print axioms pair_spec
#print axioms triple_counts

end ContactProofs.PaperA
