/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Exceptional
import ContactProofs.PaperA.Cross

/-! # Why the exceptional set is not a cross-polytope completion -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

theorem contacts_isometry (X : Finset (E d)) (f : E d ≃ᵢ E d) :
    contacts (X.image f) = contacts X := by
  rw [contacts_sum, contacts_sum, sum_image f.injective.injOn]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [degree_sum, degree_sum, sum_image f.injective.injOn]
  simp only [f.isometry.dist_eq]

theorem cross_opposite {x : E d} (hx : x ∈ cross d) :
    ∃ y ∈ cross d, dist x y ^ 2 = 2 := by
  obtain ⟨⟨i,b⟩, _, rfl⟩ := mem_image.mp hx
  refine ⟨vertex (i,!b), mem_image_of_mem _ (mem_univ _), ?_⟩
  rw [vertex_distance]
  cases b <;> simp

lemma exception_opposite {x y : E 5} (hx : x ∈ exceptional) (hy : y ∈ exceptional)
    (hd : dist x y ^ 2 = 2) : x ∈ exceptionSet tenIndex := by
  unfold exceptional exceptionSet at hx hy
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  obtain ⟨j, _, rfl⟩ := mem_image.mp hy
  have hi : i.val < 10 := by
    by_contra! h
    apply raw_no_opposite i j h
    rw [exception_dist] at hd
    have he : (rawSq i.castSucc j.castSucc : ℝ) = 400 := by linarith
    exact_mod_cast he
  exact mem_image.mpr ⟨⟨i.val, hi⟩, mem_univ _, rfl⟩

/-- Section on the exceptional set. Every prospective vertex has an opposite,
so the ten-point subset would have to be the whole copy. Its contact count rules this out. -/
theorem exceptional_no_cross : ¬ ContainsCross exceptional := by
  rintro ⟨f, hsub⟩
  have hs : (cross 5).image f ⊆ exceptionSet tenIndex := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, hy, hxy⟩ := cross_opposite hx
    refine exception_opposite (hsub (mem_image_of_mem _ hx)) (hsub (mem_image_of_mem _ hy)) ?_
    rw [f.isometry.dist_eq, hxy]
  have he := eq_of_subset_of_card_le hs (by
    rw [exceptional_ten.1, card_image_of_injective _ f.injective, cross_card])
  have h := contacts_isometry (cross 5) f
  rw [he, exceptional_ten.2.2, cross_contacts] at h
  norm_num at h

#print axioms exceptional_no_cross

end ContactProofs.PaperA
