/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyOdd
import ContactProofs.PaperA.ExceptionalCore

/-! # Deleting a negative axis endpoint in the equality example -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

theorem punctured_cost (hd : 1 ≤ d) (e : Fin d) :
    noncontacts ((cross d).erase (-axis e)) = d-1 := by
  have hm : -axis e ∈ cross d := mem_cross.mpr ⟨e,Or.inr rfl⟩
  have he : degree (cross d) (-axis e) = 2*(d-1) := vertex_degree (e,false)
  have hc : noncontacts (cross d) = d := by
    rw [noncontacts,cross_card,cross_contacts]
    have h : (2*d).choose 2 = 2*d*(d-1)+d := by simpa using many_choose hd 0
    omega
  have hdeg := degree_insert (notMem_erase (-axis e) (cross d)) (-axis e)
  rw [insert_erase hm,dist_self,if_neg (by norm_num : (0:ℝ) ≠ 1),zero_add,he] at hdeg
  have hh := noncontacts_insert (notMem_erase (-axis e) (cross d))
  rw [insert_erase hm,hc] at hh
  have ha := degree_add_misses ((cross d).erase (-axis e)) (-axis e)
  rw [card_erase_of_mem hm,cross_card] at ha
  omega

theorem punctured_misses (hd : 1 ≤ d) (e : Fin d) (s : Finset (Fin d)) (h : e ∉ s) :
    misses ((cross d).erase (-axis e)) (cap s) = d-1 := by
  have hm : -axis e ∈ cross d := mem_cross.mpr ⟨e,Or.inr rfl⟩
  have hne : dist (cap s) (-axis e) ≠ 1 := by
    intro he
    rw [contact_sq,(cap_axis hd s e).2,if_neg h] at he
    linarith [unit_pos hd]
  have hdeg := degree_insert (notMem_erase (-axis e) (cross d)) (cap s)
  rw [insert_erase hm,if_neg hne,zero_add,cap_degree hd] at hdeg
  have ha := degree_add_misses ((cross d).erase (-axis e)) (cap s)
  rw [card_erase_of_mem hm,cross_card] at ha
  omega

theorem cap_short (hd : 10 ≤ d) (s : Finset (Fin d)) (x : E d) (hx : x ∈ cross d) :
    dist (cap s) x ^ 2 < 2 := by
  have hd1 : 1 ≤ d := by omega
  have hr : 3 < capRoot d := by
    have h : (10 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [root_sq d,root_gt_one hd1]
  have hu : 2*capUnit d < 1 := by
    nlinarith [unit_mul hd1,unit_pos hd1]
  obtain ⟨i,rfl | rfl⟩ := mem_cross.mp hx
  · rw [(cap_axis hd1 s i).1]
    split <;> linarith
  · rw [(cap_axis hd1 s i).2]
    split <;> linarith

/-- Every vertex in a prospective cross has an opposite, excluding
all the added caps simultaneously. -/
theorem no_cross_short_additions {S T : Finset (E d)} (hn : S.card < 2*d)
    (ht : ∀ x ∈ T, ∀ y ∈ S ∪ T, dist x y ^ 2 < 2) :
    ¬ ContainsCross (S ∪ T) := by
  rintro ⟨f,hf⟩
  have hs : (cross d).image f ⊆ S := by
    intro x hx
    rcases mem_union.mp (hf hx) with h | h
    · exact h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,he⟩ := cross_opposite hu
    have hh := ht _ h _ (hf (mem_image_of_mem f hv))
    rw [f.isometry.dist_eq,he] at hh
    exact (lt_irrefl _ hh).elim
  have hi := card_le_card hs
  rw [card_image_of_injective _ f.injective,cross_card] at hi
  omega

#print axioms punctured_cost
#print axioms no_cross_short_additions

end ContactProofs.PaperA
