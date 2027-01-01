/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Setup
import ContactProofs.Next.Support
import ContactProofs.Next.Prereq.Heavy

/-! # Eleven §§3 and 5, signed supports inside the heavy component -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {S T U P : Points}

/-- The signed sets can be chosen in the part of the heavy component that
remains after prescribing zeros outside T. -/
theorem heavy_option_on (hs : Separated S) (hu : HeavyPart S U)
    (ht : T ⊆ S) (hn : 7 ≤ T.card) : ∃ P Q, PairOption S (T ∩ U) P Q := by
  obtain ⟨f,hf⟩ := zero_rows ht hn
  have hk : (1 - N S) *ᵥ (fun i : S => f i.val) = 0 := by
    funext i
    rw [← row_matrix]
    exact hf.rows _ i.property
  have hl : Lives S (T ∩ U) f := by
    intro a ha he
    refine mem_inter.mpr ⟨hf.lives a ha he, ?_⟩
    exact Classical.byContradiction fun hm => he (hu.kernel_support hs hk ⟨a,ha⟩ hm)
  have hh : Dependence S (T ∩ U) f 0 := ⟨hl,hf.nonzero,hf.total,hf.rows⟩
  exact sign_pair hs hh

theorem heavy_option (hs : Separated S) (hn : 7 ≤ S.card) (hu : HeavyPart S U) :
    ∃ P Q, PairOption S U P Q := by
  have he : S ∩ U = U :=
    Subset.antisymm inter_subset_right (fun _ hx => mem_inter.mpr ⟨hu.subset hx,hx⟩)
  rw [← he]
  exact heavy_option_on hs hu (Subset.refl S) hn

/-- Four vertices are necessary even after prescribing zeros. -/
theorem four_in_part (hs : Separated S) (hu : HeavyPart S U)
    (ht : T ⊆ S) (hn : 7 ≤ T.card) : 4 ≤ (T ∩ U).card := by
  obtain ⟨P,Q,h⟩ := heavy_option_on hs hu ht hn
  have hc := card_le_card (union_subset h.left h.right)
  rw [card_union_of_disjoint h.disj] at hc
  have := h.sizeLeft
  have := h.sizeRight
  omega

/-- Prescribing a zero in the heavy part still leaves four vertices for
the two signs. This already excludes a four-vertex block with no exits. -/
theorem five_in_eight (hs : Separated S) (hn : 8 ≤ S.card) (hu : HeavyPart S U) :
    5 ≤ U.card := by
  obtain ⟨a,ha⟩ := hu.linked.1
  have hh := four_in_part hs hu (erase_subset a S) (by
    rw [card_erase_of_mem (hu.subset ha)]
    omega)
  have ht : S.erase a ∩ U ⊆ U.erase a := fun _ h =>
    mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩
  have hl := hh.trans (card_le_card ht)
  rw [card_erase_of_mem ha] at hl
  omega

#print axioms four_in_part
#print axioms five_in_eight

end ContactProofs.Next
