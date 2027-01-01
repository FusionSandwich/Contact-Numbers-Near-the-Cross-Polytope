/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Budget
import ContactProofs.Next.Section

/-! # Eleven §2, equality in the ten-point budget -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {X S : Points}

/-- The four internal edges leave exactly three misses per outsider
and no noncontacts among the outsiders. -/
theorem Bad.section_data (bad : Bad X) (hs : S ⊆ X) (hn : S.card = 10)
    (hk : noncontacts S = 13) (c : E 4) (hh : 7 ≤ (sphereSlice S c).card) :
    SectionData S (sphereSlice S c) := by
  let Z := sphereSlice S c
  have hz : Z ⊆ S := slice_subset S c
  have hc : OnSphere Z c := slice_sphere S c
  have hS := Values.sep_sub bad.sep hs
  obtain ⟨he,ha,hlo,hm⟩ := bad.seven_budget hs c hh (by omega)
  change Z.card = 7 at he
  change 4 ≤ noncontacts Z at hlo
  have ho := outside_budget hz hm
  rw [hn,he] at ho
  have h4 : noncontacts Z = 4 := by omega
  obtain ⟨T,ht,hall,hcost,hsize⟩ := outside_survivors hz 3 hm
  have hsize' : (S \ Z).card = 3 := by rw [card_sdiff_of_subset hz,hn,he]
  rw [hn,he,h4,hk] at hsize
  have heq := eq_of_subset_of_card_le ht (by omega)
  rw [heq] at hall hcost
  exact ⟨hz,hS,he,h4,hcost,hall,hsize',c,hc,ha,
    fun x hx h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)⟩

#print axioms Bad.section_data
end ContactProofs.Next
