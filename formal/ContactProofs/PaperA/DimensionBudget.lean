/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Geometry
import ContactProofs.PaperA.Survivors
import ContactProofs.PaperA.Budget

/-! # The simplex left outside the critical components -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X Z : Finset (E d)} {c : E d}

/-- Vertices of the critical components. -/
def criticalVertices (Z : Finset (E d)) : Finset (E d) :=
  (criticalParts (N Z)).biUnion partPoints

theorem criticalVertices_subset (Z : Finset (E d)) : criticalVertices Z ⊆ Z := by
  intro z hz
  obtain ⟨C,_,h⟩ := mem_biUnion.mp hz
  exact partPoints_subset C h

theorem criticalVertices_cost (hc : OnSphere Z c) :
    (criticalVertices Z).card ≤ noncontacts (criticalVertices Z) +
      (criticalParts (N Z)).card := by
  let A := criticalParts (N Z)
  have hd : (↑A : Set (Finset Z)).PairwiseDisjoint (partPoints (X := Z)) := by
    intro C hC D hD hne
    exact partPoints_disjoint (components_disjoint (W := N Z)
      (mem_filter.mp hC).1 (mem_filter.mp hD).1 hne)
  have hi : (∑ C ∈ A, (C.card - 1)) ≤ noncontacts (criticalVertices Z) :=
    component_sum_union (X := Z) (filter_subset _ _)
  calc
    _ = ∑ C ∈ A, C.card := by
      change (A.biUnion partPoints).card = _
      rw [card_biUnion hd]
      simp only [card_partPoints]
    _ = ∑ C ∈ A, ((C.card - 1) + 1) := by
      apply sum_congr rfl
      intro C h
      have := hc.two_le h
      omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      exact Nat.add_le_add hi le_rfl

/-- The simplex bound including the slack allowed for noncontacts off
the critical vertices. In the endpoint case this gives d ≤ 6 directly. -/
theorem dimension_budget (hX : Separated X) (c : E d) :
    let Z := sphereSlice X c
    let a := (criticalParts (N Z)).card
    X.card + (X.card - Z.card) * a ≤ d + 1 + noncontacts X + a := by
  let Z := sphereSlice X c
  let Q := criticalVertices Z
  let a := (criticalParts (N Z)).card
  have hz : Z ⊆ X := slice_subset X c
  have hq : Q ⊆ Z := criticalVertices_subset Z
  have hqx := hq.trans hz
  have hc : OnSphere Z c := slice_sphere X c
  let p := fun x : E d => if x ∈ Z then 0 else a
  have hp (x : E d) (hx : x ∈ X \ Q) : p x ≤ misses Q x := by
    dsimp only [p]
    split
    · exact Nat.zero_le _
    next hn =>
      refine hc.misses_on (separated_subset hX hz) (x := x)
        (fun he => hn (mem_filter.mpr ⟨(mem_sdiff.mp hx).1, he⟩)) ?_
      exact fun C hC i hi => mem_biUnion.mpr ⟨C,hC,(mem_partPoints i).mpr hi⟩
  have hd : Disjoint Q (X \ Q) := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  obtain ⟨T,_,hall,_,hb⟩ := survivors hd p hp
  have hn := simplex_size hall
  have hs : (∑ x ∈ X \ Q, p x) = (X.card - Z.card) * a := by
    have hf : (X \ Q).filter (fun x => x ∉ Z) = X \ Z := by
      ext x
      rw [mem_filter, mem_sdiff, mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,
        fun h => ⟨⟨h.1,fun hm => h.2 (hq hm)⟩, h.2⟩⟩
    calc
      _ = ∑ x ∈ X \ Q, if x ∉ Z then a else 0 := by simp [p]
      _ = _ := by rw [← sum_filter, hf, sum_const, smul_eq_mul, card_sdiff_of_subset hz]
  rw [hs, union_sdiff_of_subset hqx, card_sdiff_of_subset hqx] at hb
  have hi : Q.card ≤ noncontacts Q + a := criticalVertices_cost hc
  change X.card + (X.card - Z.card) * a ≤ d + 1 + noncontacts X + a
  omega

theorem endpoint_dimension (hX : Separated X) (hn : X.card = 2 * d + 2)
    (he : noncontacts X ≤ 3 * d + 1) (hz : (sphereSlice X c).card = d + 3)
    (ha : (criticalParts (N (sphereSlice X c))).card = 3) : d ≤ 6 := by
  have h := dimension_budget hX c
  try dsimp only at h
  rw [ha,hz] at h
  omega

#print axioms dimension_budget
#print axioms endpoint_dimension
end ContactProofs.PaperA
