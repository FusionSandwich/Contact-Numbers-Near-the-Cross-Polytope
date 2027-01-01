/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FinalWidth

/-! # Tight trees at levels three, four and five -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

namespace FinalStage
variable (F : FinalStage X)

abbrev Remainder := F.R.S \ F.Z

theorem rem_sub : F.Remainder ⊆ F.O :=
  fun _ hx => mem_sdiff.mpr ⟨F.R.sub (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩

theorem rem_touch : AllTouch F.Remainder := by
  obtain ⟨H,hn⟩ := F.level_three
  have he := (F.R.three_level F.deep).1
  exact (H.equality_cost (by rw [hn]; change noncontacts F.R.B + 3 ≤ F.R.B.card + 2*3; omega)).2.1

theorem rem_miss {x : E d} (hx : x ∈ F.Remainder)
    {C : Finset F.Z} (hc : C ∈ criticalParts (N F.Z)) : misses (partPoints C) x = 1 := by
  obtain ⟨H,hn⟩ := F.level_three
  have he := (F.R.three_level F.deep).1
  exact H.full_single_miss (by rw [hn]; change noncontacts F.R.B + 3 ≤ F.R.B.card + 2*3; omega)
    hx hc

theorem four_structure (he : noncontacts F.Q.B = F.Q.B.card+5) :
    AllTouch (F.Q.S \ F.Z) ∧
    ∀ C ∈ criticalParts (N F.Z),
      ((branchSet F.Q.B C).filter fun x => (neighbors F.Q.B x).card = 3).card = 2 := by
  obtain ⟨H,hn⟩ := F.level_four
  have hl : noncontacts F.Q.B + 3 ≤ F.Q.B.card + 2*(F.Q.S \ F.Z).card := by omega
  have hd := F.qr.max_three F.deep rfl (by decide) (by omega)
  refine ⟨(H.equality_cost hl).2.1,?_⟩
  intro C hc
  have hh := (H.branch_degrees hl (by omega) hd hc).1
  rw [hn] at hh
  exact Nat.add_right_cancel (show ((branchSet F.Q.B C).filter fun x =>
    (neighbors F.Q.B x).card = 3).card + 2 = 2 + 2 from hh)

theorem five_structure (hw : F.w+6 = d) :
    AllTouch (F.P.S \ F.Z) ∧
    (criticalParts (N F.Z)).biUnion partPoints = F.Z \ F.W ∧
    ∀ C ∈ criticalParts (N F.Z), C.card = 3 ∧ noncontacts (partPoints C) = 2 ∧
      (∀ x ∈ partPoints C, (neighbors F.P.B x).card = 3) ∧
      ∀ x ∈ F.P.S \ F.Z, misses (partPoints C) x = 1 := by
  obtain ⟨H,hn⟩ := F.level_five
  have he := F.low_width hw
  have hl : noncontacts F.P.B + 3 ≤ F.P.B.card + 2*(F.P.S \ F.Z).card := by omega
  have hd := F.pq.max_three F.deep rfl (by decide) (by omega)
  have hf (C) (hc : C ∈ criticalParts (N F.Z)) :
      ((branchSet F.P.B C).filter fun x => (neighbors F.P.B x).card = 3).card = 3 := by
    have hh := (H.branch_degrees hl (by omega) hd hc).1
    rw [hn] at hh
    exact Nat.add_right_cancel (show ((branchSet F.P.B C).filter fun x =>
      (neighbors F.P.B x).card = 3).card + 2 = 3 + 2 from hh)
  have hb (C : Finset F.Z) : branchSet F.P.B C ⊆ partPoints C := inter_subset_left
  have hv (C) (hc : C ∈ criticalParts (N F.Z)) : 3 ≤ C.card := by
    rw [← card_partPoints C,← hf C hc]
    exact card_le_card ((filter_subset _ _).trans (hb C))
  obtain ⟨hn',hu⟩ := F.full_parts (r := 3) (by omega) hv
  refine ⟨(H.equality_cost hl).2.1,hu,?_⟩
  intro C hc
  have hh := hf C hc
  have hs := hn' C hc
  have hj : (partPoints C).card = 3 := by rw [card_partPoints,hs]
  have ht : (branchSet F.P.B C).filter (fun x => (neighbors F.P.B x).card = 3) =
      partPoints C :=
    eq_of_subset_of_card_le ((filter_subset _ _).trans (hb C)) (by rw [hh,hj])
  have hbr : branchSet F.P.B C = partPoints C :=
    Subset.antisymm (hb C) (by intro x hx; rw [← ht] at hx; exact (mem_filter.mp hx).1)
  have ht' : (branchSet F.P.B C).card = noncontacts (branchSet F.P.B C)+1 := H.tree hl hc
  rw [hbr] at ht'
  refine ⟨hs,by omega,?_,fun _ hx => H.full_single_miss hl hx hc⟩
  intro x hx
  rw [← ht] at hx
  exact (mem_filter.mp hx).2

end FinalStage
#print axioms FinalStage.rem_miss
#print axioms FinalStage.four_structure
#print axioms FinalStage.five_structure

end ContactProofs.PaperA
