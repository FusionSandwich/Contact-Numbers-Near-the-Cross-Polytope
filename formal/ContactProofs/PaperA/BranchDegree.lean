/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TreeEquality

/-! # Degrees in a retained tree of Lemma `j3:trees` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z S U : Finset (E d)} {C : Finset Z}
variable {D : E d → Finset (E d)} {c x : E d}

/-- A vertex in a branch can have neighbors only in that branch
or among the outsiders. -/
theorem TreeStage.split_degree (H : TreeStage Z S U D c)
    (hc : C ∈ criticalParts (N Z)) (hx : x ∈ branchSet (central S D) C) :
    (neighbors (central S D) x).card = (neighbors (branchSet (central S D) C) x).card +
      ∑ y ∈ S \ Z, if dist y x ≠ 1 then 1 else 0 := by
  let B := central S D
  let T := branchSet B C
  let O := S \ Z
  obtain ⟨hxc,hxb⟩ := mem_inter.mp hx
  have hxz := partPoints_subset C hxc
  have hxt : x ∈ S := H.sub hxz
  have hh : neighbors B x = neighbors T x ∪ O.filter (fun y => dist y x ≠ 1) := by
    ext y
    rw [mem_union,neighbor_mem,neighbor_mem,mem_filter]
    constructor
    · rintro ⟨hy,hxy⟩
      by_cases hyz : y ∈ Z
      · left
        have hcy : y ∈ partPoints C := by
          by_contra hn
          have ht := between_parts H.sep (mem_filter.mp hc).1
            ((mem_partPoints (⟨x,hxz⟩ : Z)).mp hxc)
            (j := ⟨y,hyz⟩) (fun h => hn ((mem_partPoints (⟨y,hyz⟩ : Z)).mpr h))
          exact hxy.ne' ht
        exact ⟨mem_inter.mpr ⟨hcy,hy⟩,hxy⟩
      · exact Or.inr ⟨mem_sdiff.mpr ⟨central_sub _ _ hy,hyz⟩,by rw [dist_comm]; exact hxy.ne'⟩
    · rintro (⟨h,h'⟩|⟨h,h'⟩)
      · exact ⟨(mem_inter.mp h).2,h'⟩
      · refine ⟨H.outside h,?_⟩
        rw [dist_comm]
        exact lt_of_le_of_ne (H.del.sep (mem_sdiff.mp h).1 hxt
          (fun e => (mem_sdiff.mp h).2 (e.symm ▸ hxz))) (Ne.symm h')
  have hdis : Disjoint (neighbors T x) (O.filter fun y => dist y x ≠ 1) := by
    refine disjoint_left.mpr fun y h h' => ?_
    exact (mem_sdiff.mp (mem_filter.mp h').1).2
      (partPoints_subset C (mem_inter.mp (neighbor_mem.mp h).1).1)
  change (neighbors B x).card = (neighbors T x).card + ∑ y ∈ O, if dist y x ≠ 1 then 1 else 0
  rw [hh,card_union_of_disjoint hdis,← sum_filter,sum_const,smul_eq_mul,mul_one]

theorem TreeStage.tree_handshake (H : TreeStage Z S U D c)
    (he : noncontacts (central S D) + 3 ≤ (central S D).card + 2*(S \ Z).card)
    (hc : C ∈ criticalParts (N Z)) :
    (∑ x ∈ branchSet (central S D) C, (neighbors (central S D) x).card) =
      2*noncontacts (branchSet (central S D) C) + (S \ Z).card := by
  let B := central S D
  let T := branchSet B C
  let O := S \ Z
  have hs : Separated T := separated_subset H.del.central_sep inter_subset_right
  have hm (y) (hy : y ∈ O) : (∑ x ∈ T, if dist y x ≠ 1 then (1:ℕ) else 0) = 1 := by
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact H.single_miss he hy hc
  calc
    _ = ∑ x ∈ T, ((neighbors T x).card + ∑ y ∈ O, if dist y x ≠ 1 then 1 else 0) :=
      sum_congr rfl fun _ hx => H.split_degree hc hx
    _ = _ := by
      rw [sum_add_distrib,degree_handshake hs,sum_comm]
      have hh : (∑ y ∈ O, ∑ x ∈ T, if dist y x ≠ 1 then (1:ℕ) else 0) = ∑ _y ∈ O, 1 :=
        sum_congr rfl hm
      rw [hh,sum_const,smul_eq_mul,mul_one]

/-- Exactly m−2 vertices in each tree have degree three. -/
theorem TreeStage.branch_degrees (H : TreeStage Z S U D c)
    (he : noncontacts (central S D) + 3 ≤ (central S D).card + 2*(S \ Z).card)
    (hm : 3 ≤ (S \ Z).card)
    (hu : ∀ y ∈ central S D, (neighbors (central S D) y).card ≤ 3)
    (hc : C ∈ criticalParts (N Z)) :
    let B := central S D
    let T := branchSet B C
    (T.filter fun x => (neighbors B x).card = 3).card + 2 = (S \ Z).card ∧
    ∀ x ∈ T, (neighbors B x).card = 2 ∨ (neighbors B x).card = 3 := by
  let B := central S D
  let T := branchSet B C
  have hsize : 3 ≤ B.card := hm.trans (card_le_card H.outside)
  have hd (x) (hx : x ∈ T) : (neighbors B x).card = 2 ∨ (neighbors B x).card = 3 := by
    have hv : x ∈ B := (mem_inter.mp hx).2
    have hl : 2 ≤ (neighbors B x).card := min_two_neighbors H.del.family.central_linked hsize
      (fun _ ha => H.del.family.erase_linked ha) hv
    have hh : (neighbors B x).card ≤ 3 := hu _ hv
    omega
  refine ⟨?_,hd⟩
  have ht : T.card = noncontacts T + 1 := H.tree he hc
  have hs : (∑ x ∈ T, (neighbors B x).card) = 2*noncontacts T + (S \ Z).card :=
    H.tree_handshake he hc
  have hsum : (∑ x ∈ T, (neighbors B x).card) =
      ∑ x ∈ T, ((2:ℕ) + if (neighbors B x).card = 3 then 1 else 0) := by
    apply sum_congr rfl
    intro x hx
    rcases hd x hx with h|h <;> norm_num [h]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hsum
  change (T.filter fun x => (neighbors B x).card = 3).card + 2 = (S \ Z).card
  omega

#print axioms TreeStage.tree_handshake
#print axioms TreeStage.branch_degrees

end ContactProofs.PaperA
