/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Growth
import ContactProofs.PaperA.Propagation

/-! # Noncontact degrees and connected deletion -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {S B : Finset (E d)} {v : E d}

/-- The cost of deleting a vertex is its induced noncontact degree. -/
theorem erase_cost (hs : Separated S) (hv : v ∈ S) :
    noncontacts S = noncontacts (S.erase v) + (neighbors S v).card := by
  have he : (S.erase v).filter (fun x => dist v x ≠ 1) = neighbors S v := by
    ext x
    rw [mem_filter, mem_erase, neighbor_mem]
    constructor
    · rintro ⟨⟨hne,hx⟩,hn⟩
      exact ⟨hx, lt_of_le_of_ne (hs hv hx hne.symm) (Ne.symm hn)⟩
    · rintro ⟨hx,he⟩
      have hn : x ≠ v := by
        intro h
        rw [h, dist_self] at he
        norm_num at he
      exact ⟨⟨hn, hx⟩, he.ne'⟩
  have h := noncontacts_insert (notMem_erase v S)
  rw [insert_erase hv, misses, he] at h
  exact h

theorem degree_handshake (hs : Separated S) :
    ∑ y ∈ S, (neighbors S y).card = 2 * noncontacts S := by
  induction S using Finset.induction_on with
  | empty => simp [noncontacts, contacts]
  | @insert x S hx ih =>
    have hS : Separated S := by
      intro a ha b hb hab
      exact hs (mem_insert_of_mem ha) (mem_insert_of_mem hb) hab
    have add (y : E d) : (neighbors (insert x S) y).card =
        (neighbors S y).card + (if 1 < dist x y then 1 else 0) := by
      have hn : x ∉ neighbors S y := fun h => hx (neighbor_mem.mp h).1
      by_cases h : 1 < dist x y
      · have he : neighbors (insert x S) y = insert x (neighbors S y) := by
          unfold neighbors
          rw [filter_insert, ite_eq_left (show 1 < dist y x by rwa [dist_comm])]
        rw [he, card_insert_of_notMem hn, ite_eq_left h]
      · have he : neighbors (insert x S) y = neighbors S y := by
          unfold neighbors
          rw [filter_insert, ite_eq_right (show ¬ 1 < dist y x by rwa [dist_comm])]
        rw [he, ite_eq_right h, Nat.add_zero]
    have he := erase_cost hs (mem_insert_self x S)
    rw [erase_insert hx] at he
    have hx' : (neighbors (insert x S) x).card = (neighbors S x).card := by
      rw [add, dist_self]
      norm_num
    have hsum : (∑ y ∈ S, if 1 < dist x y then (1 : ℕ) else 0) = (neighbors S x).card := by
      simp [neighbors]
    rw [sum_insert hx, hx', he, hx']
    simp_rw [add]
    rw [sum_add_distrib, ih hS, hsum]
    omega

theorem large_degree (hs : Separated S) (ha : 3 * S.card < 2 * noncontacts S) :
    ∃ x ∈ S, 4 ≤ (neighbors S x).card := by
  by_contra! h
  have he : (∑ y ∈ S, (neighbors S y).card) ≤ ∑ _y ∈ S, (3 : ℕ) :=
    sum_le_sum fun y hy => Nat.le_of_lt_succ (h y hy)
  rw [degree_handshake hs, sum_const, smul_eq_mul, Nat.mul_comm S.card 3] at he
  exact ha.not_ge he

/-- Surviving connectivity forces at least two neighbors at every vertex
of a block on three or more points. -/
theorem min_two_neighbors (hl : Linked B) (hn : 3 ≤ B.card)
    (he : ∀ x ∈ B, Linked (B.erase x)) (hv : v ∈ B) :
    2 ≤ (neighbors B v).card := by
  obtain ⟨x,hx⟩ := hl.has_neighbor (by omega) hv
  have hxb := (neighbor_mem.mp hx).1
  have hne : v ≠ x := fun h => neighbor_self B v (h.symm ▸ hx)
  have hcard : 2 ≤ (B.erase x).card := by rw [card_erase_of_mem hxb]; omega
  obtain ⟨y,hy⟩ := (he x hxb).has_neighbor hcard (mem_erase.mpr ⟨hne,hv⟩)
  obtain ⟨hym,hyd⟩ := neighbor_mem.mp hy
  exact one_lt_card.mpr ⟨y, neighbor_mem.mpr ⟨mem_of_mem_erase hym,hyd⟩,
    x, hx, (mem_erase.mp hym).1⟩

theorem Linked.tree_bound (h : Linked B) : B.card ≤ noncontacts B + 1 := by
  obtain ⟨v,hv⟩ := h.1
  have ht := h.cycle_mono (singleton_subset_iff.mpr hv) (singleton_nonempty v)
  rw [card_singleton] at ht
  omega

#print axioms erase_cost
#print axioms degree_handshake
#print axioms min_two_neighbors

end ContactProofs.PaperA
