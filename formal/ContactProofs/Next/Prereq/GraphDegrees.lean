/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.Missing
import ContactProofs.Common.ContactDegree
import ContactProofs.Values.Basics
import ContactProofs.PaperA.Propagation

/-! # Noncontact degrees and connected deletion -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ} {S B : Finset (E d)} {v : E d}

private lemma misses_erase (hs : Separated S) (hv : v ∈ S) :
    misses (S.erase v) v = (neighbors S v).card := by
  have he : (S.erase v).filter (fun x => dist v x ≠ 1) = neighbors S v := by
    ext x
    rw [mem_filter, mem_erase, neighbor_mem]
    constructor
    · rintro ⟨⟨hne,hx⟩,hn⟩
      exact ⟨hx, lt_of_le_of_ne (hs hv hx (Ne.symm hne)) (Ne.symm hn)⟩
    · rintro ⟨hx,he⟩
      have hn : x ≠ v := by
        intro h
        rw [h, dist_self] at he
        norm_num at he
      exact ⟨⟨hn, hx⟩, he.ne'⟩
  exact congrArg Finset.card he

/-- The cost of deleting a vertex is its induced noncontact degree. -/
theorem erase_cost (hs : Separated S) (hv : v ∈ S) :
    noncontacts S = noncontacts (S.erase v) + (neighbors S v).card := by
  have h := noncontacts_insert (notMem_erase v S)
  rw [insert_erase hv, misses_erase hs hv] at h
  exact h

/-- The contact and noncontact degrees partition the other vertices. -/
theorem degree_partition (hs : Separated S) (hv : v ∈ S) :
    degree S v + (neighbors S v).card = S.card - 1 := by
  have h := degree_add_misses (S.erase v) v
  rw [misses_erase hs hv, card_erase_of_mem hv] at h
  have he := Values.deg_add (notMem_erase v S) v
  rw [insert_erase hv] at he
  simp at he
  rw [he]
  exact h

private lemma double_choose (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    change 2 * (n + n.choose 2) = (n + 1) * n
    rw [Nat.mul_add, ih]
    cases n with
    | zero => decide
    | succ n => rw [Nat.succ_sub_one]; ring

/-- Subtract the contact handshaking identity from the complete graph count. -/
theorem degree_handshake (hs : Separated S) :
    ∑ y ∈ S, (neighbors S y).card = 2 * noncontacts S := by
  have h : (∑ y ∈ S, (degree S y + (neighbors S y).card)) =
      ∑ _y ∈ S, (S.card - 1) :=
    sum_congr rfl fun _ hy => degree_partition hs hy
  rw [sum_add_distrib, Incidence.sum_degree, sum_const, smul_eq_mul, ← double_choose] at h
  unfold noncontacts
  rw [Nat.mul_sub, ← h, Nat.add_sub_cancel_left]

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

#print axioms erase_cost
#print axioms degree_handshake
#print axioms min_two_neighbors

end ContactProofs.Next
