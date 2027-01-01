/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourChords
import ContactProofs.PaperA.Missing

/-! # The four-point circular links of a regular eight-point component -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

structure RegularEight (U : Finset (E 4)) : Prop where
  size : U.card = 8
  cost : noncontacts U = 12
  regular : ∀ x ∈ U, degree U x = 4

variable {U : Finset (E 4)} {p : E 4 → E 4} {n x y : E 4}

theorem link_sub (U : Finset (E 4)) (x : E 4) : link4 U x ⊆ U := filter_subset _ _

theorem link_inter (U : Finset (E 4)) (x y : E 4) :
    link4 (link4 U x) y = link4 U x ∩ link4 U y := by
  ext z
  simp only [link_mem,mem_inter]
  tauto

theorem RegularEight.common (R : RegularEight U)
    (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) (h : dist x y ≠ 1) :
    2 ≤ (link4 U x ∩ link4 U y).card := by
  have hs : link4 U x ∪ link4 U y ⊆ (U.erase x).erase y := by
    intro z hz
    rcases mem_union.mp hz with hz|hz
    · obtain ⟨hz',hd⟩ := link_mem.mp hz
      have hzy : z ≠ y := fun he => h (by rwa [← he])
      exact mem_erase.mpr ⟨hzy,mem_erase.mpr ⟨Ne.symm (link_ne hz),hz'⟩⟩
    · obtain ⟨hz',hd⟩ := link_mem.mp hz
      have hzx : z ≠ x := fun he => h (by rw [dist_comm,← he]; exact hd)
      exact mem_erase.mpr ⟨Ne.symm (link_ne hz),mem_erase.mpr ⟨hzx,hz'⟩⟩
  have hc := card_le_card hs
  rw [card_erase_of_mem (mem_erase.mpr ⟨Ne.symm hne,hy⟩),card_erase_of_mem hx,R.size] at hc
  have ht := card_union_add_card_inter (link4 U x) (link4 U y)
  have h₁ : (link4 U x).card = 4 := R.regular _ hx
  have h₂ : (link4 U y).card = 4 := R.regular _ hy
  omega

/-- The three points outside a circular link and its centre each miss
the centre and at least two link points. This leaves at most three
noncontacts inside the link. -/
theorem RegularEight.link_cost (R : RegularEight U) (H : SegmentSphere U p n)
    (hx : x ∈ U) : noncontacts (link4 U x) ≤ 3 := by
  let L := link4 U x
  have hL : L.card = 4 := R.regular _ hx
  have hn : x ∉ L := fun h => link_ne h rfl
  have hs : insert x L ⊆ U := insert_subset hx (link_sub U x)
  have hcost (z : E 4) (hz : z ∈ U) (hnz : z ∉ insert x L) :
      3 ≤ misses (insert x L) z := by
    have hne : x ≠ z := fun he => hnz (mem_insert.mpr (Or.inl he.symm))
    have hd : dist z x ≠ 1 := fun h => hnz (mem_insert_of_mem
      (link_mem.mpr ⟨hz,by rwa [dist_comm]⟩))
    have hb := H.common_le hx hz hne
    rw [← link_inter] at hb
    change degree L z ≤ 2 at hb
    have he := degree_add_misses (insert x L) z
    rw [degree_insert hn,if_neg hd,card_insert_of_notMem hn,hL] at he
    omega
  have he := outside_budget hs hcost
  rw [card_insert_of_notMem hn,hL,R.size,R.cost] at he
  have hi := noncontacts_mono (subset_insert x L)
  change noncontacts L ≤ 3
  omega

/-- A circular link has a vertex with two contacts in the link. -/
theorem RegularEight.two_in_link (R : RegularEight U) (H : SegmentSphere U p n)
    (hx : x ∈ U) : ∃ y ∈ link4 U x, 2 ≤ degree (link4 U x) y := by
  let L := link4 U x
  have hn : L.card = 4 := R.regular _ hx
  have hc : noncontacts L ≤ 3 := R.link_cost H hx
  rw [noncontacts,hn,show Nat.choose 4 2 = 6 by decide,contacts_sum] at hc
  by_contra! h
  have ht : (∑ y ∈ L, degree L y) ≤ ∑ _y ∈ L, (1 : ℕ) :=
    sum_le_sum fun y hy => Nat.le_of_lt_succ (h y hy)
  rw [sum_const,smul_eq_mul,hn] at ht
  omega

#print axioms RegularEight.common
#print axioms RegularEight.link_cost
end ContactProofs.PaperA
