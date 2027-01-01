/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SmallStars

/-! # Degree bounds on the neighborhood of a matched block -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d K : ℕ} {X W S : Finset (E d)} {x y : E d}

theorem two_overlap (S T : Finset (E d)) (h : x ≠ y)
    (hx : x ∈ S) (hy : y ∈ S) (hx' : x ∈ T) (hy' : y ∈ T) :
    (S ∪ T).card + 2 ≤ S.card + T.card := by
  have he := card_union_add_card_inter S T
  have ht : 1 < (S ∩ T).card := one_lt_card.mpr
    ⟨x,mem_inter.mpr ⟨hx,hx'⟩,y,mem_inter.mpr ⟨hy,hy'⟩,h⟩
  omega

theorem star_two_card (hX : Separated X) (hw : W ⊆ X)
    (hk : ∀ z ∈ W, (neighbors X z).card ≤ K) (hx : x ∈ W) (hy : y ∈ W)
    (h : x ≠ y) (he : dist x y ≠ 1) :
    (closedStar W {x,y}).card ≤ 2*K := by
  let F := fun z => insert z (neighbors X z)
  have hsub {a b : E d} (ha : a ∈ W) (hb : b ∈ W) (hd : dist a b ≠ 1) :
      a ∈ F b := by
    by_cases hh : a = b
    · exact mem_insert.mpr (Or.inl hh)
    · exact mem_insert_of_mem (neighbor_mem.mpr ⟨hw ha,by
        rw [dist_comm]
        exact lt_of_le_of_ne (hX (hw ha) (hw hb) hh) (Ne.symm hd)⟩)
  have hs : closedStar W {x,y} ⊆ F x ∪ F y := by
    intro z hz
    obtain ⟨hzW,u,hu,hd⟩ := mem_filter.mp hz
    simp only [mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl
    · exact mem_union_left _ (hsub hzW hx hd)
    · exact mem_union_right _ (hsub hzW hy hd)
  have h' : dist y x ≠ 1 := by rwa [dist_comm]
  have hxy := two_overlap (F x) (F y) h (mem_insert_self _ _)
    (hsub hy hx h') (hsub hx hy he) (mem_insert_self _ _)
  have hK (z) (hz : z ∈ W) : (F z).card ≤ K+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right (hk z hz) _)
  have hsize := card_le_card hs
  have hKx := hK x hx
  have hKy := hK y hy
  omega

/-- With no isolated vertices, even the closed neighborhood is covered
by the union of the open neighborhoods. -/
theorem covered_star (hX : Separated X) (hs : S ⊆ X)
    (hk : ∀ z ∈ S, (neighbors X z).card ≤ K)
    (hh : ∀ z ∈ S, ∃ u ∈ S, z ≠ u ∧ dist z u ≠ 1) :
    (closedStar X S).card ≤ S.card*K := by
  have h : closedStar X S ⊆ S.biUnion (neighbors X) := by
    intro z hz
    obtain ⟨hz,u,hu,he⟩ := mem_filter.mp hz
    have hex : ∃ t ∈ S, z ≠ t ∧ dist z t ≠ 1 := by
      by_cases ht : z = u
      · subst u; exact hh z hu
      · exact ⟨u,hu,ht,he⟩
    obtain ⟨t,ht,hn,hd⟩ := hex
    refine mem_biUnion.mpr ⟨t,ht,neighbor_mem.mpr ⟨hz,?_⟩⟩
    rw [dist_comm]
    exact lt_of_le_of_ne (hX hz (hs ht) hn) (Ne.symm hd)
  refine (card_le_card h).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum hk).trans_eq (by rw [sum_const,smul_eq_mul])

#print axioms star_two_card
#print axioms covered_star

end ContactProofs.PaperA
