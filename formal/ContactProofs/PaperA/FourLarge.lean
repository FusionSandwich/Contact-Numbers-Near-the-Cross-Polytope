/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelTop
import ContactProofs.PaperA.LevelGeometry
import ContactProofs.PaperA.GraphDegrees
import ContactProofs.PaperA.FourCore

/-! # The value at `2d+4` points for every `d ≥ 26` -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

theorem deg_neighbors (hX : Separated X) (i : X) :
    deg (1 - N X) i = (neighbors X i.val).card := by
  rw [deg_eq]
  refine card_bij (fun j _ => j.val) (fun j hj => ?_) (fun _ _ _ _ h => Subtype.ext h)
    fun x hx => ?_
  · obtain ⟨h1,h2⟩ := mem_nb.mp hj
    have h3 := N_nonneg X hX i j
    rw [Matrix.sub_apply,Matrix.one_apply_ne h1.symm,zero_sub,neg_ne_zero] at h2
    exact neighbor_mem.mpr ⟨j.property,(N_pos_iff X i j).mp (lt_of_le_of_ne h3 h2.symm)⟩
  · obtain ⟨h1,h2⟩ := neighbor_mem.mp hx
    have h3 : i ≠ ⟨x,h1⟩ := by
      rintro rfl
      rw [dist_self] at h2; norm_num at h2
    refine ⟨⟨x,h1⟩,mem_nb.mpr ⟨h3.symm,?_⟩,rfl⟩
    rw [Matrix.sub_apply,Matrix.one_apply_ne h3,zero_sub,neg_ne_zero]
    exact ((N_pos_iff X i ⟨x,h1⟩).mpr h2).ne'

/-- The degree sum of the distance matrix is twice the number of noncontacts. -/
theorem deg_noncontacts (hX : Separated X) : ∑ i, deg (1 - N X) i = 2 * noncontacts X := by
  rw [← degree_handshake hX,← sum_coe_sort X]
  exact sum_congr rfl fun i _ => deg_neighbors hX i

/-- Every configuration of `2d+4` points with at most `5d+3` noncontacts contains the core. -/
theorem four_large_core (hd : 26 ≤ d) (hn : X.card = 2*d+4) (hX : Separated X)
    (he : noncontacts X ≤ 5*d+3) : ContainsCross X := by
  by_contra hc
  refine (level_of_no_core (by omega) hn hX he hc).no_double hd ?_ ?_
  · rw [Fintype.card_coe]; omega
  · rw [deg_noncontacts hX]; omega

/-- The value at `2d+4` points for every `d ≥ 26`. -/
theorem four_large (hd : 26 ≤ d) : IsMaxContacts d (2*d+4) (fourValue d) :=
  four_of_containment (by omega) fun _ hn hX he _ => four_large_core hd hn hX he

#print axioms four_large_core
#print axioms four_large
end ContactProofs.PaperA
