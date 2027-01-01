/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.Heavy
import ContactProofs.PaperA.AffineEnergy

/-! # The affinely independent side of a supercritical component -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ} {X U W : Finset (E d)}

private lemma positive_single {u : X → ℝ} {x : E d}
    (hs : ∀ i : X, u i ≠ 0 → i.val = x) (hu : u ≠ 0) : 0 < energy (N X) u := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have hz (j : X) (hne : j ≠ i) : u j = 0 := by
    by_contra h
    exact hne (Subtype.ext ((hs j h).trans (hs i hi).symm))
  rw [energy, dotProduct, sum_eq_single_of_mem i (mem_univ _)
    (fun j _ h => mul_eq_zero_of_left (hz j h) _)]
  have he : ((1 - N X) *ᵥ u) i = u i := by
    change (∑ j : X, (1 - N X) i j * u j) = u i
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ h => mul_eq_zero_of_right _ (hz j h))]
    simp [shift_entry]
  rw [he]
  exact mul_self_pos.mpr hi

/-- On a vector supported off the heavy component except perhaps at x,
all component contributions are nonnegative, with at least one positive. -/
theorem HeavyPart.positive_side (h : HeavyPart X U) (hX : Separated X) {x : E d}
    {u : X → ℝ} (hs : ∀ i : X, u i ≠ 0 → i.val ∈ U → i.val = x)
    (hu : u ≠ 0) : 0 < energy (N X) u := by
  obtain ⟨C,hc,hbig,rfl⟩ := h
  have hp (D : Finset X) (hd : D ∈ components (N X)) (hn : cut D u ≠ 0) :
      0 < energy (N X) (cut D u) := by
    by_cases he : D = C
    · subst D
      apply positive_single (x := x) _ hn
      intro i hi
      have hm : i ∈ C := by
        by_contra hnm
        exact hi (cut_supported C u i hnm)
      exact hs i (by simpa [cut, hm] using hi) ((mem_partPoints i).mpr hm)
    · exact (hbig.others (N_hermitian X) (N_nonneg X hX) (centered X) hc hd he)
        _ (cut_supported D u) hn
  rw [← sum_component_energy (N_nonneg X hX)]
  apply sum_pos'
  · intro D hd
    by_cases hz : cut D u = 0
    · simp [hz, energy]
    exact (hp D hd hz).le
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
    refine ⟨piece (N X) i, piece_mem _ _, hp _ (piece_mem _ _) ?_⟩
    intro hz
    exact hi (by simpa only [cut, ite_eq_left (self_mem_piece (N X) i)] using congrFun hz i)

/-- The complement of U remains independent after adjoining any one
vertex of U. This form lets us apply the planar bound to a vertex link. -/
theorem HeavyPart.independent (h : HeavyPart X U) (hX : Separated X) (hw : W ⊆ X)
    {x : E d} (hs : ∀ z ∈ W, z ∈ U → z = x) :
    AffineIndependent ℝ (fun i : W => i.val) := by
  refine affine_of_energy fun u hu => ?_
  rw [← extend_energy hw u]
  apply h.positive_side hX (x := x)
  · intro i hi
    have hm : i.val ∈ W := by
      by_contra hn
      exact hi (dite_eq_right hn)
    exact hs _ hm
  · intro he
    apply hu
    funext i
    exact (atPoint_val u i).symm.trans (congrFun he (incl hw i))

theorem HeavyPart.touches (h : HeavyPart X U) (hX : Separated X) {x w : E d}
    (hx : x ∈ U) (hw : w ∈ X \ U) : dist x w = 1 := by
  obtain ⟨hw',hn⟩ := mem_sdiff.mp hw
  have hne : x ≠ w := fun he => hn (he ▸ hx)
  exact le_antisymm (le_of_not_gt (fun he => hn (h.closed hx hw' he)))
    (hX (h.subset hx) hw' hne)

#print axioms HeavyPart.independent
#print axioms HeavyPart.touches

end ContactProofs.Next
