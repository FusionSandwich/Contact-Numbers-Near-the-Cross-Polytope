/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Cross

/-! # Realizing orthogonal antipodal pairs by an ambient isometry -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- Rotate the standard coordinate axes onto a given orthogonal family. -/
theorem axes_rotation (p : Fin d → E d) (hp : ∀ i, ‖p i‖ ^ 2 = 1 / 2)
    (ho : ∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) :
    ∃ f : E d ≃ₗᵢ[ℝ] E d, ∀ i, f (axis i) = p i := by
  let v := fun i => Real.sqrt 2 • p i
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]
    intro i j
    dsimp only [v]
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
      Real.sq_sqrt (by norm_num)]
    by_cases h : i = j
    · subst j
      rw [ite_eq_left rfl, real_inner_self_eq_norm_sq, hp]
      norm_num
    · rw [ite_eq_right h, ho i j h, mul_zero]
  have hc : Fintype.card (Fin d) = Module.finrank ℝ (E d) := by
    rw [Fintype.card_fin]
    exact finrank_euclideanSpace_fin.symm
  have hsp := (hv.linearIndependent.span_eq_top_of_card_eq_finrank' hc).ge
  let b := OrthonormalBasis.mk hv hsp
  refine ⟨b.repr.symm, fun i => ?_⟩
  have ha : axis i = (1 / Real.sqrt 2 : ℝ) • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    rw [axis_apply, PiLp.smul_apply, EuclideanSpace.single, PiLp.single_apply]
    split <;> simp
  have he : b i = v i := congrFun (OrthonormalBasis.coe_mk hv hsp) i
  rw [ha, map_smul, b.repr_symm_single, he]
  dsimp only [v]
  rw [smul_smul, div_mul_cancel₀ _ (by positivity), one_smul]

/-- Translation as an ambient isometry. -/
def shiftBy (c : E d) : E d ≃ᵢ E d where
  toFun x := x + c
  invFun x := x - c
  left_inv x := add_sub_cancel_right x c
  right_inv x := sub_add_cancel x c
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    change dist (x + c) (y + c) = dist x y
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_right_eq_sub]

/-- The equality criterion used at the end of Lemma `lem:extract`. -/
theorem congruent_of_axes {Z : Finset (E d)} {c : E d} (hn : Z.card = 2 * d)
    (p : Fin d → E d) (hpos : ∀ i, p i + c ∈ Z) (hneg : ∀ i, -p i + c ∈ Z)
    (hp : ∀ i, ‖p i‖ ^ 2 = 1 / 2) (ho : ∀ i j, i ≠ j → ⟪p i, p j⟫ = 0) :
    Congruent (cross d) Z := by
  obtain ⟨f, hf⟩ := axes_rotation p hp ho
  let g := f.toIsometryEquiv.trans (shiftBy c)
  refine ⟨g, eq_of_subset_of_card_le ?_ ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    change f y + c ∈ Z
    obtain ⟨i, rfl | rfl⟩ := mem_cross.mp hy
    · rw [hf]
      exact hpos i
    · rw [map_neg, hf]
      exact hneg i
  · rw [card_image_of_injective _ g.injective, cross_card, hn]

#print axioms axes_rotation
#print axioms congruent_of_axes

end ContactProofs.PaperA
