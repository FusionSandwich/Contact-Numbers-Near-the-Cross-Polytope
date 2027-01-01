/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Caps

/-! # Signed permutations preserving the displayed cross-polytope -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- The sign change on a set of coordinates, followed by reindexing. -/
def signedMap (p : Equiv.Perm (Fin d)) (s : Finset (Fin d)) (x : E d) : E d :=
  WithLp.toLp 2 fun i => if p i ∈ s then -x (p i) else x (p i)

theorem signedMap_apply (p : Equiv.Perm (Fin d)) (s : Finset (Fin d)) (x : E d) (i : Fin d) :
    signedMap p s x i = if p i ∈ s then -x (p i) else x (p i) := rfl

def signed (p : Equiv.Perm (Fin d)) (s : Finset (Fin d)) : E d ≃ᵢ E d where
  toFun := signedMap p s
  invFun x := WithLp.toLp 2 fun i => if i ∈ s then -x (p.symm i) else x (p.symm i)
  left_inv x := by
    ext i
    change (if i ∈ s then -signedMap p s x (p.symm i) else signedMap p s x (p.symm i)) = x i
    by_cases hi : i ∈ s <;> simp [signedMap_apply,hi]
  right_inv x := by
    ext i
    change signedMap p s (WithLp.toLp 2 (fun j => if j ∈ s then -x (p.symm j)
      else x (p.symm j))) i = x i
    rw [signedMap_apply]
    by_cases hi : p i ∈ s <;> simp [hi]
  isometry_toFun := Isometry.of_dist_eq fun x y => by
    have he : dist (signedMap p s x) (signedMap p s y) ^ 2 = dist x y ^ 2 := by
      rw [EuclideanSpace.dist_sq_eq, EuclideanSpace.dist_sq_eq]
      refine Eq.trans ?_ (Equiv.sum_comp p (fun i => dist (x i) (y i) ^ 2))
      apply sum_congr rfl
      intro i _
      rw [Real.dist_eq,Real.dist_eq,sq_abs,sq_abs,signedMap_apply,signedMap_apply]
      split <;> ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp he

theorem signed_apply (p : Equiv.Perm (Fin d)) (s : Finset (Fin d)) (x : E d) (i : Fin d) :
    signed p s x i = if p i ∈ s then -x (p i) else x (p i) := rfl

theorem signed_neg (p : Equiv.Perm (Fin d)) (s : Finset (Fin d)) (x : E d) :
    signed p s (-x) = -signed p s x := by
  ext i
  by_cases hi : p i ∈ s <;> simp [signed_apply,hi]

theorem signed_axis (p : Equiv.Perm (Fin d)) (s : Finset (Fin d)) (i : Fin d) :
    signed p s (axis i) = if i ∈ s then -axis (p.symm i) else axis (p.symm i) := by
  ext j
  by_cases h : j = p.symm i
  · subst j
    by_cases hi : i ∈ s <;> simp [signed_apply,axis_apply,hi]
  · have h' : p j ≠ i := fun he => h (by rw [← he,p.symm_apply_apply])
    by_cases hi : i ∈ s <;> simp [signed_apply,axis_apply,hi,h,h']

/-- Signed permutations are ambient symmetries of the core in Theorem `th:list`. -/
theorem signed_cross (p : Equiv.Perm (Fin d)) (s : Finset (Fin d)) :
    (cross d).image (signed p s) = cross d := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨i,rfl | rfl⟩ := mem_cross.mp hx
    · apply mem_cross.mpr
      refine ⟨p.symm i,?_⟩
      rw [signed_axis]
      split <;> simp
    · apply mem_cross.mpr
      refine ⟨p.symm i,?_⟩
      rw [signed_neg,signed_axis]
      split <;> simp
  · rw [card_image_of_injective _ (signed p s).injective]

/-- In scaled coordinates the same signs are flipped. -/
theorem signed_site (p : Equiv.Perm (Fin d)) (s : Finset (Fin d)) (v : Fin d → ℝ) :
    signed p s (site v) = site (fun i => if p i ∈ s then -v (p i) else v (p i)) := by
  ext i
  by_cases h : p i ∈ s <;> simp [signed_apply,h,neg_div]

#print axioms signed_cross
#print axioms signed_site

end ContactProofs.PaperA
