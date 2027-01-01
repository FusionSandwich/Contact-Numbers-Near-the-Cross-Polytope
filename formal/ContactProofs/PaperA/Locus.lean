/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Plane

/-! # Perpendicular flats and the common contacts in Lemma `lem:geometry` -/

open Classical Finset Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {W B : Finset (E d)}

/-- Direction of the affine span of W with base point a. -/
def directions (a : W) : Submodule ℝ (E d) :=
  span ℝ (Set.range (fun i : {i : W // i ≠ a} => i.val.val - a.val))

lemma direction_mem (a b : W) : b.val - a.val ∈ directions a := by
  by_cases he : b = a
  · rw [he, sub_self]
    exact zero_mem _
  exact subset_span ⟨⟨b, he⟩, rfl⟩

set_option maxHeartbeats 800000 in
lemma directions_dim (a : W) (hw : AffineIndependent ℝ (fun i : W => i.val)) :
    Module.finrank ℝ (directions a) = W.card - 1 := by
  have hi : LinearIndependent ℝ (fun i : {i : W // i ≠ a} => i.val.val - a.val) :=
    (affineIndependent_iff_linearIndependent_vsub ℝ (fun i : W => i.val) a).mp hw
  rw [directions, finrank_span_eq_card hi]
  change Fintype.card {i : W // ¬ i = a} = _
  rw [Fintype.card_subtype_compl (fun i : W => i = a), Fintype.card_coe]
  simp

/-- An affine independent set has at most d+1 vertices. -/
theorem affine_size (hw : AffineIndependent ℝ (fun i : W => i.val)) : W.card ≤ d + 1 := by
  by_cases h : W.Nonempty
  · obtain ⟨x,hx⟩ := h
    let a : W := ⟨x,hx⟩
    have hi := (directions a).finrank_le
    rw [directions_dim a hw, show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin] at hi
    omega
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty]
    omega

lemma contact_orthogonal (a : W) {x y : E d} (hx : ∀ w ∈ W, dist x w = 1)
    (hy : ∀ w ∈ W, dist y w = 1) : x - y ∈ (directions a)ᗮ := by
  have hs : directions a ≤ (ℝ ∙ (x - y))ᗮ := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply mem_orthogonal_singleton_iff_inner_right.mpr
    change ⟪x-y,i.val.val-a.val⟫ = 0
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    have h (p q : E d) (h : dist p q = 1) :
        ‖p‖ ^ 2 - 2 * ⟪p,q⟫ + ‖q‖ ^ 2 = 1 := by
      rw [← norm_sub_sq_real, ← dist_eq_norm, h, one_pow]
    linarith only [h _ _ (hx _ i.val.property), h _ _ (hx _ a.property),
      h _ _ (hy _ i.val.property), h _ _ (hy _ a.property)]
  exact ((directions a).mem_orthogonal' _).mpr (fun _ h =>
    mem_orthogonal_singleton_iff_inner_right.mp (hs h))

/-- The parallel projection of one common contact is a circumcentre.
Three separated points already give the required lower bound on its radius. -/
theorem perpendicular_radius (a : W) (hw : Separated W) (hn : 3 ≤ W.card)
    {x : E d} (hx : ∀ w ∈ W, dist x w = 1) :
    ‖(directions a)ᗮ.orthogonalProjectionOnto (x - a.val)‖ ^ 2 ≤ 2 / 3 := by
  let K := directions a
  let r := ‖Kᗮ.orthogonalProjectionOnto (x - a.val)‖ ^ 2
  let f := fun i : W => K.orthogonalProjectionOnto (x - i.val)
  have hnorm (i : W) : ‖f i‖ ^ 2 = 1 - r := by
    have h0 : Kᗮ.orthogonalProjectionOnto (i.val - a.val) = 0 :=
      orthogonalProjectionOnto_orthogonal_apply_eq_zero (direction_mem a i)
    have he : Kᗮ.orthogonalProjectionOnto (x - i.val) =
        Kᗮ.orthogonalProjectionOnto (x - a.val) := by
      rw [show x - i.val = (x - a.val) - (i.val - a.val) by abel, map_sub, h0, sub_zero]
    have h := norm_sq_eq_add_norm_sq_projection (x - i.val) K
    rw [← dist_eq_norm, hx _ i.property, one_pow, he] at h
    exact eq_sub_of_add_eq h.symm
  have hs (i j : W) (hij : i ≠ j) : 1 ≤ dist (f i) (f j) := by
    have hm : j.val - i.val ∈ K := by
      rw [show j.val - i.val = (j.val - a.val) - (i.val - a.val) by abel]
      exact K.sub_mem (direction_mem a j) (direction_mem a i)
    dsimp only [f]
    rw [dist_eq_norm, ← map_sub, show x - i.val - (x - j.val) = j.val - i.val by abel,
      K.norm_orthogonalProjectionOnto_apply hm, ← dist_eq_norm]
    exact hw j.property i.property (Subtype.val_injective.ne (Ne.symm hij))
  have ht : 1 < (W.erase a.val).card := by rw [card_erase_of_mem a.property]; omega
  obtain ⟨y,hy,z,hz,hyz⟩ := one_lt_card.mp ht
  let b : W := ⟨y, mem_of_mem_erase hy⟩
  let c : W := ⟨z, mem_of_mem_erase hz⟩
  have hba : b ≠ a := fun he => (mem_erase.mp hy).1 (congrArg Subtype.val he)
  have hca : c ≠ a := fun he => (mem_erase.mp hz).1 (congrArg Subtype.val he)
  have hbc : b ≠ c := fun he => hyz (congrArg Subtype.val he)
  have h := triple_radius _ _ _ (hnorm b) (hnorm c) (hnorm a)
    (hs b c hbc) (hs b a hba) (hs c a hca)
  change r ≤ 2 / 3
  linarith

/-- Second assertion of Lemma `lem:geometry`, also for larger independent sets. -/
theorem common_plane (hd : 4 ≤ d) (hw : Separated W)
    (hi : AffineIndependent ℝ (fun i : W => i.val)) (hn : d ≤ W.card + 1)
    (hb : Separated B) (h : ∀ x ∈ B, ∀ w ∈ W, dist x w = 1) : B.card ≤ 4 := by
  obtain ⟨w,hw'⟩ := card_pos.mp (show 0 < W.card by omega)
  let a : W := ⟨w,hw'⟩
  let K := directions a
  have hk : Module.finrank ℝ Kᗮ ≤ 2 := by
    have hm := (directions a).finrank_add_finrank_orthogonal
    rw [directions_dim a hi, show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin] at hm
    change Module.finrank ℝ (directions a)ᗮ ≤ 2
    omega
  by_cases hem : B.Nonempty
  · obtain ⟨x,hx⟩ := hem
    let f := fun i : B => Kᗮ.orthogonalProjectionOnto (i.val - a.val)
    let r := ‖Kᗮ.orthogonalProjectionOnto (x - a.val)‖ ^ 2
    have hr : r ≤ 2 / 3 := perpendicular_radius a hw (by omega) (h x hx)
    have hf (i : B) : ‖f i‖ ^ 2 = r := by
      have he : K.orthogonalProjectionOnto (i.val - a.val) =
          K.orthogonalProjectionOnto (x - a.val) := by
        rw [← sub_eq_zero, ← map_sub, sub_sub_sub_cancel_right]
        exact orthogonalProjectionOnto_eq_zero_iff.mpr
          (contact_orthogonal a (h _ i.property) (h x hx))
      have ha := norm_sq_eq_add_norm_sq_projection (i.val - a.val) K
      have hb' := norm_sq_eq_add_norm_sq_projection (x - a.val) K
      rw [← dist_eq_norm, h _ i.property _ a.property, he] at ha
      rw [← dist_eq_norm, h _ hx _ a.property] at hb'
      exact add_left_cancel (ha.symm.trans hb')
    have hs (i j : B) (hne : i ≠ j) : 1 ≤ dist (f i) (f j) := by
      have hm : i.val - j.val ∈ Kᗮ := contact_orthogonal a (h _ i.property) (h _ j.property)
      dsimp only [f]
      rw [dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right,
        Kᗮ.norm_orthogonalProjectionOnto_apply hm, ← dist_eq_norm]
      exact hb i.property j.property (Subtype.val_injective.ne hne)
    simpa only [Fintype.card_coe] using plane_bound hk f hr hf hs
  · rw [not_nonempty_iff_eq_empty.mp hem, card_empty]
    omega

#print axioms affine_size
#print axioms common_plane

end ContactProofs.PaperA
