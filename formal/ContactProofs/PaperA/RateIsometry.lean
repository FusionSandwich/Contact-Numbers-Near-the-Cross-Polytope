/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Stability

/-! # Isometries of finite sets, and their first-order limits -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n : ℕ}

/-- The combination map of a family of vectors. -/
def comb (x : Fin n → E d) : (Fin n → ℝ) →ₗ[ℝ] E d := Fintype.linearCombination ℝ x

theorem comb_apply (x : Fin n → E d) (c : Fin n → ℝ) : comb x c = ∑ i, c i • x i := rfl

theorem comb_single (x : Fin n → E d) (i : Fin n) : comb x (Pi.single i 1) = x i := by
  simp [comb]

/-- A family that satisfies all linear relations of `x` is a linear image of `x`. -/
theorem linear_image {x y : Fin n → E d} (h : ∀ c, comb x c = 0 → comb y c = 0) :
    ∃ A : LinearMap.range (comb x) →ₗ[ℝ] E d, ∀ c, A ⟨comb x c,LinearMap.mem_range_self _ c⟩ = comb y c := by
  obtain ⟨s,hs⟩ := (comb x).rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict _)
  refine ⟨comb y ∘ₗ s,fun c => ?_⟩
  set r : LinearMap.range (comb x) := ⟨comb x c,LinearMap.mem_range_self _ c⟩
  have h1 : comb x (s r) = comb x c := by
    have := congrArg Subtype.val (LinearMap.congr_fun hs r)
    exact this
  have h2 := h (s r - c) (by rw [map_sub, h1, sub_self])
  rw [map_sub, sub_eq_zero] at h2
  exact h2

/-- Two labelled sets with the same distances are congruent. -/
theorem isometry_of_dist {p q : Fin (n+1) → E d}
    (h : ∀ i j, dist (p i) (p j) = dist (q i) (q j)) : ∃ g : E d ≃ᵢ E d, p = g ∘ q := by
  let x : Fin (n+1) → E d := fun i => q i - q 0
  let y : Fin (n+1) → E d := fun i => p i - p 0
  have hin : ∀ i j, ⟪y i, y j⟫ = ⟪x i, x j⟫ := by
    intro i j
    have e1 : ‖y i - y j‖ = ‖x i - x j‖ := by
      simp only [x, y, sub_sub_sub_cancel_right]
      rw [← dist_eq_norm, ← dist_eq_norm, h]
    have e2 : ∀ k, ‖y k‖ = ‖x k‖ := fun k => by
      simp only [x, y]
      rw [← dist_eq_norm, ← dist_eq_norm, h]
    have e3 := norm_sub_sq_real (y i) (y j)
    have e4 := norm_sub_sq_real (x i) (x j)
    rw [e1, e2 i, e2 j] at e3
    linarith
  have hnorm : ∀ c, ‖comb y c‖ = ‖comb x c‖ := by
    intro c
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, comb_apply, comb_apply]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hin]
  obtain ⟨A,hA⟩ := linear_image (x := x) (y := y) fun c hc => by
    rw [← norm_eq_zero, hnorm, hc, norm_zero]
  let L : LinearMap.range (comb x) →ₗᵢ[ℝ] E d := ⟨A,by
    rintro ⟨_,c,rfl⟩
    rw [hA]
    exact hnorm c⟩
  let M := L.extend
  let Me : E d ≃ₗᵢ[ℝ] E d := LinearIsometryEquiv.ofSurjective M
    (LinearMap.surjective_of_injective (f := M.toLinearMap) M.injective)
  refine ⟨((IsometryEquiv.addRight (-q 0)).trans Me.toIsometryEquiv).trans
    (IsometryEquiv.addRight (p 0)),?_⟩
  ext1 i
  have h1 : M (x i) = y i := by
    have h2 := L.extend_apply ⟨comb x (Pi.single i 1),LinearMap.mem_range_self _ _⟩
    have h3 : L ⟨comb x (Pi.single i 1),LinearMap.mem_range_self _ _⟩ = comb y (Pi.single i 1) := hA _
    rw [h3] at h2
    have h5 : M (comb x (Pi.single i 1)) = comb y (Pi.single i 1) := h2
    rwa [comb_single, comb_single] at h5
  have h4 : Me (q i + -q 0) = p i - p 0 := by
    rw [← sub_eq_add_neg]; exact h1
  change p i = Me (q i + -q 0) + p 0
  rw [h4, sub_add_cancel]

/-- A velocity that is a first-order limit of displacements by isometries is trivial. -/
theorem trivial_of_isometries (F : Ultrafilter ℕ) {p u : Fin (n+1) → E d} {t : ℕ → ℝ}
    (ht : ∀ᶠ m : ℕ in F, 0 < t m) (ht0 : Tendsto t F (𝓝 0)) (g : ℕ → E d ≃ᵢ E d)
    (h : ∀ i, Tendsto (fun m => (t m)⁻¹ • (g m (p i) - p i)) F (𝓝 (u i))) :
    ∃ (b : E d) (W : E d →ₗ[ℝ] E d), (∀ x, ⟪W x, x⟫ = 0) ∧ ∀ i, u i = b + W (p i) := by
  let x : Fin (n+1) → E d := fun i => p i - p 0
  let v : Fin (n+1) → E d := fun i => u i - u 0
  let M : ℕ → E d ≃ₗᵢ[ℝ] E d := fun m => (g m).toRealAffineIsometryEquiv.linearIsometryEquiv
  have hM : ∀ m i, g m (p i) - g m (p 0) = M m (x i) := by
    intro m i
    have := (g m).toRealAffineIsometryEquiv.map_vsub (p i) (p 0)
    simpa [M, x] using this.symm
  have hv : ∀ i, Tendsto (fun m => (t m)⁻¹ • (M m (x i) - x i)) F (𝓝 (v i)) := by
    intro i
    refine ((h i).sub (h 0)).congr fun m => ?_
    rw [← hM, ← smul_sub]
    congr 1
    simp only [x]; abel
  have hc : ∀ c, Tendsto (fun m => (t m)⁻¹ • (M m (comb x c) - comb x c)) F (𝓝 (comb v c)) := by
    intro c
    have h1 := tendsto_finsetSum univ fun i _ => (hv i).const_smul (c i)
    refine h1.congr fun m => ?_
    rw [comb_apply, map_sum, ← sum_sub_distrib, smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, ← smul_sub, smul_comm]
  obtain ⟨A,hA⟩ := linear_image (x := x) (y := v) fun c hx => by
    refine tendsto_nhds_unique (hc c) ?_
    rw [hx]; simp
  -- skew on the span
  have hsk : ∀ r : LinearMap.range (comb x), ⟪A r, (r : E d)⟫ = 0 := by
    rintro ⟨_,c,rfl⟩
    rw [hA]
    set a := comb x c
    have h1 : Tendsto (fun m => 2 * ⟪(t m)⁻¹ • (M m a - a), a⟫ +
        t m * ‖(t m)⁻¹ • (M m a - a)‖^2) F (𝓝 (2 * ⟪comb v c, a⟫ + 0 * ‖comb v c‖^2)) :=
      (((hc c).inner tendsto_const_nhds).const_mul 2).add (ht0.mul ((hc c).norm.pow 2))
    have h2 : ∀ᶠ m in (F : Filter ℕ), (0:ℝ) = 2 * ⟪(t m)⁻¹ • (M m a - a), a⟫ +
        t m * ‖(t m)⁻¹ • (M m a - a)‖^2 := by
      filter_upwards [ht] with m hm
      rw [inner_smul_left, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      have h3 : ‖M m a‖^2 = ‖a‖^2 := by rw [(M m).norm_map]
      have h4 : M m a = a + (M m a - a) := by abel
      rw [h4, norm_add_sq_real, real_inner_comm] at h3
      simp only [conj_trivial]
      have := hm.ne'
      field_simp
      linarith
    have h3 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2)
    linarith
  let V := LinearMap.range (comb x)
  let P : E d →ₗ[ℝ] V := (V.orthogonalProjection : E d →L[ℝ] V).toLinearMap
  let B : E d →ₗ[ℝ] E d := A ∘ₗ P
  have hPx : ∀ z ∈ V, (P z : E d) = z := fun z hz => Submodule.starProjection_eq_self_iff.mpr hz
  let W : E d →ₗ[ℝ] E d := B - LinearMap.adjoint B ∘ₗ (LinearMap.id - V.subtype ∘ₗ P)
  refine ⟨u 0 - W (p 0),W,?_,?_⟩
  · intro z
    have h1 : ⟪W z, z⟫ = ⟪B z, z⟫ - ⟪LinearMap.adjoint B (z - P z), z⟫ := by
      rw [← inner_sub_left]; rfl
    rw [h1, LinearMap.adjoint_inner_left, inner_sub_left, real_inner_comm z (B z), sub_sub_cancel,
      real_inner_comm]
    exact hsk (P z)
  · intro i
    have h1 : W (x i) = v i := by
      have hx : x i ∈ V := ⟨Pi.single i 1,comb_single x i⟩
      have h2 : W (x i) = B (x i) - LinearMap.adjoint B (x i - P (x i)) := rfl
      rw [h2, hPx _ hx, sub_self, map_zero, sub_zero]
      have h3 : P (x i) = ⟨comb x (Pi.single i 1),LinearMap.mem_range_self _ _⟩ :=
        Subtype.ext ((hPx _ hx).trans (comb_single x i).symm)
      change A (P (x i)) = _
      rw [h3, hA, comb_single]
    have h2 : W (p i) = W (x i) + W (p 0) := by rw [← map_add]; simp [x]
    rw [h2, h1]; simp only [v]; abel

#print axioms isometry_of_dist
#print axioms trivial_of_isometries

end ContactProofs.PaperA
