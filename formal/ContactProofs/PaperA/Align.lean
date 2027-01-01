/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LocalBounds

/-! # Least-squares alignment -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n : ℕ}

section Generic
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- The norm-preserving linear maps form a compact set. -/
theorem norm_maps_compact : IsCompact {A : H →L[ℝ] H | ∀ x, ‖A x‖ = ‖x‖} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · have : {A : H →L[ℝ] H | ∀ x, ‖A x‖ = ‖x‖} = ⋂ x, {A | ‖A x‖ = ‖x‖} := by ext; simp
    rw [this]
    refine isClosed_iInter fun x => isClosed_eq ?_ continuous_const
    fun_prop
  · refine (Metric.isBounded_closedBall (x := (0 : H →L[ℝ] H)) (r := 1)).subset fun A hA => ?_
    rw [mem_closedBall_zero_iff]
    exact A.opNorm_le_bound zero_le_one fun x => by rw [hA x, one_mul]

/-- The one-parameter group of a skew map. -/
theorem exists_curve (W : H →L[ℝ] H) (hW : ∀ x, ⟪W x, x⟫ = 0) : ∃ U : ℝ → H →L[ℝ] H,
    (∀ t x, ‖U t x‖ = ‖x‖) ∧ (∀ x, U 0 x = x) ∧ ∀ x, HasDerivAt (fun t => U t x) (W x) 0 := by
  have : CompleteSpace H := FiniteDimensional.complete ℝ H
  have h0 : NormedSpace.exp ((0:ℝ) • W) = 1 := by rw [zero_smul, NormedSpace.exp_zero]
  have hd : ∀ t x, HasDerivAt (fun s : ℝ => NormedSpace.exp (s • W) x) (W (NormedSpace.exp (t • W) x)) t := by
    intro t x
    have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) W t).clm_apply (hasDerivAt_const t x)
    simpa using h2
  refine ⟨fun t => NormedSpace.exp (t • W),fun t x => ?_,fun x => congrArg (fun A : H →L[ℝ] H => A x) h0,fun x => ?_⟩
  · have h1 : ∀ t, HasDerivAt (fun s : ℝ => ‖NormedSpace.exp (s • W) x‖^2) 0 t := by
      intro t
      have h2 := (hd t x).norm_sq
      rwa [real_inner_comm, hW, mul_zero] at h2
    have h3 : ‖NormedSpace.exp (t • W) x‖^2 = ‖NormedSpace.exp ((0:ℝ) • W) x‖^2 :=
      is_const_of_deriv_eq_zero (fun t => (h1 t).differentiableAt) (fun t => (h1 t).deriv) t 0
    rw [h0] at h3
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h3
  · have := hd 0 x
    rw [h0] at this; exact this

theorem exists_best_affine (hn : 0 < n) (x p : Fin n → H) : ∃ (A : H →L[ℝ] H) (c : H), (∀ y, ‖A y‖ = ‖y‖) ∧
    ∀ (B : H →L[ℝ] H) (b : H), (∀ y, ‖B y‖ = ‖y‖) →
      ∑ i, ‖A (x i) + c - p i‖^2 ≤ ∑ i, ‖B (x i) + b - p i‖^2 := by
  let i₀ : Fin n := ⟨0,hn⟩
  let O : Set (H →L[ℝ] H) := {A | ∀ x, ‖A x‖ = ‖x‖}
  let f : (H →L[ℝ] H) × H → ℝ := fun a => ∑ i, ‖a.1 (x i) + a.2 - p i‖^2
  obtain ⟨R,hR⟩ : ∃ R, R = Real.sqrt (f (ContinuousLinearMap.id ℝ H,0)) + ‖p i₀‖ + ‖x i₀‖ := ⟨_,rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; positivity
  have hid : (ContinuousLinearMap.id ℝ H,(0 : H)) ∈ O ×ˢ Metric.closedBall (0 : H) R :=
    ⟨fun _ => rfl,by simpa using hR0⟩
  have hf : Continuous f := by
    simp only [f]
    fun_prop
  obtain ⟨⟨A,c⟩,⟨hA,_⟩,hmin⟩ :=
    (norm_maps_compact.prod (isCompact_closedBall (0 : H) R)).exists_isMinOn ⟨_,hid⟩ hf.continuousOn
  refine ⟨A,c,hA,fun B b hB => ?_⟩
  change f (A,c) ≤ f (B,b)
  by_cases hb : ‖b‖ ≤ R
  · exact hmin (show (B,b) ∈ O ×ˢ Metric.closedBall (0 : H) R from ⟨hB,by simpa using hb⟩)
  · refine (hmin hid : f (A,c) ≤ f (ContinuousLinearMap.id ℝ H,0)).trans ?_
    push Not at hb
    have h4 : ‖B (x i₀) + b - p i₀‖^2 ≤ f (B,b) :=
      single_le_sum (f := fun i => ‖B (x i) + b - p i‖^2) (fun _ _ => sq_nonneg _) (mem_univ i₀)
    refine le_trans ?_ h4
    have h5 : ‖b‖ ≤ ‖B (x i₀) + b - p i₀‖ + ‖p i₀‖ + ‖x i₀‖ := by
      rw [← hB (x i₀)]
      calc ‖b‖ = ‖(B (x i₀) + b - p i₀) + p i₀ - B (x i₀)‖ := by congr 1; abel
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
    exact (Real.sqrt_le_left (norm_nonneg _)).mp (by linarith)

theorem critical {x p : Fin n → H} (h : ∀ (A : H →L[ℝ] H) (c : H), (∀ y, ‖A y‖ = ‖y‖) →
      ∑ i, ‖x i - p i‖^2 ≤ ∑ i, ‖x i - (A (p i) + c)‖^2) (b : H) (W : H →L[ℝ] H) (hW : ∀ x, ⟪W x, x⟫ = 0) :
    ∑ i, ⟪b + W (p i), x i - p i⟫ = 0 := by
  obtain ⟨U,hUn,hU0,hUd⟩ := exists_curve W hW
  let φ : ℝ → ℝ := fun t => ∑ i, ‖x i - (U t (p i) + t • b)‖^2
  have hmin : ∀ t, φ 0 ≤ φ t := by
    intro t
    refine le_of_eq_of_le (sum_congr rfl fun i _ => ?_) (h (U t) (t • b) (hUn t))
    rw [hU0, zero_smul, add_zero]
  have hd : HasDerivAt φ (∑ i, 2 * ⟪x i - p i, -(W (p i) + b)⟫) 0 := by
    refine HasDerivAt.fun_sum fun i _ => ?_
    have h2 := (hasDerivAt_id (0:ℝ)).smul_const b
    have h3 : HasDerivAt (fun t => ‖x i - (U t (p i) + t • b)‖^2)
        (2 * ⟪x i - (U 0 (p i) + (0:ℝ) • b), -(W (p i) + (1:ℝ) • b)⟫) 0 :=
      (((hUd (p i)).add h2).const_sub (x i)).norm_sq
    rwa [hU0, zero_smul, add_zero, one_smul] at h3
  have h4 := IsLocalMin.hasDerivAt_eq_zero (Eventually.of_forall hmin : IsLocalMin φ 0) hd
  have h5 : ∑ i, 2 * ⟪x i - p i, -(W (p i) + b)⟫ = -2 * ∑ i, ⟪b + W (p i), x i - p i⟫ := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_neg_right, real_inner_comm, add_comm (W (p i))]
    ring
  rw [h5] at h4
  linarith

end Generic

/-- The sum of squared distances of two labelled families. -/
def spread (x p : Fin n → E d) : ℝ := ∑ i, dist (x i) (p i) ^ 2

theorem spread_eq (x p : Fin n → E d) : spread x p = ‖(WithLp.toLp 2 fun i => x i - p i : Vel d n)‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact sum_congr rfl fun i _ => by rw [dist_eq_norm]

/-- An affine isometry from a norm-preserving linear map. -/
def rigidMap (A : E d →ₗ[ℝ] E d) (hA : ∀ x, ‖A x‖ = ‖x‖) (c : E d) : E d ≃ᵢ E d :=
  (LinearIsometry.toLinearIsometryEquiv ⟨A,hA⟩ rfl).toIsometryEquiv.trans (IsometryEquiv.addRight c)

theorem rigidMap_apply (A : E d →ₗ[ℝ] E d) (hA : ∀ x, ‖A x‖ = ‖x‖) (c x : E d) : rigidMap A hA c x = A x + c := rfl

/-- Every isometry has this form. -/
theorem isometry_form (g : E d ≃ᵢ E d) : ∃ (A : E d →L[ℝ] E d) (c : E d), (∀ x, ‖A x‖ = ‖x‖) ∧ ∀ x, g x = A x + c := by
  let G := g.toRealAffineIsometryEquiv
  refine ⟨G.linearIsometryEquiv.toContinuousLinearEquiv,G 0,fun x => G.linearIsometryEquiv.norm_map x,fun x => ?_⟩
  have h := G.map_vadd 0 x
  simp only [vadd_eq_add, add_zero] at h
  exact h

/-- A best isometry exists. -/
theorem exists_best (x p : Fin n → E d) : ∃ g : E d ≃ᵢ E d, ∀ h : E d ≃ᵢ E d, spread (g ∘ x) p ≤ spread (h ∘ x) p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨IsometryEquiv.refl _,fun h => by simp [spread]⟩
  obtain ⟨A,c,hA,hmin⟩ := exists_best_affine hn x p
  refine ⟨rigidMap A.toLinearMap hA c,fun h => ?_⟩
  obtain ⟨B,b,hB,hh⟩ := isometry_form h
  have h1 : spread (h ∘ x) p = ∑ i, ‖B (x i) + b - p i‖^2 :=
    sum_congr rfl fun i _ => by rw [Function.comp_apply, hh, dist_eq_norm]
  have h2 : spread (rigidMap A.toLinearMap hA c ∘ x) p = ∑ i, ‖A (x i) + c - p i‖^2 :=
    sum_congr rfl fun i _ => by rw [Function.comp_apply, dist_eq_norm, rigidMap_apply, ContinuousLinearMap.coe_coe]
  rw [h1, h2]
  exact hmin B b hB

/-- At a best isometry the remaining displacement is orthogonal to the trivial motions. -/
theorem best_aligned {x p : Fin n → E d} (h : ∀ h : E d ≃ᵢ E d, spread x p ≤ spread (h ∘ x) p) :
    (WithLp.toLp 2 fun i => x i - p i : Vel d n) ∈ aligned p := by
  rw [aligned, Submodule.mem_orthogonal]
  rintro v ⟨b,W',hW,hv⟩
  have key := critical (x := x) (p := p) (fun A c hA => ?_) b (LinearMap.toContinuousLinearMap W') hW
  · rw [PiLp.inner_apply]
    refine Eq.trans (sum_congr rfl fun i _ => ?_) key
    rw [hv i]; rfl
  · have h1 := h (rigidMap A.toLinearMap hA c).symm
    have h2 : ∑ i, ‖x i - p i‖^2 = spread x p := sum_congr rfl fun i _ => by rw [dist_eq_norm]
    rw [h2]
    refine h1.trans_eq (sum_congr rfl fun i _ => ?_)
    rw [Function.comp_apply, ← (rigidMap A.toLinearMap hA c).dist_eq, IsometryEquiv.apply_symm_apply, dist_eq_norm,
      rigidMap_apply, ContinuousLinearMap.coe_coe]

/-- Least-squares alignment: some isometric copy differs from `p` by an aligned displacement of
minimal norm. -/
theorem exists_aligned (x p : Fin n → E d) : ∃ (g : E d ≃ᵢ E d) (z : Vel d n), z ∈ aligned p ∧
    (∀ i, g (x i) = p i + z i) ∧ ∀ h : E d ≃ᵢ E d, ‖z‖^2 ≤ spread (h ∘ x) p := by
  obtain ⟨g,hg⟩ := exists_best x p
  refine ⟨g,_,best_aligned (x := g ∘ x) fun h => ?_,fun i => ?_,fun h => ?_⟩
  · exact hg (g.trans h)
  · simp
  · rw [← spread_eq]; exact hg h

#print axioms exists_aligned
end ContactProofs.PaperA
