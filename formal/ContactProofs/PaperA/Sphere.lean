/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Distance

/-! # The common sphere in Lemma `lem:spectrum` -/

open Classical Matrix Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} (X : Finset (E d))

/-- The critical sphere, expressed using squared radius. -/
def OnSphere (c : E d) : Prop := ∀ x ∈ X, dist x c ^ 2 = 1 / 2

theorem onSphere_iff (c : E d) :
    OnSphere X c ↔ ∀ x ∈ X, dist x c = 1 / Real.sqrt 2 := by
  have hr : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  constructor
  · intro h x hx
    have hn : 0 ≤ 1 / Real.sqrt 2 := by positivity
    nlinarith [h x hx, dist_nonneg (x := x) (y := c)]
  · intro h x hx
    rw [h x hx, hr]

/-- An affine dependence yields a nonzero kernel vector by semidefiniteness. -/
theorem exists_kernel (hn : d + 2 ≤ X.card) (hp : (1 - N X).PosSemidef) :
    ∃ u : X → ℝ, u ≠ 0 ∧ (1 - N X) *ᵥ u = 0 := by
  let f := (total X).prod (moment X)
  have hdim : Module.finrank ℝ (ℝ × E d) < Module.finrank ℝ (X → ℝ) := by
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi, Fintype.card_coe]
    rw [show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin]
    omega
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := f) hdim
  obtain ⟨u, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hu := LinearMap.mem_ker.mp hmem
  have hz : (∑ i, u i) = 0 := congrArg Prod.fst hu
  have hm : (∑ i, u i • i.val) = 0 := congrArg Prod.snd hu
  refine ⟨u, hne, (energy_zero_iff hp).mp ?_⟩
  unfold energy
  rw [form X u hz, hm]
  simp

/-- Normalize the absolute value of a nonzero null vector. -/
theorem normalized_kernel (hX : Separated X) (hn : d + 2 ≤ X.card)
    (hp : (1 - N X).PosSemidef) :
    ∃ u : X → ℝ, (∑ i, u i) = 1 ∧ (∀ i, 0 ≤ u i) ∧ (1 - N X) *ᵥ u = 0 := by
  obtain ⟨v, hv, hk⟩ := exists_kernel X hn hp
  have hpos := abs_sum_pos hv
  have ha := abs_kernel (N_nonneg X hX) hp hk
  refine ⟨(∑ i, |v i|)⁻¹ • (fun i => |v i|), ?_, ?_, ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hpos.ne'
  · intro i
    exact mul_nonneg (inv_nonneg.mpr hpos.le) (abs_nonneg _)
  · rw [mulVec_smul, ha, smul_zero]

/-- A normalized null vector gives the center in the original Euclidean space. -/
theorem sphere_of_kernel {u : X → ℝ} (hs : (∑ i, u i) = 1)
    (hk : (1 - N X) *ᵥ u = 0) : OnSphere X (moment X u) := by
  have h := energy_formula X u
  rw [energy, hk, dotProduct_zero, hs] at h
  intro x hx
  have hi := shift_mulVec X u ⟨x, hx⟩
  rw [hk, Pi.zero_apply, hs] at hi
  change 0 = (1 - ‖x‖ ^ 2) * 1 - second X u + 2 * ⟪x, moment X u⟫ at hi
  rw [dist_eq_norm, norm_sub_sq_real]
  linarith

/-- Lemma `lem:spectrum`, the common sphere. -/
theorem common_sphere (hX : Separated X) (hn : d + 2 ≤ X.card)
    (hp : (1 - N X).PosSemidef) : ∃ c : E d, OnSphere X c := by
  obtain ⟨u, hs, _, hk⟩ := normalized_kernel X hX hn hp
  exact ⟨_, sphere_of_kernel X hs hk⟩

variable {X} {c : E d}

/-- The Gram matrix about the center of the critical sphere is `(I-N)/2`. -/
theorem OnSphere.gram (hc : OnSphere X c) (i j : X) :
    (1 - N X) i j = 2 * ⟪i.val - c, j.val - c⟫ := by
  have hi := hc i.val i.property
  have hj := hc j.val j.property
  rw [dist_eq_norm] at hi hj
  have he : i.val - j.val = (i.val - c) - (j.val - c) := by abel
  rw [shift_entry, dist_eq_norm, he, norm_sub_sq_real]
  linarith

theorem OnSphere.mulVec (hc : OnSphere X c) (u : X → ℝ) (i : X) :
    ((1 - N X) *ᵥ u) i = 2 * ⟪i.val - c, weighted (fun j : X => j.val - c) u⟫ := by
  simp only [Matrix.mulVec, dotProduct, hc.gram, weighted_apply, inner_sum,
    real_inner_smul_right, mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem OnSphere.psd (hc : OnSphere X c) : (1 - N X).PosSemidef := by
  apply psd_of_energy (N_hermitian X)
  intro u
  let p := fun i : X => i.val - c
  have he : energy (N X) u = 2 * ⟪weighted p u, weighted p u⟫ := by
    conv_rhs => arg 2; lhs; rw [weighted_apply]
    rw [sum_inner, mul_sum, energy, dotProduct]
    apply sum_congr rfl
    intro i _
    rw [hc.mulVec, real_inner_smul_left]
    dsimp only [p]
    ring
  rw [he, real_inner_self_eq_norm_sq]
  positivity

/-- Rank at most `d` on the sphere, without any size hypothesis. -/
theorem OnSphere.nullity (hc : OnSphere X c) :
    X.card - d ≤ Module.finrank ℝ (1 - N X).mulVecLin.ker := by
  have h := nullity_bound X (weighted (fun j : X => j.val - c)) (by
    intro u hu
    funext i
    rw [hc.mulVec, hu]
    simp)
  rw [show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin] at h
  omega

#print axioms common_sphere
#print axioms OnSphere.nullity

end ContactProofs.PaperA
