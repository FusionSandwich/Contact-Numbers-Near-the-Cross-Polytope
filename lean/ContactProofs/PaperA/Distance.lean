/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Energy

/-! # The noncontact matrix and equation `eq:form` -/

open Classical Matrix Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} (X : Finset (E d))

/-- The paper's number of missing contacts. -/
def noncontacts : ℕ := X.card.choose 2 - contacts X

/-- Squared-distance excess off the diagonal, indexed by the points themselves.
For separated sets its positive entries are precisely the noncontacts. -/
def N : Matrix X X ℝ :=
  Matrix.of fun i j => if i = j then 0 else dist i.val j.val ^ 2 - 1

@[simp] theorem N_diag (i : X) : N X i i = 0 := by simp [N]

theorem N_symm (i j : X) : N X i j = N X j i := by
  by_cases h : i = j
  · subst j
    rfl
  simp [N, h, Ne.symm h, dist_comm]

theorem N_hermitian : (N X).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j => N_symm X j i)

theorem N_nonneg (hX : Separated X) (i j : X) : 0 ≤ N X i j := by
  by_cases hij : i = j
  · subst j
    simp
  have h : 1 ≤ dist i.val j.val := hX i.property j.property (Subtype.val_injective.ne hij)
  rw [N, Matrix.of_apply, if_neg hij]
  nlinarith

theorem N_pos_iff (i j : X) : 0 < N X i j ↔ 1 < dist i.val j.val := by
  by_cases hij : i = j
  · subst j
    simp
  rw [N, Matrix.of_apply, if_neg hij]
  have hn := dist_nonneg (x := i.val) (y := j.val)
  constructor <;> intro h <;> nlinarith

/-- Entrywise form of the equality between squared distances and `J - I + N`. -/
theorem shift_entry (i j : X) : (1 - N X) i j = 1 - dist i.val j.val ^ 2 := by
  by_cases hij : i = j
  · subst j
    simp
  simp [N, hij]

variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

/-- A vector-valued moment as a linear function of the coefficients. -/
def weighted (p : ι → V) : (ι → ℝ) →ₗ[ℝ] V where
  toFun u := ∑ i, u i • p i
  map_add' u v := by simp [add_smul, sum_add_distrib]
  map_smul' a u := by simp [smul_sum, mul_smul]

@[simp] theorem weighted_apply (p : ι → V) (u : ι → ℝ) :
    weighted p u = ∑ i, u i • p i := rfl

def total (ι : Type*) [Fintype ι] : (ι → ℝ) →ₗ[ℝ] ℝ where
  toFun u := ∑ i, u i
  map_add' u v := by simp [sum_add_distrib]
  map_smul' a u := by simp [mul_sum]

/-- First moment of the points of `X`. -/
abbrev moment := weighted (fun i : X => i.val)

/-- The scalar second moment. -/
abbrev second := weighted (fun i : X => ‖i.val‖ ^ 2)

/-- The `d+2` scalar features needed for the shifted matrix. -/
theorem shift_mulVec (u : X → ℝ) (i : X) :
    ((1 - N X) *ᵥ u) i = (1 - ‖i.val‖ ^ 2) * (∑ j, u j) - second X u +
      2 * ⟪i.val, moment X u⟫ := by
  simp only [mulVec, dotProduct, shift_entry, dist_eq_norm, norm_sub_sq_real,
    second, moment, weighted_apply, smul_eq_mul, inner_sum, real_inner_smul_right,
    mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

/-- The identity before imposing the zero-sum constraint. -/
theorem energy_formula (u : X → ℝ) :
    energy (N X) u = (∑ i, u i) ^ 2 - 2 * (∑ i, u i) * second X u +
      2 * ‖moment X u‖ ^ 2 := by
  have hinner : (∑ i, u i * ⟪i.val, moment X u⟫) = ‖moment X u‖ ^ 2 := by
    conv_rhs => rw [← real_inner_self_eq_norm_sq]
    conv_rhs => lhs; rw [moment, weighted_apply]
    rw [sum_inner]
    simp only [real_inner_smul_left]
  have hsecond : (∑ i, u i * ‖i.val‖ ^ 2) = second X u := rfl
  calc
    energy (N X) u = ∑ i, (u i * (∑ j, u j) - (u i * ‖i.val‖ ^ 2) * (∑ j, u j) -
        u i * second X u + 2 * (u i * ⟪i.val, moment X u⟫)) := by
      rw [energy, dotProduct]
      apply sum_congr rfl
      intro i _
      rw [shift_mulVec]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul,
        ← sum_mul, ← mul_sum, hinner, hsecond]
      ring

/-- Equation `eq:form` in the spectral tools section. -/
theorem form (u : X → ℝ) (hz : (∑ i, u i) = 0) :
    u ⬝ᵥ ((1 - N X) *ᵥ u) = 2 * ‖∑ i, u i • i.val‖ ^ 2 := by
  change energy (N X) u = _
  rw [energy_formula, hz]
  simp [moment]

theorem centered : CenteredPSD (N X) := by
  intro u hz
  unfold energy
  rw [form X u hz]
  positivity

/-- A factorization bound expressed by containment of kernels. -/
theorem nullity_bound {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : (X → ℝ) →ₗ[ℝ] V) (h : ∀ u, f u = 0 → (1 - N X) *ᵥ u = 0) :
    X.card ≤ Module.finrank ℝ V + Module.finrank ℝ (1 - N X).mulVecLin.ker := by
  have hk : f.ker ≤ (1 - N X).mulVecLin.ker := by
    intro u hu
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    exact h u (LinearMap.mem_ker.mp hu)
  have hr := f.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_coe] at hr
  exact hr.symm.le.trans (Nat.add_le_add f.range.finrank_le (Submodule.finrank_mono hk))

/-- Lemma `lem:spectrum`, the dimension bound for the eigenspace at one. -/
theorem nullity :
    X.card - d - 2 ≤ Module.finrank ℝ (1 - N X).mulVecLin.ker := by
  let f := ((total X).prod (second X)).prod (moment X)
  have h := nullity_bound X f (by
    intro u hu
    have hs : (∑ i, u i) = 0 := congrArg (fun p => p.1.1) hu
    have ht : second X u = 0 := congrArg (fun p => p.1.2) hu
    have hm : moment X u = 0 := congrArg Prod.snd hu
    funext i
    rw [shift_mulVec, hs, ht, hm]
    simp)
  have hdim : Module.finrank ℝ ((ℝ × ℝ) × E d) = d + 2 := by
    rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
      show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin]
    omega
  rw [hdim] at h
  omega

/-- Lemma `lem:spectrum`, dependence in the supercritical case. -/
theorem kernel_dependence {v : X → ℝ} (hv : energy (N X) v < 0)
    (u : X → ℝ) (hu : (1 - N X) *ᵥ u = 0) :
    (∑ i, u i) = 0 ∧ ∑ i, u i • i.val = 0 := by
  have hz := (centered X).kernel_sum (N_hermitian X) hv hu
  refine ⟨hz, ?_⟩
  have h := form X u hz
  rw [hu, dotProduct_zero] at h
  exact norm_eq_zero.mp (by nlinarith)

#print axioms form
#print axioms nullity

end ContactProofs.PaperA
