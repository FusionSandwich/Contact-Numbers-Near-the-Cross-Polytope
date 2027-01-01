/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The form in Lemma `lem:spectrum` -/

open Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The quadratic form of the shifted matrix, on ordinary column vectors. -/
def energy (W : Matrix ι ι ℝ) (u : ι → ℝ) : ℝ := u ⬝ᵥ ((1 - W) *ᵥ u)

/-- Nonnegativity of the compression to the orthogonal complement of the constants. -/
def CenteredPSD (W : Matrix ι ι ℝ) : Prop :=
  ∀ u : ι → ℝ, (∑ i, u i) = 0 → 0 ≤ energy W u

variable {W : Matrix ι ι ℝ} {u v : ι → ℝ}

lemma energy_nonneg (hp : (1 - W).PosSemidef) (u : ι → ℝ) :
    0 ≤ energy W u := by
  simpa [energy] using hp.dotProduct_mulVec_nonneg u

lemma energy_zero_iff (hp : (1 - W).PosSemidef) :
    energy W u = 0 ↔ (1 - W) *ᵥ u = 0 := by
  simpa [energy] using (hp.dotProduct_mulVec_zero_iff (x := u))

lemma psd_of_energy (hs : W.IsHermitian) (h : ∀ u, 0 ≤ energy W u) :
    (1 - W).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_one.sub hs) fun u => ?_
  simpa [energy] using h u

/-- Lemma `lem:spectrum`. A negative direction forces any orthogonal
nonpositive direction (for the shifted form) to have zero sum. -/
theorem CenteredPSD.sum_eq_zero (hc : CenteredPSD W) (hs : W.IsHermitian)
    (hv : energy W v < 0) (hu : energy W u ≤ 0)
    (hvu : v ⬝ᵥ ((1 - W) *ᵥ u) = 0) : (∑ i, u i) = 0 := by
  by_contra hn
  let a := (∑ i, v i) / (∑ i, u i)
  have hz : (∑ i, (v - a • u) i) = 0 := by
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sum_sub_distrib, ← mul_sum]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
  have huv : u ⬝ᵥ ((1 - W) *ᵥ v) = 0 := by
    have h := (isHermitian_one.sub hs).star_dotProduct_mulVec_comm v u
    simpa [hvu] using h.symm
  have he : energy W (v - a • u) = energy W v + a ^ 2 * energy W u := by
    unfold energy
    rw [mulVec_sub, mulVec_smul, sub_dotProduct, smul_dotProduct, dotProduct_sub,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, hvu, huv]
    simp only [smul_eq_mul]
    ring
  have h := hc _ hz
  rw [he] at h
  exact (not_lt_of_ge h) (add_neg_of_neg_of_nonpos hv
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hu))

/-- Lemma `lem:spectrum`, the kernel in the supercritical case. -/
theorem CenteredPSD.kernel_sum (hc : CenteredPSD W) (hs : W.IsHermitian)
    (hv : energy W v < 0) (hu : (1 - W) *ᵥ u = 0) : (∑ i, u i) = 0 :=
  hc.sum_eq_zero hs hv (by simp [energy, hu]) (by simp [hu])

/-- Taking coordinatewise absolute values can only decrease the form.
This uses nonnegativity of the weights, with no connectivity assumption. -/
theorem energy_abs_le (hw : ∀ i j, 0 ≤ W i j) (u : ι → ℝ) :
    energy W (fun i => |u i|) ≤ energy W u := by
  simp only [energy, sub_mulVec, one_mulVec, dotProduct_sub]
  have hsq : (fun i => |u i|) ⬝ᵥ (fun i => |u i|) = u ⬝ᵥ u := by
    simp only [dotProduct, ← sq, sq_abs]
  rw [hsq]
  apply sub_le_sub_left
  simp only [mulVec, dotProduct, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  calc
    u i * (W i j * u j) ≤ |u i * (W i j * u j)| := le_abs_self _
    _ = |u i| * (W i j * |u j|) := by rw [abs_mul, abs_mul, abs_of_nonneg (hw i j)]

lemma abs_sum_pos (hu : u ≠ 0) : 0 < ∑ i, |u i| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact sum_pos' (fun _ _ => abs_nonneg _) ⟨i, mem_univ i, abs_pos.mpr hi⟩

/-- The equality case of absolute-value comparison in the semidefinite case. -/
lemma abs_kernel (hw : ∀ i j, 0 ≤ W i j) (hp : (1 - W).PosSemidef)
    (hu : (1 - W) *ᵥ u = 0) : (1 - W) *ᵥ (fun i => |u i|) = 0 := by
  apply (energy_zero_iff hp).mp
  exact le_antisymm ((energy_abs_le hw u).trans_eq ((energy_zero_iff hp).mpr hu))
    (energy_nonneg hp _)

end ContactProofs.PaperA
