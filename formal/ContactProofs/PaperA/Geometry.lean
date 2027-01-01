/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.AffineEnergy
import ContactProofs.PaperA.Locus

/-! # The two common-contact bounds of Lemma `lem:geometry` -/

open Classical Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {B : Finset (E d)} {x y : E d}

private theorem contact_moment (hx : ∀ b ∈ B, dist x b = 1) (u : B → ℝ) :
    ‖moment B u - (∑ i, u i) • x‖ ^ 2 = ‖moment B u‖ ^ 2 + (∑ i, u i) ^ 2 -
      (∑ i, u i) * second B u := by
  have he : second B u = (1 - ‖x‖^2) * (∑ i, u i) + 2 * ⟪x,moment B u⟫ := by
    simp only [second, moment, weighted_apply, smul_eq_mul, inner_sum,
      real_inner_smul_right, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have h := hx _ i.property
    rw [dist_eq_norm] at h
    have hh := norm_sub_sq_real x i.val
    rw [h,one_pow] at hh
    linear_combination -u i * hh
  rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x (moment B u),
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, he]
  ring

/-- The parallelogram identity gives strict positivity when the two
centres are more than sqrt(2) apart. -/
theorem common_energy (hb : Separated B) (hx : ∀ b ∈ B, dist x b = 1)
    (hy : ∀ b ∈ B, dist y b = 1) (hd : 2 < dist x y ^ 2)
    (v : B → ℝ) (hv : v ≠ 0) : 0 < energy (N B) v := by
  let u := fun i => |v i|
  let s := ∑ i, u i
  let a := moment B u - s • x
  let b := moment B u - s • y
  have hp : 0 < s := abs_sum_pos hv
  have he : ‖a - b‖ ^ 2 = s^2 * dist x y ^ 2 := by
    have h : a - b = s • (y - x) := by
      dsimp only [a,b]
      rw [smul_sub]
      abel
    rw [h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, dist_comm x y, dist_eq_norm]
  have ht : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have hn := sq_nonneg ‖a + b‖
    rw [norm_add_sq_real] at hn
    rw [norm_sub_sq_real]
    linarith
  rw [he] at ht
  dsimp only [a,b,s] at ht
  rw [contact_moment hx, contact_moment hy] at ht
  have hpos := mul_pos (sq_pos_of_pos hp) (sub_pos.mpr hd)
  dsimp only [s] at hpos
  refine lt_of_lt_of_le ?_ (energy_abs_le (N_nonneg B hb) v)
  change 0 < energy (N B) u
  rw [energy_formula]
  linarith only [ht,hpos]

/-- First assertion of Lemma `lem:geometry`. If the centres were farther
apart, the contacts would affinely span the entire ambient space. -/
theorem common_pair (hb : Separated B) (hn : d + 1 ≤ B.card)
    (hx : ∀ b ∈ B, dist x b = 1) (hy : ∀ b ∈ B, dist y b = 1) :
    dist x y ^ 2 ≤ 2 := by
  by_contra! hd
  have hi := affine_of_energy (common_energy hb hx hy hd)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < B.card by omega)
  let a : B := ⟨w,hw⟩
  have ht : directions a = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [directions_dim a hi, show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin]
    have := affine_size hi
    omega
  have h := contact_orthogonal a hx hy
  rw [ht, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot, sub_eq_zero] at h
  rw [h,dist_self] at hd
  norm_num at hd

theorem simplex_size (h : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → dist x y = 1) : B.card ≤ d + 1 :=
  affine_size (simplex_affine h)

def GeometryLemma : Prop :=
  (∀ d : ℕ, ∀ B : Finset (E d), Separated B → d + 1 ≤ B.card →
    ∀ x y : E d, (∀ b ∈ B, dist x b = 1) → (∀ b ∈ B, dist y b = 1) → dist x y ^ 2 ≤ 2) ∧
  (∀ d : ℕ, 4 ≤ d → ∀ W B : Finset (E d), Separated W → W.card = d - 1 →
    AffineIndependent ℝ (fun i : W => i.val) → Separated B →
    (∀ x ∈ B, ∀ w ∈ W, dist x w = 1) → B.card ≤ 4)

theorem geometry_lemma : GeometryLemma := by
  constructor
  · exact fun _ _ hb hn _ _ => common_pair hb hn
  · intro d hd W B hw hn hi
    exact common_plane (by omega) hw hi (by omega)

#print axioms common_energy
#print axioms geometry_lemma
#print axioms simplex_size
end ContactProofs.PaperA
