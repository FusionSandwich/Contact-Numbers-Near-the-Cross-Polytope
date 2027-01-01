/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SquareOrder

/-! # The local square-root constant of the odd-square example: upper bound -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.Square

variable {t n : ℕ} (ht : 2 ≤ t)
include ht

theorem label_conditioned {p : Fin n → E (dim t)} (hp : SepL p) (hX : univ.image p = config t) :
    Conditioned p (1/3) := by
  intro z hz
  obtain ⟨w,hw⟩ := extend_label hp.injective z.ofLp
  have hwz : (WithLp.toLp 2 fun i => w (p i) : Vel (dim t) n) = z := by ext1 i; exact hw i
  have h1 := strain_label hp w
  rw [hwz, hX] at h1
  obtain ⟨v,hv,h2⟩ := conditioned_field ht w (H := ‖edgeMap p z‖^2/2) (by linarith)
  let u : Vel (dim t) n := WithLp.toLp 2 fun i => v (p i)
  have hm : ∀ i, p i ∈ config t := fun i => hX ▸ mem_image_of_mem _ (mem_univ i)
  have hu : u ∈ LinearMap.ker (edgeMap p) := by
    rw [LinearMap.mem_ker, edgeMap_zero hp]
    exact fun i j hij => hv _ (hm i) _ (hm j) hij
  have h3 : ‖z‖^2 ≤ ‖z - u‖^2 := by
    have : ⟪z,u⟫ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp hz u hu
    rw [norm_sub_sq_real, this]
    nlinarith [sq_nonneg ‖u‖]
  have h4 : ‖z - u‖^2 = ∑ x ∈ config t, ‖w x - v x‖^2 := by
    rw [← hX, sum_image fun a _ b _ h => hp.injective h, PiLp.norm_sq_eq_of_L2]
    exact sum_congr rfl fun i _ => by rw [hw]; rfl
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [mul_pow]
  nlinarith [sq_nonneg ‖edgeMap p z‖]

theorem label_curvature {p : Fin n → E (dim t)} (hp : SepL p) (hX : univ.image p = config t) :
    ∀ u ∈ flexes p, ∀ w, 1/(224*dim t) * ‖u‖^2 ≤ ‖edgeForm (pairsL 0 p) u u + edgeMap p w‖ := by
  intro u hu w
  have hd : (0:ℝ) < dim t := by exact_mod_cast (last t).pos
  have hm : ∀ i, p i ∈ config t := fun i => hX ▸ mem_image_of_mem _ (mem_univ i)
  obtain ⟨hu1,hu2⟩ := Submodule.mem_inf.mp hu
  obtain ⟨v,hv⟩ := extend_label hp.injective u.ofLp
  have hvm : Motion (config t) v := by
    rw [LinearMap.mem_ker, edgeMap_zero hp] at hu2
    intro x hx y hy hxy
    rw [← hX] at hx hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [hv, hv]; exact hu2 i j hxy
  obtain ⟨β,hβ,-⟩ := flex_space ht v hvm
  have htr : TrivialL p fun i => u i - flex t β (p i) := by
    rw [← hX] at hβ
    have := trivial_iff.mp hβ
    convert this using 2 with i
    simp only [Function.comp_apply]; rw [hv]
  obtain ⟨w',hw'⟩ := bent_shift (u := u.ofLp) (v := fun i => flex t β (p i)) w.ofLp htr
  obtain ⟨g,hg⟩ := extend_label hp.injective w'
  set e := ‖edgeForm (pairsL 0 p) u u + edgeMap p w‖ with he
  have h1 : edgeForm (pairsL 0 p) u u + edgeMap p w =
      edgeForm (pairsL 0 p) (WithLp.toLp 2 fun i => flex t β (p i)) (WithLp.toLp 2 fun i => flex t β (p i)) +
        edgeMap p (WithLp.toLp 2 fun i => g (p i)) := by
    ext a
    rw [PiLp.add_apply, PiLp.add_apply, edgeForm_apply, edgeForm_apply, edgeMap_apply, edgeMap_apply]
    split_ifs
    · rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      simp only [hg]
      exact hw' a.1 a.2
    · rfl
  have h2 := bend_label hp (flex t β) g
  rw [← h1, ← he, hX] at h2
  have h3 : ∀ i, β i^2 ≤ 56*dim t*e := curvature ht (norm_nonneg _) h2.le
  have h4 : ‖u‖^2 ≤ ∑ i, β i^2 := by
    let T : Vel (dim t) n := WithLp.toLp 2 fun i => flex t β (p i)
    have a1 : u - T ∈ trivialSpace p := htr
    have a2 : ⟪u, u - T⟫ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp hu1 _ a1
    have a3 : ‖u‖^2 ≤ ‖T‖^2 := by
      have : T = u - (u - T) := by abel
      rw [this, norm_sub_sq_real, a2]
      nlinarith [sq_nonneg ‖u - T‖]
    refine a3.trans (le_of_eq ?_)
    have a4 : ‖T‖^2 = ∑ x ∈ config t, ‖flex t β x‖^2 := by
      rw [← hX, sum_image fun a _ b _ h => hp.injective h, PiLp.norm_sq_eq_of_L2]
    have a5 : ∑ x ∈ cross (dim t), ‖flex t β x‖^2 = 0 :=
      sum_eq_zero fun x hx => by rw [flex_core ht β hx, norm_zero, zero_pow two_ne_zero]
    rw [a4, config, sum_union (by
      rw [disjoint_left]; intro x h4 h5
      obtain ⟨i,_,rfl⟩ := mem_image.mp h5
      exact point_not_core ht i h4), sum_image fun a _ b _ h => point_injective ht h, a5, zero_add]
    refine sum_congr rfl fun i _ => ?_
    have a6 : ‖(EuclideanSpace.single (last t) 1 : E (dim t))‖ = 1 := by simp
    rw [flex_point ht, norm_smul, mul_pow, a6, Real.norm_eq_abs, sq_abs, one_pow, mul_one]
  have h5 : ∑ i, β i^2 ≤ 4*(56*dim t*e) := by
    refine (sum_le_sum fun i _ => h3 i).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith

/-- The local estimate with constant `30 d`. -/
theorem upper_constant {p : Fin n → E (dim t)} (hp : SepL p) (hX : univ.image p = config t) :
    NearWith (30*dim t) (1/2) (fourValue (dim t)) p := by
  have hf : (pairsL 0 p).card = fourValue (dim t) := by rw [← hp.contacts, hX, config_contacts ht]
  have hd8 : (8:ℝ) ≤ dim t := by exact_mod_cast big ht
  have hn : n = 2*dim t+4 := by rw [← config_card ht, ← hX, image_cardL hp]
  have hd0 : (0:ℝ) < dim t := by linarith
  have hs1 : 1 ≤ Real.sqrt (2*n) := by
    rw [Real.one_le_sqrt, hn]; push_cast; linarith
  refine near_of_bound_explicit hp hf (R := 1/(224*dim t)*(1/3)/(16*Real.sqrt (2*n)^2)) (by positivity)
    fun z hz hR δ hδ h i => ?_
  have h1 := site_quadratic hp (by norm_num) (label_conditioned ht hp hX) (κ := 1/(224*dim t)) (by positivity)
    (le_trans (by rw [div_le_one (by positivity)]; linarith) hs1) (label_curvature ht hp hX) hz hR hδ.le h i
  have h2 : Real.sqrt (pairsL 0 p).card ≤ 2*dim t := by
    rw [hf, Real.sqrt_le_left (by positivity)]
    have : fourValue (dim t) ≤ (2*dim t)^2 := by
      have := big ht
      unfold fourValue; split_ifs <;> nlinarith
    exact_mod_cast this
  rw [← Real.sqrt_eq_rpow]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hδ.le]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hδ.le)
  rw [div_div_eq_mul_div, div_one]
  nlinarith

#print axioms upper_constant

end ContactProofs.PaperA.Square
