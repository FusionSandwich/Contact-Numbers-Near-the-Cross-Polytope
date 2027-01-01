/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.NearOrthonormal

/-! # Theorem `th:motif`: recognition of the cross-polytope -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {δ : ℝ}

/-- `2d` separated points in `d` pairs, any two from different pairs being `δ`-short. -/
def Motif (δ : ℝ) (p : Fin d → Bool → E d) : Prop :=
  (∀ i, 1 ≤ dist (p i true) (p i false)) ∧
  ∀ i j s t, i ≠ j → 1 ≤ dist (p i s) (p j t) ∧ dist (p i s) (p j t) ^ 2 ≤ 1 + δ

private theorem averages (x y z w : E d) {δ : ℝ}
    (h1 : 1 ≤ dist x z ^ 2 ∧ dist x z ^ 2 ≤ 1 + δ) (h2 : 1 ≤ dist x w ^ 2 ∧ dist x w ^ 2 ≤ 1 + δ)
    (h3 : 1 ≤ dist y z ^ 2 ∧ dist y z ^ 2 ≤ 1 + δ) (h4 : 1 ≤ dist y w ^ 2 ∧ dist y w ^ 2 ≤ 1 + δ) :
    |⟪x - y, z - w⟫| ≤ δ ∧
    |⟪(1/2:ℝ) • (x + y) - (1/2:ℝ) • (z + w), x - y⟫| ≤ δ/2 ∧
    1 ≤ ‖(1/2:ℝ) • (x + y) - (1/2:ℝ) • (z + w)‖^2 + (‖x - y‖^2 + ‖z - w‖^2)/4 ∧
    ‖(1/2:ℝ) • (x + y) - (1/2:ℝ) • (z + w)‖^2 + (‖x - y‖^2 + ‖z - w‖^2)/4 ≤ 1 + δ := by
  simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right] at *
  simp only [real_inner_comm x y, real_inner_comm x z, real_inner_comm x w,
    real_inner_comm y z, real_inner_comm y w, real_inner_comm z w] at *
  rw [abs_le, abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

/-- Theorem `th:motif`. -/
theorem motif (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / (2*d)) (p : Fin d → Bool → E d)
    (hp : Motif δ p) :
    ∃ (c : E d) (u : OrthonormalBasis (Fin d) ℝ (E d)), ∀ i,
      dist (p i true) (c + (1 / Real.sqrt 2) • u i) ≤ 3 * Real.sqrt d * δ ∧
      dist (p i false) (c - (1 / Real.sqrt 2) • u i) ≤ 3 * Real.sqrt d * δ := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hdδ : d * δ ≤ 1/2 := by
    rw [le_div_iff₀ (by positivity)] at hδ
    linarith
  let g := fun i => p i true - p i false
  let m := fun i => (1/2:ℝ) • (p i true + p i false)
  have sq1 : ∀ {t : ℝ}, 1 ≤ t → 1 ≤ t^2 := fun h => one_le_pow₀ h
  have key : ∀ i j, i ≠ j → |⟪g i, g j⟫| ≤ δ ∧ |⟪m i - m j, g i⟫| ≤ δ/2 ∧
      1 ≤ ‖m i - m j‖^2 + (‖g i‖^2 + ‖g j‖^2)/4 ∧
      ‖m i - m j‖^2 + (‖g i‖^2 + ‖g j‖^2)/4 ≤ 1 + δ := fun i j hij => by
    have q := fun s t => hp.2 i j s t hij
    exact averages _ _ _ _ ⟨sq1 (q true true).1,(q true true).2⟩ ⟨sq1 (q true false).1,(q true false).2⟩
      ⟨sq1 (q false true).1,(q false true).2⟩ ⟨sq1 (q false false).1,(q false false).2⟩
  have hg1 : ∀ i, 1 ≤ ‖g i‖^2 := fun i => by
    have := hp.1 i
    rw [dist_eq_norm] at this
    exact sq1 this
  -- lower bound for the Gram form
  have gram : ∀ x : E d, (1/2) * ∑ i, x i ^ 2 ≤ ‖columns g x‖^2 := by
    intro x
    have h1 : ‖columns g x‖^2 = ∑ i, ∑ j, x i * x j * ⟪g i, g j⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [columns, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
        real_inner_smul_left, real_inner_smul_right]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm]; ring
    have h2 : ∀ i j, (if i = j then x i ^ 2 else 0) - δ * (|x i| * |x j|) ≤ x i * x j * ⟪g i, g j⟫ := by
      intro i j
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, real_inner_self_eq_norm_sq]
        have : 0 ≤ δ * (|x i| * |x i|) := by positivity
        nlinarith [hg1 i, sq_nonneg (x i)]
      · rw [if_neg hij]
        have h3 := (key i j hij).1
        have h4 : |x i * x j * ⟪g i, g j⟫| ≤ (|x i| * |x j|) * δ := by
          rw [abs_mul, abs_mul]
          gcongr
        have := (abs_le.mp h4).1
        linarith
    have h5 : (∑ i, |x i|)^2 ≤ d * ∑ i, x i ^2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d))) (f := fun i => |x i|)
      simpa using this
    have h6 : ∑ i, ∑ j, ((if i = j then x i ^ 2 else 0) - δ * (|x i| * |x j|)) =
        ∑ i, x i ^ 2 - δ * (∑ i, |x i|)^2 := by
      simp only [sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
      rw [sq (∑ i, |x i|), sum_mul_sum, mul_sum]
      simp only [mul_sum]
    rw [h1]
    refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ => h2 i j)
    rw [h6]
    have h7 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h5 h0, mul_le_mul_of_nonneg_right hdδ h7]
  have inj : Function.Injective (columns g) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have := gram x
    rw [hx, norm_zero] at this
    have h7 : ∑ i, x i ^ 2 = 0 :=
      le_antisymm (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
    ext i
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h7 i (mem_univ i)
    simpa using this
  have small : ∀ i j, ‖m i - m j‖^2 ≤ 2*d*δ^2 := by
    intro i j
    by_cases hij : i = j
    · subst hij
      simp only [sub_self, norm_zero]
      rw [zero_pow two_ne_zero]
      exact mul_nonneg (by linarith) (sq_nonneg _)
    obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective.mp inj) (m i - m j)
    have hv : ∀ k, |⟪m i - m j, g k⟫| ≤ δ := by
      intro k
      by_cases hki : k = i
      · subst hki
        exact (key k j hij).2.1.trans (by linarith)
      by_cases hkj : k = j
      · subst hkj
        have := (key k i hki).2.1
        rw [← neg_sub (m k), inner_neg_left, abs_neg]
        linarith
      have h1 := (key k i hki).2.1
      have h2 := (key k j hkj).2.1
      have h3 : m i - m j = (m k - m j) - (m k - m i) := by abel
      rw [h3, inner_sub_left]
      have h4 := abs_le.mp h1
      have h5 := abs_le.mp h2
      rw [abs_le]
      constructor <;> linarith [h4.1,h4.2,h5.1,h5.2]
    have h1 : ‖m i - m j‖^2 = ∑ k, x k * ⟪m i - m j, g k⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      nth_rewrite 2 [← hx]
      simp [columns, inner_sum, real_inner_smul_right]
    have h2 := sum_mul_sq_le_sq_mul_sq univ (fun k => x k) (fun k => ⟪m i - m j, g k⟫)
    have h3 : ∑ k, ⟪m i - m j, g k⟫^2 ≤ d * δ^2 := by
      calc _ ≤ ∑ _k : Fin d, δ^2 := sum_le_sum fun k _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hv k) 2
        _ = _ := by simp
    have h4 := gram x
    rw [hx] at h4
    rw [← h1] at h2
    have h5 : 0 ≤ ∑ k, x k ^2 := sum_nonneg fun _ _ => sq_nonneg _
    have h6 : (‖m i - m j‖^2)^2 ≤ (2 * ‖m i - m j‖^2) * (d * δ^2) :=
      h2.trans (mul_le_mul (by linarith) h3 (sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
    by_cases h7 : ‖m i - m j‖^2 = 0
    · rw [h7]; positivity
    · have h8 : 0 < ‖m i - m j‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h7)
      by_contra! h9
      nlinarith
  have hdd : d * δ^2 ≤ δ/2 := by nlinarith
  have len : ∀ i, |‖g i‖^2 - 2| ≤ 6*δ := by
    have pair : ∀ i j, i ≠ j → |(‖g i‖^2 - 2) + (‖g j‖^2 - 2)| ≤ 4*δ := by
      intro i j hij
      obtain ⟨_,_,h1,h2⟩ := key i j hij
      have h3 := small i j
      have h4 := sq_nonneg ‖m i - m j‖
      rw [abs_le]
      constructor <;> linarith
    intro i
    obtain ⟨j,hj⟩ : ∃ j : Fin d, j ≠ i := by
      have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr (by omega)
      exact exists_ne i
    obtain ⟨k,hk⟩ : ∃ k : Fin d, k ∉ ({i,j} : Finset (Fin d)) := by
      by_contra! hc
      have h1 : (univ : Finset (Fin d)) ⊆ {i,j} := fun k _ => hc k
      have h2 := card_le_card h1
      have h3 := card_le_two (a := i) (b := j)
      rw [card_univ, Fintype.card_fin] at h2
      omega
    simp only [mem_insert, mem_singleton, not_or] at hk
    have h1 := abs_le.mp (pair i j hj.symm)
    have h2 := abs_le.mp (pair i k (Ne.symm hk.1))
    have h3 := abs_le.mp (pair j k (Ne.symm hk.2))
    rw [abs_le]
    constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]
  let r := Real.sqrt 2
  have hr : 0 < r := by simp only [r]; positivity
  have hrr : r * r = 2 := Real.mul_self_sqrt (by norm_num)
  let h := fun i => (1/r) • g i
  have hh : ∀ i j, ⟪h i, h j⟫ = ⟪g i, g j⟫/2 := by
    intro i j
    simp only [h]
    rw [real_inner_smul_left, real_inner_smul_right, ← hrr]
    field_simp
  have injh : Function.Injective (columns h) := by
    have he : ∀ x, columns h x = (1/r) • columns g x := by
      intro x
      simp only [columns, LinearMap.coe_mk, AddHom.coe_mk, h, smul_sum]
      exact sum_congr rfl fun i _ => by rw [smul_comm]
    intro x y hxy
    rw [he, he] at hxy
    exact inj (smul_right_injective _ (by positivity : (1/r) ≠ 0) hxy)
  obtain ⟨u,hu⟩ := near_orthonormal h injh
  have sd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  have sdd : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (by linarith)
  have hu2 : ∀ i, ‖h i - u i‖ ≤ (19/10) * Real.sqrt d * δ := by
    intro i
    have h1 : ∑ j, (⟪h j, h i⟫ - if j = i then 1 else 0) ^ 2 ≤
        ∑ j, (δ^2/4 + if j = i then 9*δ^2 else 0) := by
      refine sum_le_sum fun j _ => ?_
      rw [hh]
      by_cases hij : j = i
      · subst hij
        rw [if_pos rfl, if_pos rfl, real_inner_self_eq_norm_sq]
        have h2 := abs_le.mp (len j)
        have : (‖g j‖^2/2 - 1)^2 ≤ (3*δ)^2 := by
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ?_) 2
          constructor <;> linarith [h2.1,h2.2]
        nlinarith [sq_nonneg δ]
      · rw [if_neg hij, if_neg hij, sub_zero, add_zero]
        have h2 := (key j i hij).1
        have : (⟪g j, g i⟫/2)^2 ≤ (δ/2)^2 := by
          rw [← sq_abs]
          refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
          rw [abs_div, abs_two]
          linarith
        linarith
    have h3 : ∑ j, (δ^2/4 + if j = i then 9*δ^2 else 0) = d*(δ^2/4) + 9*δ^2 := by
      rw [sum_add_distrib]
      simp
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
    refine ((hu i).trans h1).trans ?_
    rw [h3]
    have : ((19/10) * Real.sqrt d * δ)^2 = (361/100) * d * δ^2 := by
      linear_combination (361/100) * δ^2 * sdd
    rw [this]
    nlinarith [sq_nonneg δ]
  let c := (1/(d:ℝ)) • ∑ i, m i
  have hc : ∀ i, ‖m i - c‖ ≤ (3/2) * Real.sqrt d * δ := by
    intro i
    have h1 : m i - c = (1/(d:ℝ)) • ∑ j, (m i - m j) := by
      simp only [c]
      rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by linarith), one_smul]
    have h2 : ∀ j, ‖m i - m j‖ ≤ (3/2) * Real.sqrt d * δ := by
      intro j
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      have : ((3/2) * Real.sqrt d * δ)^2 = (9/4) * d * δ^2 := by
        linear_combination (9/4) * δ^2 * sdd
      rw [this]
      nlinarith [small i j, sq_nonneg δ]
    rw [h1, norm_smul]
    calc _ ≤ ‖1/(d:ℝ)‖ * ∑ _j : Fin d, ((3/2) * Real.sqrt d * δ) := by
          gcongr
          exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => h2 j)
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Real.norm_of_nonneg (by positivity)]
          field_simp
  have hr1 : 1/r ≤ 5/7 := by
    rw [div_le_div_iff₀ hr (by norm_num)]
    nlinarith
  have hhalf : ∀ i, (1/r) • h i = (1/2:ℝ) • g i := by
    intro i
    simp only [h]
    rw [smul_smul, ← hrr]
    congr 1
    field_simp
  have hf : ∀ i, ‖(1/r) • (h i - u i)‖ ≤ (19/14) * Real.sqrt d * δ := by
    intro i
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (5/7) * ((19/10) * Real.sqrt d * δ) :=
          mul_le_mul hr1 (hu2 i) (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  refine ⟨c,u,fun i => ⟨?_,?_⟩⟩
  · have h1 : p i true - (c + (1/r) • u i) = (m i - c) + (1/r) • (h i - u i) := by
      rw [smul_sub, hhalf]
      simp only [m, g]
      module
    rw [dist_eq_norm, h1]
    refine (norm_add_le _ _).trans ?_
    have := mul_nonneg sd.le h0
    linarith [hc i, hf i]
  · have h1 : p i false - (c - (1/r) • u i) = (m i - c) - (1/r) • (h i - u i) := by
      rw [smul_sub, hhalf]
      simp only [m, g]
      module
    rw [dist_eq_norm, h1]
    refine (norm_sub_le _ _).trans ?_
    have := mul_nonneg sd.le h0
    linarith [hc i, hf i]

#print axioms motif

end ContactProofs.PaperA
