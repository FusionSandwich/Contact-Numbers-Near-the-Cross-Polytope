/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CrossStrain

/-! # Velocities of the added points

Caps and companions in Theorem `th:conditioning`. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- The rows at one point of the configuration. -/
theorem strain_star {X T : Finset (E d)} {x : E d} (hx : x ∈ X) (hT : T ⊆ X)
    (h1 : ∀ y ∈ T, dist x y = 1) (v : E d → E d) :
    2 * ∑ y ∈ T, ⟪x - y, v x - v y⟫^2 ≤ strain X v := by
  have hne : ∀ y ∈ T, x ≠ y := fun y hy h => by
    have := h1 y hy; rw [h,dist_self] at this; norm_num at this
  let A := T.image fun y => (x,y)
  let B := T.image fun y => (y,x)
  have hd : Disjoint A B := by
    rw [disjoint_left]
    rintro a ha hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,h⟩ := mem_image.mp hb
    exact hne z hz (Prod.mk.inj h).1.symm
  have hs : A ∪ B ⊆ X.offDiag := by
    intro a ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_offDiag.mpr ⟨hx,hT hy,hne y hy⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_offDiag.mpr ⟨hT hy,hx,(hne y hy).symm⟩
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs fun a _ _ => by
    split_ifs <;> positivity)
  rw [sum_union hd,sum_image (fun a _ b _ h => (Prod.mk.inj h).2),
    sum_image (fun a _ b _ h => (Prod.mk.inj h).1),two_mul]
  congr 1 <;> refine sum_congr rfl fun y hy => ?_
  · rw [if_pos (h1 y hy)]
  · rw [if_pos (by rw [dist_comm]; exact h1 y hy),← neg_sub x,← neg_sub (v x),inner_neg_neg]

/-- The rows from an added point to poles, once the pole velocities are small. -/
theorem pole_rows {X T : Finset (E d)} {x : E d} {S : ℝ} (hx : x ∈ X) (hc : cross d ⊆ X)
    (hT : T ⊆ cross d) (h1 : ∀ y ∈ T, dist x y = 1) (u : E d → E d) (hS : strain X u ≤ S)
    (hu : 2 * ∑ y ∈ cross d, ‖u y‖^2 ≤ S) : 2 * ∑ y ∈ T, ⟪x - y, u x⟫^2 ≤ 4*S := by
  have h2 := (strain_star hx (hT.trans hc) h1 u).trans hS
  have h3 : 2 * ∑ y ∈ T, ⟪x - y, u y⟫^2 ≤ S := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) hu
    refine le_trans (sum_le_sum fun y hy => ?_)
      (sum_le_sum_of_subset_of_nonneg hT fun y _ _ => sq_nonneg ‖u y‖)
    have h4 := abs_real_inner_le_norm (x - y) (u y)
    rw [← dist_eq_norm,h1 y hy,one_mul] at h4
    exact sq_le_sq' (by linarith [(abs_le.mp h4).1]) (abs_le.mp h4).2
  have h5 : ∑ y ∈ T, ⟪x - y, u x⟫^2 ≤
      2 * ∑ y ∈ T, ⟪x - y, u x - u y⟫^2 + 2 * ∑ y ∈ T, ⟪x - y, u y⟫^2 := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun y _ => ?_
    rw [inner_sub_right]
    nlinarith [sq_nonneg (⟪x - y, u x⟫ - 2*⟪x - y, u y⟫)]
  linarith

/-! ### Caps -/

def capPole (s : Finset (Fin d)) (i : Fin d) : E d := vertex (i,decide (i ∉ s))

theorem capPole_injective (s : Finset (Fin d)) : Function.Injective (capPole s) := fun i j h =>
  (Prod.mk.inj (vertex_injective d h)).1

theorem capPole_mem (s : Finset (Fin d)) (i : Fin d) : capPole s i ∈ cross d :=
  mem_image_of_mem _ (mem_univ _)

theorem capPole_contact (hd : 1 ≤ d) (s : Finset (Fin d)) (i : Fin d) :
    dist (cap s) (capPole s i) = 1 := by
  rw [contact_sq,capPole,vertex]
  by_cases h : i ∈ s
  · simp [h,(cap_axis hd s i).2]
  · simp [h,(cap_axis hd s i).1]

theorem capPole_inner (s : Finset (Fin d)) (i : Fin d) (u : E d) :
    ⟪capPole s i, u⟫ = (if i ∈ s then (-1:ℝ) else 1) * u i / Real.sqrt 2 := by
  have := axis_inner u i
  rw [real_inner_comm] at this
  by_cases h : i ∈ s
  · simp only [capPole,vertex,h,not_true_eq_false,decide_false,Bool.false_eq_true,if_false,if_true]
    rw [inner_neg_left,this]; ring
  · simp only [capPole,vertex,h,not_false_eq_true,decide_true,if_true,if_false]
    rw [this]; ring

theorem cap_gram (hd : 1 ≤ d) (s : Finset (Fin d)) (u : E d) :
    ‖u‖^2 ≤ 2 * ∑ i, ⟪cap s - capPole s i, u⟫^2 := by
  have r0 : Real.sqrt 2 ≠ 0 := by positivity
  have r2 : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  have hr : 0 < capRoot d - 1 := by linarith [root_gt_one hd]
  set l := ⟪cap s, u⟫ with hl
  let σ : Fin d → ℝ := fun i => if i ∈ s then -1 else 1
  have hσ (i) : σ i^2 = 1 := by simp only [σ]; split_ifs <;> norm_num
  have h1 : ∑ i, σ i * u i = l * (Real.sqrt 2 * (capRoot d - 1)) := by
    rw [hl,PiLp.inner_apply,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply,conj_trivial,cap_apply,σ]
    field_simp
  have h2 : 2 * ∑ i, ⟪cap s - capPole s i, u⟫^2 =
      ∑ i, (2*l^2 - 2*Real.sqrt 2*l*(σ i * u i) + u i^2) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [inner_sub_left,← hl,capPole_inner]
    change 2*(l - σ i * u i/Real.sqrt 2)^2 = _
    have h3 : (σ i * u i/Real.sqrt 2)^2 = u i^2/2 := by rw [div_pow,mul_pow,hσ,r2,one_mul]
    have h4 : 2*(l*(σ i * u i/Real.sqrt 2)) = Real.sqrt 2*l*(σ i * u i) := by
      field_simp; rw [r2]; ring
    linear_combination 2*h3 - 2*h4
  rw [h2,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum,h1,EuclideanSpace.real_norm_sq_eq]
  have h5 : (d:ℝ)*(2*l^2) - 2*Real.sqrt 2*l*(l*(Real.sqrt 2*(capRoot d - 1))) =
      2*l^2*(capRoot d - 1)^2 := by
    have := root_sq d
    linear_combination (-2*l^2)*this - 2*l^2*(capRoot d - 1)*r2
  rw [h5]
  have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg l)) (sq_nonneg (capRoot d - 1))
  linarith

theorem cap_velocity (hd : 1 ≤ d) (s : Finset (Fin d)) {X : Finset (E d)} {S : ℝ}
    (hx : cap s ∈ X) (hc : cross d ⊆ X) (u : E d → E d) (hS : strain X u ≤ S)
    (hu : 2 * ∑ y ∈ cross d, ‖u y‖^2 ≤ S) : ‖u (cap s)‖^2 ≤ 4*S := by
  have h := pole_rows (T := univ.image (capPole s)) hx hc
    (fun y hy => by obtain ⟨i,-,rfl⟩ := mem_image.mp hy; exact capPole_mem s i)
    (fun y hy => by obtain ⟨i,-,rfl⟩ := mem_image.mp hy; exact capPole_contact hd s i) u hS hu
  rw [sum_image fun a _ b _ h => capPole_injective s h] at h
  exact (cap_gram hd s _).trans h

/-! ### Companions -/

/-- Vectors with Gram matrix `I + 11ᵀ` that span a hyperplane. -/
theorem gram_span {ι : Type*} [Fintype ι] (ρ : ι → E d) (hc : Fintype.card ι + 1 = d)
    (hρ : ∀ i j, ⟪ρ i, ρ j⟫ = 1 + if i = j then 1 else 0) {N u : E d} (hN : N ≠ 0)
    (h1 : ∀ i, ⟪ρ i, N⟫ = 0) (hu : ⟪N, u⟫ = 0) : ‖u‖^2 ≤ ∑ i, ⟪ρ i, u⟫^2 := by
  have gram (c : ι → ℝ) (i : ι) : ⟪ρ i, ∑ j, c j • ρ j⟫ = ∑ j, c j + c i := by
    rw [inner_sum]
    simp only [inner_smul_right,hρ,mul_add,mul_one,sum_add_distrib,mul_ite,mul_zero]
    simp
  have norm (c : ι → ℝ) : ‖∑ j, c j • ρ j‖^2 = (∑ j, c j)^2 + ∑ j, c j^2 := by
    rw [← real_inner_self_eq_norm_sq]
    nth_rewrite 1 [sum_inner]
    simp only [real_inner_smul_left,gram,mul_add,sum_add_distrib,← sum_mul,← pow_two]
  have hli : LinearIndependent ℝ ρ := by
    rw [Fintype.linearIndependent_iff]
    intro c h i
    have := norm c
    rw [h,norm_zero] at this
    have h2 : 0 ≤ ∑ j, c j^2 := sum_nonneg fun j _ => sq_nonneg _
    have h3 : c i^2 ≤ ∑ j, c j^2 := single_le_sum (f := fun j => c j^2) (fun j _ => sq_nonneg _) (mem_univ i)
    have : c i^2 = 0 := by nlinarith [sq_nonneg (∑ j, c j),sq_nonneg (c i)]
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  let V := Submodule.span ℝ (Set.range ρ)
  have hV : V = (ℝ ∙ N)ᗮ := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (h1 i)
    · have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ N)
      rw [finrank_span_singleton hN,finrank_euclideanSpace,Fintype.card_fin] at h2
      rw [finrank_span_eq_card hli]
      omega
  have hm : u ∈ V := by
    rw [hV]; exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hu
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  rw [norm]
  simp only [gram]
  have h2 : ∑ i, (∑ j, c j + c i)^2 = (Fintype.card ι + 2)*(∑ j, c j)^2 + ∑ i, c i^2 := by
    simp only [add_sq,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [h2]
  have : (0:ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  nlinarith [mul_nonneg this (sq_nonneg (∑ j, c j)),sq_nonneg (∑ j, c j)]

#print axioms cap_velocity
#print axioms gram_span
end ContactProofs.PaperA
