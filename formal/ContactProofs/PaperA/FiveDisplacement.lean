/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FiveInverse

/-! # The displacement constant four for thirteen points in dimension five

Corollary `cor:fiveconstant`. -/

open Finset
noncomputable section
namespace ContactProofs.PaperA

theorem five_bound {z : Vel 5 13} (hz : z ∈ aligned exceptionPoint) {δ U : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ j l, |Real.sqrt 2 * z j l| ≤ U)
    (hx : ∀ i j, dist (exceptionPoint i) (exceptionPoint j) = 1 →
      1 ≤ dist (exceptionPoint i + z i) (exceptionPoint j + z j)^2 ∧
      dist (exceptionPoint i + z i) (exceptionPoint j + z j)^2 ≤ 1 + δ) (i : Fin 13) (k : Fin 5) :
    |Real.sqrt 2 * z i k| ≤ 15/7*(δ + 10*U^2) := by
  have h' := fun e => hx _ _ ((exception_contact _ _).mpr (FiveConstant.edges_contact e).2)
  fin_cases i
  · exact FiveConstant.bound FiveConstant.row0 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row1 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row2 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row3 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row4 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row5 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row6 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row7 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row8 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row9 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row10 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row11 hz hδ hU h' k
  · exact FiveConstant.bound FiveConstant.row12 hz hδ hU h' k

/-- The local form: after least-squares alignment the coordinate errors, in the scale of the
table, are at most `1/150`. Then every point is within `4 δ` of the model. -/
theorem five_local {z : Vel 5 13} (hz : z ∈ aligned exceptionPoint) {δ : ℝ} (hδ : 0 ≤ δ)
    (hU : ∀ j l, |Real.sqrt 2 * z j l| ≤ 1/150)
    (hx : ∀ i j, dist (exceptionPoint i) (exceptionPoint j) = 1 →
      1 ≤ dist (exceptionPoint i + z i) (exceptionPoint j + z j)^2 ∧
      dist (exceptionPoint i + z i) (exceptionPoint j + z j)^2 ≤ 1 + δ) (i : Fin 13) :
    ‖z i‖ ≤ 4*δ := by
  obtain ⟨⟨a,b⟩,-,hm⟩ := exists_max_image (univ : Finset (Fin 13 × Fin 5))
    (fun a => |Real.sqrt 2 * z a.1 a.2|) univ_nonempty
  set U := |Real.sqrt 2 * z a b| with hUd
  have h1 : U ≤ 15/7*(δ + 10*U^2) :=
    five_bound hz hδ (fun j l => hm (j,l) (mem_univ _)) hx a b
  have h2 : U ≤ 1/150 := hU a b
  have h0 : 0 ≤ U := abs_nonneg _
  have h3 : U ≤ 5/2*δ := by nlinarith [mul_le_mul_of_nonneg_left h2 h0]
  have h4 : 2*‖z i‖^2 ≤ 5*U^2 := by
    rw [EuclideanSpace.norm_sq_eq,mul_sum]
    have : ∀ l ∈ (univ : Finset (Fin 5)), 2*‖z i l‖^2 ≤ U^2 := by
      intro l _
      have h5 := pow_le_pow_left₀ (abs_nonneg _) (hm (i,l) (mem_univ _)) 2
      rw [sq_abs,mul_pow,Real.sq_sqrt (by norm_num)] at h5
      rw [Real.norm_eq_abs,sq_abs]
      exact h5
    have h6 := sum_le_sum this
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h6
    exact_mod_cast h6
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have h5 := pow_le_pow_left₀ h0 h3 2
  nlinarith [sq_nonneg δ]

/-- For all small tolerances the displacement constant of `Stable 5 13 57` may be taken to be
four. -/
theorem five_constant : ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ X : Finset (E 5), X.card = 13 →
    Separated X → 57 ≤ shortPairs δ X → ∃ φ : E 5 → E 5, Set.InjOn φ X ∧
      Congruent extended (X.image φ) ∧ (∀ x ∈ X, dist x (φ x) ≤ 4 * δ) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (dist x y ^ 2 ≤ 1 + δ ↔ dist (φ x) (φ y) = 1) := by
  classical
  obtain ⟨δ₀,hδ₀,C,h⟩ := five_all.2.2
  let c := |C| + 1
  have hc : 0 < c := by positivity
  refine ⟨min δ₀ (1/(1000*c)),lt_min hδ₀ (by positivity),fun δ hδ hle X hn hX hf => ?_⟩
  obtain ⟨φ,hinj,h1,h2,h3,h4,h5⟩ := h δ hδ (hle.trans (min_le_left _ _)) X hn hX hf
  obtain ⟨f,hf'⟩ := five_unique.mp ⟨h1,h2,h3⟩
  have hx (i : Fin 13) : ∃ x ∈ X, φ x = f (exceptionPoint i) :=
    mem_image.mp (hf' ▸ mem_image_of_mem f (mem_image_of_mem _ (mem_univ i)))
  choose x hxX hxφ using hx
  have hsmall : c*δ ≤ 1/1000 := by
    have := mul_le_mul_of_nonneg_left (hle.trans (min_le_right _ _)) hc.le
    rwa [show c*(1/(1000*c)) = 1/1000 by field_simp] at this
  have hd (i) : dist (f.symm (x i)) (exceptionPoint i) ≤ c*δ := by
    rw [← f.isometry.dist_eq,f.apply_symm_apply,← hxφ]
    refine (h4 _ (hxX i)).trans (mul_le_mul_of_nonneg_right ?_ hδ)
    exact (le_abs_self C).trans (by simp [c])
  obtain ⟨g,z,hz,hg,hmin⟩ := exists_aligned (fun i => f.symm (x i)) exceptionPoint
  have hzn : ‖z‖^2 ≤ 13*(c*δ)^2 := by
    refine (hmin (IsometryEquiv.refl _)).trans ?_
    have : ∀ i ∈ (univ : Finset (Fin 13)), dist (f.symm (x i)) (exceptionPoint i)^2 ≤ (c*δ)^2 :=
      fun i _ => pow_le_pow_left₀ dist_nonneg (hd i) 2
    have h6 := sum_le_sum this
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h6
    exact_mod_cast h6
  have hzi (i) : ‖z i‖ ≤ ‖z‖ := PiLp.norm_apply_le z i
  have hU (j l) : |Real.sqrt 2 * z j l| ≤ 1/150 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by norm_num)]
    have a1 : |z j l| ≤ ‖z‖ := (PiLp.norm_apply_le (z j) l).trans (hzi j)
    have a2 := pow_le_pow_left₀ (abs_nonneg _) a1 2
    rw [sq_abs] at a2
    have a3 := pow_le_pow_left₀ (by positivity) hsmall 2
    linarith
  have hdist (i j) : dist (exceptionPoint i + z i) (exceptionPoint j + z j) = dist (x i) (x j) := by
    rw [← hg,← hg,g.isometry.dist_eq,f.symm.isometry.dist_eq]
  have hne (i j) (hij : i ≠ j) : x i ≠ x j := fun h => by
    have h6 := congrArg φ h
    rw [hxφ,hxφ] at h6
    have := exception_sep i j hij
    rw [f.injective h6,dist_self] at this
    norm_num at this
  have hfin := five_local hz hδ hU fun i j hij => by
    have hij' : i ≠ j := by
      rintro rfl
      rw [dist_self] at hij; norm_num at hij
    rw [hdist]
    refine ⟨one_le_pow₀ (hX (hxX i) (hxX j) (hne i j hij')),?_⟩
    rw [h5 _ (hxX i) _ (hxX j) (hne i j hij'),hxφ,hxφ,f.isometry.dist_eq]
    exact hij
  let S : E 5 ≃ᵢ E 5 := (f.symm.trans g.symm).trans f
  refine ⟨S ∘ φ,S.injective.comp_injOn hinj,?_,fun y hy => ?_,fun a ha b hb hab => ?_⟩
  · refine ⟨f.trans S,?_⟩
    rw [← image_image,← hf',image_image]
    rfl
  · have : φ y ∈ extended.image f := hf' ▸ mem_image_of_mem φ hy
    obtain ⟨p,hp,hpy⟩ := mem_image.mp this
    obtain ⟨i,-,rfl⟩ := mem_image.mp hp
    have hyi : y = x i := hinj hy (hxX i) (by rw [hxφ]; exact hpy.symm)
    rw [hyi]
    change dist (x i) (f (g.symm (f.symm (φ (x i))))) ≤ _
    rw [hxφ,f.symm_apply_apply]
    have h6 : dist (x i) (f (g.symm (exceptionPoint i))) = ‖z i‖ := by
      rw [← f.symm.isometry.dist_eq,f.symm_apply_apply,← g.isometry.dist_eq,g.apply_symm_apply,hg,
        dist_eq_norm,add_sub_cancel_left]
    exact h6.trans_le (hfin i)
  · rw [h5 a ha b hb hab]
    change _ ↔ dist (S (φ a)) (S (φ b)) = 1
    rw [S.isometry.dist_eq]

#print axioms five_local
#print axioms five_constant
end ContactProofs.PaperA
