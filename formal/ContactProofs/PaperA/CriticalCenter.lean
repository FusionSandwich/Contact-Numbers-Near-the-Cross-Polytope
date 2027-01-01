/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Basic
import ContactProofs.PaperA.Scaled
import ContactProofs.PaperA.SphereBalance
import ContactProofs.PaperA.Connected

/-! # Critical kernel and center in Lemma `j3:components` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {d : ℕ} {Z : Finset (E d)} {C : Finset Z}

theorem critical_psd (hZ : Separated Z) (hc : C ∈ criticalParts (N Z)) :
    (1-N Z).PosSemidef := by
  obtain ⟨hm,hcrit⟩ := mem_filter.mp hc
  apply (psd_iff_no_supercritical (N_hermitian Z) (N_nonneg Z hZ)).mpr
  intro D hd hs
  by_cases h : C = D
  · subst D; exact hcrit.1 hs
  exact hcrit.2 ((supercritical_case Z hZ hd hs).1 C hm h)

/-- The positive vector generates the entire supported kernel. -/
theorem critical_generator (hZ : Separated Z) (hc : C ∈ criticalParts (N Z)) :
    ∃ u : Z → ℝ, Supported C u ∧ (∀ i ∈ C, 0 < u i) ∧ (1-N Z) *ᵥ u = 0 ∧
      ∀ v : Z → ℝ, Supported C v → (1-N Z) *ᵥ v = 0 → ∃ a : ℝ, v = a • u := by
  obtain ⟨hm,hcrit⟩ := mem_filter.mp hc
  have hp := critical_psd hZ hc
  obtain ⟨u,hu,hpos,hk⟩ := Critical.positive (N_hermitian Z) (N_nonneg Z hZ) hp hm hcrit
  obtain ⟨i,hi⟩ := component_nonempty hm
  refine ⟨u,hu,hpos,hk,?_⟩
  intro v hv hkv
  let a := v i / u i
  have hz : (1-N Z) *ᵥ (v - a • u) = 0 := by
    rw [mulVec_sub,mulVec_smul,hkv,hk,smul_zero,sub_zero]
  have hi0 : (v - a • u) i = 0 := by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (hpos i hi).ne').symm
  refine ⟨a,sub_eq_zero.mp ?_⟩
  funext j
  by_cases hj : j ∈ C
  · have hj' : Joined (N Z) i j := mem_piece.mp (by rwa [piece_eq hm hi])
    exact (kernel_zero_iff (N_hermitian Z) (N_nonneg Z hZ) hp hz hj').mp hi0
  · simp [hv j hj,hu j hj]

/-- All points separated from the critical set are outside its open
sphere. Equality holds exactly for its common contacts. -/
theorem critical_center (hZ : Separated Z) (hc : C ∈ criticalParts (N Z)) :
    ∃ c, OnSphere Z c ∧ ∀ x : E d, (∀ i ∈ C, 1 ≤ dist x i.val) →
      1/2 ≤ dist x c ^ 2 ∧ (dist x c ^ 2 = 1/2 ↔ ∀ i ∈ C, dist x i.val = 1) := by
  obtain ⟨u,hu,hh,hk,_⟩ := critical_generator hZ hc
  obtain ⟨i,hi⟩ := component_nonempty (mem_filter.mp hc).1
  have hp : 0 < ∑ j, u j := by
    refine sum_pos' ?_ ⟨i,mem_univ _,hh _ hi⟩
    intro j _
    by_cases hj : j ∈ C
    · exact (hh j hj).le
    · exact (hu j hj).symm.le
  let v := (∑ j, u j)⁻¹ • u
  have hv : (∑ j, v j) = 1 := by
    simp only [v,Pi.smul_apply,smul_eq_mul,← mul_sum,inv_mul_cancel₀ hp.ne']
  have hz : (1-N Z) *ᵥ v = 0 := by unfold v; rw [mulVec_smul,hk,smul_zero]
  have hs := sphere_of_kernel Z hv hz
  refine ⟨_,hs,?_⟩
  intro x hx
  have hn (j : Z) (_ : j ∈ (univ : Finset Z)) : 0 ≤ u j * (dist x j.val ^ 2 - 1) := by
    by_cases hj : j ∈ C
    · exact mul_nonneg (hh j hj).le (by nlinarith [hx _ hj])
    · rw [hu j hj,zero_mul]
  have ht := hs.weighted_excess hk x
  have hnum := sum_nonneg hn
  rw [ht] at hnum
  refine ⟨by nlinarith only [hp,hnum],?_,?_⟩
  · intro he j hj
    rw [he,sub_self,mul_zero] at ht
    have heq := (sum_eq_zero_iff_of_nonneg hn).mp ht j (mem_univ _)
    exact (contact_sq _ _).mpr (sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left (hh _ hj).ne'))
  · intro he
    by_contra h
    obtain ⟨j,hj,hnj⟩ := hs.misses_support hu hp hk h
    exact hnj (he j hj)

#print axioms critical_generator
#print axioms critical_center

end ContactProofs.PaperA
