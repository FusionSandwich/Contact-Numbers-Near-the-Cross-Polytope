/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Quadratic character sums used in the Paley sign matrix -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {F : Type} [Field F] [DecidableEq F] [Fintype F]

theorem char_translate (hF : ringChar F ≠ 2) (x : F) :
    ∑ t, quadraticChar F (x-t) = 0 := by
  let e : F ≃ F := ⟨fun t => x-t,fun t => x-t,fun t => sub_sub_cancel x t,fun t => sub_sub_cancel x t⟩
  exact (e.sum_comp (quadraticChar F)).trans (quadraticChar_sum_zero hF)

theorem char_ratio {x y t : F} (ht : t ≠ y) :
    quadraticChar F (x-t) * quadraticChar F (y-t) =
      quadraticChar F ((x-t)/(y-t)) := by
  have hn := sub_ne_zero.mpr (Ne.symm ht)
  have he : quadraticChar F ((x-t)/(y-t)) * quadraticChar F (y-t) =
      quadraticChar F (x-t) := by rw [← map_mul,div_mul_cancel₀ _ hn]
  rw [← he,mul_assoc,← sq,quadraticChar_sq_one hn,mul_one]

/-- As t ranges away from y, (x−t)/(y−t) runs through the field except one. -/
theorem ratio_sum {x y : F} (hxy : x ≠ y) (f : F → ℤ) :
    (∑ t ∈ univ.erase y, f ((x-t)/(y-t))) = ∑ r ∈ univ.erase (1:F), f r := by
  have hy (t : F) (ht : t ∈ univ.erase y) : y-t ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm (mem_erase.mp ht).1)
  apply sum_bij (fun t _ => (x-t)/(y-t))
  · intro t ht
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro he
    rw [div_eq_iff (hy t ht),one_mul] at he
    exact hxy (by linear_combination he)
  · intro a ha b hb he
    rw [div_eq_div_iff (hy a ha) (hy b hb)] at he
    have hz : (x-y)*(a-b) = 0 := by linear_combination he
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hxy))
  · intro r hr
    have hn := sub_ne_zero.mpr (mem_erase.mp hr).1
    let t := (r*y-x)/(r-1)
    have ht : t*(r-1) = r*y-x := div_mul_cancel₀ _ hn
    have hne : t ≠ y := by
      intro he
      rw [he] at ht
      exact hxy (by linear_combination ht)
    refine ⟨t,mem_erase.mpr ⟨hne,mem_univ _⟩,?_⟩
    rw [div_eq_iff (sub_ne_zero.mpr (Ne.symm hne))]
    linear_combination ht
  · intro _ _
    rfl

theorem char_correlation (hF : ringChar F ≠ 2) {x y : F} (hxy : x ≠ y) :
    (∑ t, quadraticChar F (x-t) * quadraticChar F (y-t)) = -1 := by
  have he : (∑ t ∈ univ.erase y, quadraticChar F (x-t)*quadraticChar F (y-t)) =
      ∑ t ∈ univ.erase (1:F), quadraticChar F t :=
    (sum_congr rfl (fun t ht => char_ratio (x := x) (mem_erase.mp ht).1)).trans
      (ratio_sum hxy _)
  have h₁ := sum_erase_add (univ : Finset F)
    (fun t => quadraticChar F (x-t)*quadraticChar F (y-t)) (mem_univ y)
  have h₂ := sum_erase_add (univ : Finset F) (quadraticChar F) (mem_univ 1)
  rw [he,sub_self,quadraticChar_zero,mul_zero,add_zero] at h₁
  rw [map_one,quadraticChar_sum_zero hF] at h₂
  linarith

#print axioms char_correlation

end ContactProofs.PaperA
