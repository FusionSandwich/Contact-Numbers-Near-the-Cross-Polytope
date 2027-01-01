/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Four perpendicular directions in dimension four -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

theorem orthogonal_limit {n d : ℕ} (v : Fin n → E d)
    (hn : ∀ i, v i ≠ 0) (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫ = 0) : n ≤ d := by
  have hl : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro w hw i
    have h : ⟪∑ j, w j • v j, v i⟫ = 0 := by rw [hw,inner_zero_left]
    rw [sum_inner,sum_eq_single_of_mem i (mem_univ _)] at h
    · rw [real_inner_smul_left] at h
      exact (mul_eq_zero.mp h).resolve_right (fun he => hn i (inner_self_eq_zero.mp he))
    · intro j _ hne
      rw [real_inner_smul_left,ho j i hne,mul_zero]
  have h := hl.fintype_card_le_finrank
  rwa [Fintype.card_fin, show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin] at h

set_option maxHeartbeats 700000 in
theorem perpendicular_four {a b c d x : E 4}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : ⟪a,b⟫ = 0) (hac : ⟪a,c⟫ = 0) (had : ⟪a,d⟫ = 0)
    (hbc : ⟪b,c⟫ = 0) (hbd : ⟪b,d⟫ = 0) (hcd : ⟪c,d⟫ = 0)
    (hxa : ⟪x,a⟫ = 0) (hxb : ⟪x,b⟫ = 0) (hxc : ⟪x,c⟫ = 0) (hxd : ⟪x,d⟫ = 0) :
    x = 0 := by
  by_contra hx
  have rev {p q : E 4} (h : ⟪p,q⟫ = 0) : ⟪q,p⟫ = 0 := (real_inner_comm _ _).trans h
  have h := orthogonal_limit ![a,b,c,d,x] (by
    intro i
    fin_cases i <;> simp [ha,hb,hc,hd,hx]) (by
    intro i j hne
    fin_cases i <;> fin_cases j <;>
      simp [hab,hac,had,hbc,hbd,hcd,hxa,hxb,hxc,hxd,rev hab,rev hac,rev had,
        rev hbc,rev hbd,rev hcd,rev hxa,rev hxb,rev hxc,rev hxd] at hne ⊢)
  omega

#print axioms perpendicular_four
end ContactProofs.PaperA
