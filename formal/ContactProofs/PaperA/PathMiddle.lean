/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SectionSpan

/-! # The positive dependence of the critical triple -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z : Finset (E d)} {c : E d}
variable {C : Finset Z} {p q k : Z}

theorem triple_middle (hn : C.card = 3) (hp : p ∈ C) (hq : q ∈ C) (hne : p ≠ q) :
    ∃ k : Z, p ≠ k ∧ q ≠ k ∧ C = {p,q,k} := by
  have hq' : q ∈ C.erase p := mem_erase.mpr ⟨Ne.symm hne,hq⟩
  have hs : ((C.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem hq',card_erase_of_mem hp,hn]
  obtain ⟨k,hk⟩ := card_eq_one.mp hs
  have hm : k ∈ (C.erase p).erase q := by rw [hk]; simp
  obtain ⟨hkq,hkp⟩ := mem_erase.mp hm
  refine ⟨k,Ne.symm (mem_erase.mp hkp).1,Ne.symm hkq,?_⟩
  rw [← hk,insert_erase hq',insert_erase hp]

/-- With the ends orthogonal, the negative coordinates of the middle
point are positive and their squares sum to one. -/
theorem OnSphere.middle (hc : OnSphere Z c) (hZ : Separated Z)
    (ht : ({p,q,k} : Finset Z) ∈ criticalParts (N Z))
    (hpq : p ≠ q) (hpk : p ≠ k) (hqk : q ≠ k)
    (ho : ⟪radial c p,radial c q⟫ = 0) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u^2 + v^2 = 1 ∧
      radial c k = -(u • radial c p + v • radial c q) := by
  obtain ⟨hm,hh⟩ := mem_filter.mp ht
  obtain ⟨w,hs,hpos,hker⟩ := Critical.positive (N_hermitian Z) (N_nonneg Z hZ) hc.psd hm hh
  have hz : (∑ i ∈ ({p,q,k} : Finset Z), w i • (i.val - c)) = 0 := by
    rw [← hc.balance hker]
    apply sum_subset (subset_univ _)
    intro i _ hi
    rw [hs i hi,zero_smul]
  rw [sum_insert (by simp [hpq,hpk]),sum_insert (by simp [hqk]),sum_singleton] at hz
  have hb : w p • radial c p + (w q • radial c q + w k • radial c k) = 0 := by
    have h := congrArg (fun x : E d => Real.sqrt 2 • x) hz
    rw [smul_add,smul_add,smul_comm (Real.sqrt 2) (w p),
      smul_comm (Real.sqrt 2) (w q),smul_comm (Real.sqrt 2) (w k),smul_zero] at h
    exact h
  have hw := hpos k (by simp)
  let u := w p / w k
  let v := w q / w k
  have he : radial c k = -(u • radial c p + v • radial c q) := by
    have h0 : w k • (radial c k + (u • radial c p + v • radial c q)) = 0 := by
      dsimp only [u,v]
      rw [smul_add,smul_add,smul_smul,smul_smul,mul_div_cancel₀ _ hw.ne',
        mul_div_cancel₀ _ hw.ne',add_comm,add_assoc,hb]
    exact eq_neg_of_add_eq_zero_left ((smul_eq_zero.mp h0).resolve_left hw.ne')
  refine ⟨u,v,div_pos (hpos p (by simp)) hw,div_pos (hpos q (by simp)) hw,?_,he⟩
  have h := hc.radial_unit k
  have ho' := (real_inner_comm _ _).trans ho
  rw [he] at h
  simp only [inner_neg_left,inner_neg_right,neg_neg,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hc.radial_unit,ho,ho',mul_zero,mul_one,
    zero_add,add_zero] at h
  linarith

#print axioms OnSphere.middle
end ContactProofs.PaperA
