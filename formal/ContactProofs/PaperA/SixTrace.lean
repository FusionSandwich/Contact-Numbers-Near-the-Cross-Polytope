/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FrameTrace
import ContactProofs.PaperA.Segment
import ContactProofs.PaperA.Scaled

/-! # Exclusion of twelve points on the segment sphere with squared diameter two -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
variable {L : Finset (E 6)} {p : E 6 → E 6} {n : E 6}

theorem SegmentSphere.row_limit (H : SegmentSphere L p n)
    (hn : L.card = 12) (hs : Separated L)
    (hd : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → dist x y ^ 2 ≤ 2) (i : L) :
    (∑ j : L, ⟪p i.val,p j.val⟫^2) ≤ 5/4 := by
  have h : (∑ j : L, ⟪p i.val,p j.val⟫^2) ≤
      ∑ j : L, ((1:ℝ)/16 + if i = j then 1/2 else 0) := by
    refine sum_le_sum fun j _ => ?_
    by_cases he : i = j
    · subst j
      rw [H.self _ i.property,if_pos rfl]
      norm_num
    rw [if_neg he,add_zero,H.dot i.property j.property]
    have hne := Subtype.val_injective.ne he
    have ha := (sep_sq _ _).mp (hs i.property j.property hne)
    have hb := hd _ i.property _ j.property hne
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  refine h.trans ?_
  rw [sum_add_distrib]
  norm_num [hn]

/-- Adjoin the unit normal to work with a six-dimensional trace bound.
The added vector contributes one to both the trace and its second moment. -/
theorem SegmentSphere.twelve_impossible (H : SegmentSphere L p n)
    (hn : L.card = 12) (hs : Separated L)
    (hd : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → dist x y ^ 2 ≤ 2) : False := by
  let z := ‖n‖⁻¹ • n
  have hz : ⟪z,z⟫ = 1 := by
    have hp := norm_pos_iff.mpr H.normal
    rw [real_inner_self_eq_norm_sq]
    simp only [z,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,
      inv_mul_cancel₀ hp.ne',one_pow]
  have ho (i : L) : ⟪z,p i.val⟫ = 0 := by
    rw [show z = ‖n‖⁻¹ • n from rfl,real_inner_smul_left,H.perp _ i.property,mul_zero]
  have ho' (i : L) : ⟪p i.val,z⟫ = 0 := (real_inner_comm _ _).trans (ho i)
  let v : Option L → E 6 := fun i => i.elim z (fun j => p j.val)
  have hv (i : L) : ⟪p i.val,p i.val⟫ = 3/4 := H.self _ i.property
  have ht : (∑ i, ⟪v i,v i⟫) = 10 := by
    rw [Fintype.sum_option]
    change ⟪z,z⟫ + ∑ i : L, ⟪p i.val,p i.val⟫ = 10
    simp only [hv,hz,sum_const,card_univ,Fintype.card_coe,hn]
    norm_num
  have hu : (∑ i, ∑ j, ⟪v i,v j⟫^2) ≤ 16 := by
    let b : Option L → ℝ := fun i => i.elim 1 (fun _ => 5/4)
    have hh (i) : (∑ j, ⟪v i,v j⟫^2) ≤ b i := by
      rw [Fintype.sum_option]
      cases i with
      | none =>
        change ⟪z,z⟫^2 + ∑ j : L, ⟪z,p j.val⟫^2 ≤ 1
        simp only [hz,ho]
        norm_num
      | some i => simpa [v,b,ho'] using H.row_limit hn hs hd i
    refine (sum_le_sum (s := univ) (fun i _ => hh i)).trans ?_
    rw [Fintype.sum_option]
    norm_num [b,hn]
  have hf := frame_trace v
  rw [ht] at hf
  have hf' := hf.trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  norm_num at hf'

#print axioms SegmentSphere.row_limit
#print axioms SegmentSphere.twelve_impossible

end ContactProofs.PaperA
