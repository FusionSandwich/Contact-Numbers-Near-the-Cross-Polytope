/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyBudget
import ContactProofs.PaperA.Restriction

/-! # Positive definiteness on sets with small closed neighbourhood -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {d j : ℕ} {S X Y : Finset (E d)}

/-- The cross-terms of the shifted matrix vanish for mutually touching sets. -/
theorem touching_forms (X : Finset (E d)) (u : S → ℝ) (v : Y → ℝ)
    (h : ∀ y ∈ Y, ∀ x ∈ S, dist y x = 1) :
    (fun i : X => atPoint v i.val) ⬝ᵥ
      ((1-N X) *ᵥ (fun i : X => |atPoint u i.val|)) = 0 := by
  unfold dotProduct
  apply sum_eq_zero
  intro i _
  by_cases hy : i.val ∈ Y
  · apply mul_eq_zero_of_right
    change (∑ k : X, (1-N X : Matrix X X ℝ) i k * |atPoint u k.val|) = 0
    apply sum_eq_zero
    intro k _
    by_cases hx : k.val ∈ S
    · rw [shift_entry,h _ hy _ hx,one_pow,sub_self,zero_mul]
    · simp only [atPoint]
      rw [dif_neg hx,abs_zero,mul_zero]
  · simp only [atPoint]
    rw [dif_neg hy,zero_mul]

/-- Positive energy on a set separated from a negative direction by
unit distances. The absolute-value comparison excludes zero as well. -/
theorem positive_across (hX : Separated X) (hs : S ⊆ X) (hy : Y ⊆ X)
    (h : ∀ y ∈ Y, ∀ x ∈ S, dist y x = 1)
    (v : Y → ℝ) (hv : energy (N Y) v < 0) : (1-N S).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (isHermitian_one.sub (N_hermitian S)) ?_
  intro u hu
  have hp : 0 < energy (N S) u := by
    by_contra! hn
    let w := fun i : X => atPoint u i.val
    have hw : w ≠ 0 := by
      intro he
      apply hu
      funext i
      exact (atPoint_val u i).symm.trans (congrFun he (incl hs i))
    rw [← extend_energy hs u] at hn
    rw [← extend_energy hy v] at hv
    have he := (centered X).sum_eq_zero (N_hermitian X) hv
      ((energy_abs_le (N_nonneg X hX) w).trans hn) (touching_forms X u v h)
    exact (abs_sum_pos hw).ne' he
  simpa [energy] using hp

/-- The closed neighbourhood in the original noncontact graph. -/
def closedStar (X S : Finset (E d)) : Finset (E d) :=
  X.filter fun y => ∃ x ∈ S, dist y x ≠ 1

/-- Equation (many-local). -/
theorem many_local (hX : Separated X) (hn : X.card = 2*d+j)
    (hb : noncontacts X < (j+2)*(d-1)) (hc : ¬ ContainsCross X)
    (hs : S ⊆ X) (hk : (closedStar X S).card + 2 ≤ d) :
    (1-N S).PosDef := by
  let Y := X \ closedStar X S
  have hy : Y ⊆ X := sdiff_subset
  have hl : d+j+2 ≤ Y.card := by
    unfold Y
    rw [card_sdiff_of_subset (show closedStar X S ⊆ X from filter_subset _ _),hn]
    omega
  obtain ⟨C,_,v,_,hv⟩ := many_supercritical hX hn hb hc hy hl
  refine positive_across hX hs hy ?_ v hv
  intro y hy' x hx
  by_contra he
  exact (mem_sdiff.mp hy').2 (mem_filter.mpr ⟨(mem_sdiff.mp hy').1,x,hx,he⟩)

#print axioms positive_across
#print axioms many_local

end ContactProofs.PaperA
