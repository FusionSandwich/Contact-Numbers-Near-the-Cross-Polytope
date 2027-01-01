/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairMatrices
import ContactProofs.PaperA.PairStar

/-! # The matched block and its neighbors in the trimmed set -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Pairing

open Matrix
variable {d : ℕ} {W S : Finset (E d)} (P : Pairing (N W))

/-- Lift the mate permutation to a map on points, fixing the complement. -/
def partner (x : E d) := if h : x ∈ W then (P.p ⟨x,h⟩).val else x

theorem partner_val (i : W) : P.partner i.val = (P.p i).val := dif_pos i.property

theorem partner_ne (i : W) : dist i.val (P.p i).val ≠ 1 := by
  by_cases h : P.p i = i
  · rw [h,dist_self]; norm_num
  · exact ((N_pos_iff W _ _).mp (P.edge i h)).ne'

/-- All the support implications needed in the local quadratic form. -/
theorem neighborhood {X : Finset (E d)} {K : ℕ} (hX : Separated X) (hw : W ⊆ X)
    (hk : ∀ z ∈ W, (neighbors X z).card ≤ K) (hK : 3 ≤ K) (hd : 4*K^2 ≤ d)
    (i : W) :
    ∃ S ⊆ W, (closedStar X S).card + 2 ≤ d ∧
      (∀ k : W, k.val ∉ S → (P.p k).val ∉ S) ∧
      ∀ k : W, k.val ∉ S → dist k.val i.val = 1 ∧ dist k.val (P.p i).val = 1 := by
  have hf (x : E d) (hx : x ∈ W) : P.partner x ∈ W := by
    rw [partner,dif_pos hx]
    exact (P.p ⟨x,hx⟩).property
  have hinv (x : E d) (hx : x ∈ W) : P.partner (P.partner x) = x := by
    let k : W := ⟨x,hx⟩
    change P.partner (P.partner k.val) = k.val
    rw [P.partner_val,P.partner_val,P.inv]
  have he (x : E d) (hx : x ∈ W) : dist x (P.partner x) ≠ 1 := by
    rw [partner,dif_pos hx]
    exact P.partner_ne ⟨x,hx⟩
  obtain ⟨S,hs,hl,hf',hb⟩ := completed_star hX hw hk hK hd P.partner hf hinv he i.property
  rw [P.partner_val] at hl
  refine ⟨S,hs,hb,?_,?_⟩
  · intro k h hn
    have hh := hf' _ hn
    rw [P.partner_val,P.inv] at hh
    exact h hh
  · intro k h
    constructor
    · by_contra hh
      exact h (hl (mem_filter.mpr ⟨k.property,_,mem_insert_self _ _,hh⟩))
    · by_contra hh
      exact h (hl (mem_filter.mpr ⟨k.property,(P.p i).val,by simp,hh⟩))

#print axioms neighborhood

end ContactProofs.PaperA.Pairing
