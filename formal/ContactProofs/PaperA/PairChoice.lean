/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairMatrices
import ContactProofs.PaperA.Unmatched

/-! # Matching at the squared threshold one half -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}

/-- The strict row estimate makes every selected weight less than one. -/
theorem matching_choice (hs : ∀ i j, A i j = A j i) (h0 : ∀ i, A i i = 0)
    (hn : ∀ i j, 0 ≤ A i j) (ha : ∀ i, rowSq A i < 1) :
    ∃ P : Pairing A, (∀ i ∈ unmatched A, P.p i = i) ∧
      ∀ i ∉ unmatched A, 1/2 < A i (P.p i)^2 := by
  have hex (i : ι) (hi : i ∉ unmatched A) : ∃ j, 1/2 < A i j ^ 2 := by
    by_contra! h
    exact hi (mem_filter.mpr ⟨mem_univ _,h⟩)
  let f := fun i => if h : i ∈ unmatched A then i else (hex i h).choose
  have hf (i : ι) (hi : i ∈ unmatched A) : f i = i := dif_pos hi
  have hg (i : ι) (hi : i ∉ unmatched A) : 1/2 < A i (f i)^2 := by
    unfold f
    rw [dif_neg hi]
    exact (hex i hi).choose_spec
  have hff (i : ι) : f (f i) = i := by
    by_cases hi : i ∈ unmatched A
    · rw [hf i hi,hf i hi]
    have h : 1/2 < A (f i) i ^ 2 := by rw [hs]; exact hg i hi
    have hj : f i ∉ unmatched A := fun hm => h.not_ge ((mem_filter.mp hm).2 i)
    exact unique_mate A (fun k => (ha k).le) (hg _ hj) h
  have hl (i : ι) : A i (f i) < 1 := by
    have hu : A i (f i) ^ 2 ≤ rowSq A i :=
      single_le_sum (f := fun k => A i k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
    nlinarith only [hu,ha i,sq_nonneg (A i (f i)-1)]
  have he (i : ι) (h : f i ≠ i) : 0 < A i (f i) := by
    have hi : i ∉ unmatched A := fun hm => h (hf i hm)
    exact lt_of_le_of_ne (hn _ _) (by
      intro hx
      have ht := hg i hi
      rw [← hx] at ht
      norm_num at ht)
  let p : Equiv.Perm ι := ⟨f,f,hff,hff⟩
  exact ⟨⟨p,hff,hs,h0,hn,hl,he⟩,hf,hg⟩

#print axioms matching_choice

end ContactProofs.PaperA
