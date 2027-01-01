/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SignTables
import ContactProofs.PaperA.ManySigns

/-! # Hamming distance after padding a rectangular sign table -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {n d k : ℕ}

theorem SignRows.disagreements {A : Fin n → Fin (4*k) → ℤ} (hA : SignRows A)
    (i j : Fin n) (hne : i ≠ j) :
    (univ.filter fun a => A i a ≠ A j a).card = 2*k := by
  have he (a : Fin (4*k)) : A i a * A j a = 1 - if A i a ≠ A j a then 2 else 0 := by
    rcases hA.entry i a with h | h <;> rcases hA.entry j a with g | g <;>
      rw [h,g] <;> norm_num
  have h := hA.orth i j hne
  rw [sum_congr rfl (fun a _ => he a),sum_sub_distrib,← sum_filter,sum_const,
    sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ,Fintype.card_fin] at h
  omega

/-- Columns outside the selected set carry positive signs. -/
theorem pad_signs (h : SignOrder n (4*k)) (T : Finset (Fin d)) (hl : 4*k ≤ T.card) :
    ∃ s : Fin n → Finset (Fin d), (∀ i, s i ⊆ T) ∧
      ∀ i j, i ≠ j → hamming (s i) (s j) = 2*k := by
  obtain ⟨A,hA⟩ := h
  obtain ⟨B,hB,hb⟩ := exists_subset_card_eq (s := T) hl
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe B).trans hb)).symm
  let p : Fin (4*k) → Fin d := fun a => (e a).val
  have hp : Function.Injective p := Subtype.val_injective.comp e.injective
  let s := fun i => (univ.filter (fun a => A i a = -1)).image p
  have hm (i : Fin n) (a : Fin (4*k)) : p a ∈ s i ↔ A i a = -1 := by
    constructor
    · intro hx
      obtain ⟨b,hb',he⟩ := mem_image.mp hx
      rw [← hp he]
      exact (mem_filter.mp hb').2
    · exact fun h => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine ⟨s,?_,?_⟩
  · intro i x hx
    obtain ⟨a,_,rfl⟩ := mem_image.mp hx
    exact hB (e a).property
  · intro i j hij
    let D := univ.filter (fun a => A i a ≠ A j a)
    have he : (s i \ s j) ∪ (s j \ s i) = D.image p := by
      ext x
      by_cases hu : x ∈ Set.range p
      · obtain ⟨a,rfl⟩ := hu
        have hd : p a ∈ D.image p ↔ A i a ≠ A j a := by
          constructor
          · intro hx
            obtain ⟨b,hb',he'⟩ := mem_image.mp hx
            rw [← hp he']
            exact (mem_filter.mp hb').2
          · exact fun ht => mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,ht⟩)
        rw [mem_union,mem_sdiff,mem_sdiff,hm,hm,hd]
        rcases hA.entry i a with hi | hi <;> rcases hA.entry j a with hj | hj <;>
          rw [hi,hj] <;> norm_num
      · have hn (U : Finset (Fin (4*k))) : x ∉ U.image p := by
          intro hx
          obtain ⟨a,_,he'⟩ := mem_image.mp hx
          exact hu ⟨a,he'⟩
        simp [s,hn]
    rw [hamming,he,card_image_of_injective _ hp]
    exact hA.disagreements i j hij

#print axioms pad_signs

end ContactProofs.PaperA
