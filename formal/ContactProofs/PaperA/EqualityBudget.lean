/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Punctured

/-! # Sharpness at equality in the noncontact budget -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d j : ℕ}

theorem equality_example (hsign : ManySigns) (hj : 1 ≤ j) (hd : 900*(j+2)^2 ≤ d)
    (ho : Values.OddSquare d) :
    ∃ X : Finset (E d), X.card = 2*d+j ∧ Separated X ∧
      noncontacts X = (j+2)*(d-1) ∧ ¬ ContainsCross X := by
  have hl : 10 ≤ d := by nlinarith
  have hd1 : 1 ≤ d := by omega
  let e : Fin d := ⟨0,hd1⟩
  let S := (cross d).erase (-axis e)
  have hm : -axis e ∈ cross d := mem_cross.mpr ⟨e,Or.inr rfl⟩
  have hs : S.card = 2*d-1 := by unfold S; rw [card_erase_of_mem hm,cross_card]
  have hS : Separated S := fun _ hx _ hy => cross_separated d (mem_of_mem_erase hx)
    (mem_of_mem_erase hy)
  obtain ⟨s,hpos,ht⟩ := many_caps hsign hj hd ho e
  let p := fun i => cap (s i)
  let T := univ.image p
  have hi : Function.Injective p := (image_packing (p := p) (fun i l h => (ht i l h).ge)).1
  have hT : T.card = j+1 := (card_image_of_injective _ hi).trans (by simp)
  have hx (x : E d) (hx : x ∈ T) : ∀ z ∈ S, 1 ≤ dist x z := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact fun _ h => cap_separated hd1 _ _ (mem_of_mem_erase h)
  have hc (x : E d) (hx : x ∈ T) (y : E d) (hy : y ∈ T) (hn : x ≠ y) :
      dist x y = 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨l,_,rfl⟩ := mem_image.mp hy
    exact ht i l fun he => hn (congrArg p he)
  have ha (x : E d) (hx : x ∈ T) : misses S x = d-1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact punctured_misses hd1 e (s i) (hpos i)
  obtain ⟨hn,hsep,he⟩ := add_clique hS hx hc ha
  refine ⟨S ∪ T,by omega,hsep,?_,no_cross_short_additions (by omega) ?_⟩
  · have hh : noncontacts S = d-1 := punctured_cost hd1 e
    rw [he,hh,hT]
    ring
  · intro x hxt y hy
    rcases mem_union.mp hy with hy | hy
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hxt
      exact cap_short hl (s i) _ (mem_of_mem_erase hy)
    · by_cases h : x = y
      · subst y; norm_num
      rw [hc x hxt y hy h]
      norm_num

/-- Arbitrarily large admissible dimensions with equality but no core. -/
theorem budget_equality_of (hsign : ManySigns) : BudgetEquality := by
  intro j hj D
  let m := D+900*(j+2)^2+1
  have hm : 1 ≤ m := by unfold m; omega
  have h : m ≤ 4*m*(m+1) := by nlinarith
  have hd : 900*(j+2)^2 ≤ 4*m*(m+1) := by exact le_trans (by unfold m; omega) h
  exact ⟨4*m*(m+1),le_trans (by unfold m; omega) h,hd,equality_example hsign hj hd ⟨m,hm,rfl⟩⟩

#print axioms equality_example
#print axioms budget_equality_of

end ContactProofs.PaperA
