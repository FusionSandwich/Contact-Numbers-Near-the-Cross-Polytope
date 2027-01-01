/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourReduction
import ContactProofs.PaperA.FourRegular
import ContactProofs.PaperA.SphereLemma
import ContactProofs.PaperA.CoreUpper

/-! # Ten points in dimension four, Theorem `th:values` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- Every separated ten-point configuration in dimension four has at
most 32 contacts. This statement is independent of higher-dimensional
containment and of the exceptional construction. -/
theorem upper_four_ten (X : Finset (E 4)) (hn : X.card = 10)
    (hX : Separated X) : contacts X ≤ 32 := by
  by_contra! hbig
  have he : noncontacts X ≤ 12 := by
    rw [noncontacts,hn,show Nat.choose 10 2 = 45 by decide]
    omega
  have hp : Persists X := by
    intro Y hy hsize
    by_contra hno
    have h : ∀ C ∈ components (N Y), ¬ Supercritical (N Y) C := by
      intro C hc hs
      exact hno ⟨partPoints C,C,hc,hs,rfl⟩
    obtain ⟨c,hc⟩ := extract_center hX hy (by omega) h
    have hcore := sphere_forces_cross (by decide) hX hn he (hsize.trans (card_le_card hc))
    exact hbig.not_ge (four_core hX hn hcore)
  obtain ⟨U,hr,p,n,hs⟩ := four_reduction hX hn he hp
  exact hr.impossible hs

def UpperFourTen : Prop :=
  ∀ X : Finset (E 4), X.card = 10 → Separated X → contacts X ≤ 32

theorem upper_four_ten_closed : UpperFourTen := upper_four_ten

/-- The value at (4,10), including the realizing construction. -/
theorem four_ten : IsMaxContacts 4 10 32 := by
  refine ⟨lower_four_ten,?_⟩
  rintro _ ⟨X,hn,hX,rfl⟩
  exact upper_four_ten X hn hX

#print axioms upper_four_ten
#print axioms upper_four_ten_closed
#print axioms four_ten
end ContactProofs.PaperA
