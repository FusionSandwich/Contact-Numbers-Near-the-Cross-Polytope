/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourTen
import ContactProofs.PaperA.OneCore
import ContactProofs.PaperA.Constructions
import ContactProofs.PaperA.FourEdges

/-! # The second offset of Theorem `th:values` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- At the second offset a strict improvement on 2d² has at most 3d
noncontacts. The tighter containment result therefore suffices. -/
theorem second_upper (hd : 4 ≤ d) (X : Finset (E d)) (hn : X.card = 2*d+2)
    (hX : Separated X) : contacts X ≤ twoMoreValue d := by
  by_cases h4 : d = 4
  · subst d
    have h := upper_four_ten X hn hX
    unfold twoMoreValue
    omega
  by_cases h : 2*d^2 < contacts X
  · have he : noncontacts X ≤ 3*d := by
      rw [noncontacts,hn,choose_two_offset]
      omega
    have hc := contain_tight (by omega) hX hn he
    obtain ⟨hu,ho⟩ := core_two_upper (by omega) hX hn hc
    rw [twoMoreValue,if_pos (ho h)]
    exact hu
  · unfold twoMoreValue
    omega

theorem second_value (hd : 4 ≤ d) : IsMaxContacts d (2*d+2) (twoMoreValue d) := by
  refine ⟨lower_two (by omega),?_⟩
  rintro _ ⟨X,hn,hX,rfl⟩
  exact second_upper hd X hn hX

#print axioms second_upper
#print axioms second_value
end ContactProofs.PaperA
