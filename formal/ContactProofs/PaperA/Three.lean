/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LastContradiction
import ContactProofs.PaperA.SixTwo
import ContactProofs.PaperA.FiveExclusion
import ContactProofs.PaperA.ThreeLarge
import ContactProofs.PaperA.FiveThirteen

/-! # Reduction of the shared three-point statement to the remaining small cases -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- Five outsiders in the minimum-width rows of the table. -/
def FiveOutsiders : Prop :=
  ∀ d, ∀ X : Finset (E d), ∀ F : FinalStage X, F.w+6 = d →
    noncontacts F.P.B = F.P.B.card+7 → False

/-- Four outsiders, equality in the tree estimate and at most two spare points. -/
def FourTreesCase : Prop :=
  ∀ d, ∀ X : Finset (E d), ∀ F : FinalStage X, d ≤ F.w+5 → F.w+4 ≤ d →
    noncontacts F.Q.B = F.Q.B.card+5 → False

/-- The additional unit of excess in the middle row for dimension six. -/
def SixTwoCase : Prop :=
  ∀ d, ∀ X : Finset (E d), ∀ F : FinalStage X, d = 6 → F.w = 2 →
    noncontacts F.Q.B = F.Q.B.card+6 → False

/-- The largest possible initial width. -/
def MaxWidthCase : Prop :=
  ∀ d, ∀ X : Finset (E d), ∀ F : FinalStage X, F.w+3 = d →
    noncontacts F.Q.B = F.Q.B.card+6 → False

theorem max_width_case : MaxWidthCase :=
  fun _ _ F h _ => maximum_width_impossible F h

theorem six_two_case : SixTwoCase := by
  intro d X F hd hw he
  subst d
  exact six_two_impossible F hw he

theorem five_outsiders : FiveOutsiders :=
  fun _ _ F h _ => five_outsiders_impossible F h

theorem three_of_cases (h4 : FourTreesCase) :
    ∀ d : ℕ, 5 ≤ d → IsMaxContacts d (2*d+3) (Values.twoDPlusThreeValue d) := by
  intro d hd
  by_cases h : d = 5
  · subst d
    rw [Values.twoDPlusThreeValue,if_pos rfl]
    exact five_thirteen
  by_cases h8 : 8 ≤ d
  · exact three_large h8
  refine ⟨lower_three hd,?_⟩
  rintro k ⟨X,hn,hX,rfl⟩
  by_contra! ht
  obtain ⟨F⟩ := final_stage (by omega) hn hX (three_sparse (by omega) hn ht)
  rcases F.alternatives with ⟨h,e⟩|⟨h,e⟩|⟨h,h',e⟩|⟨h,e⟩
  · exact five_outsiders d X F h e
  · have hu := F.Q.width
    have hne : F.w+3 ≠ d := fun hh => maximum_width_impossible F hh
    exact h4 d X F h (by omega) e
  · exact six_two_case d X F h h' e
  · exact max_width_case d X F h e

#print axioms six_two_case
#print axioms five_outsiders
#print axioms max_width_case
#print axioms three_of_cases

end ContactProofs.PaperA
