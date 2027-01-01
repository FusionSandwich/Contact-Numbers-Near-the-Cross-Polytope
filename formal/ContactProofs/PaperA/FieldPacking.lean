/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TriplePacking
import ContactProofs.PaperA.TripleGram
import ContactProofs.PaperA.ManyStatements

/-! # Prime power counterexamples to linear containment -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- The matrix of the two fibre relations has the required restricted spectrum. -/
theorem field_scheme (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (hq : 5 ≤ Fintype.card F) : TripleScheme (tripleH (F := F)) (Fintype.card F : ℝ) := by
  refine ⟨?_,by exact_mod_cast hq,tripleH_symm,tripleH_diag,
    fun _ _ h => tripleH_off h,tripleH_row,tripleH_gram⟩
  simp only [TriplePoint,Fintype.card_prod,Nat.cast_mul]
  ring

/-- The general family of separated triples, before the choice of d and j. -/
theorem field_packing (F : Type*) [Field F] [Fintype F] {q d : ℕ}
    (hc : Fintype.card F = q) (hq : 5 ≤ q) (hd : 1 ≤ d)
    (hfit : (q : ℝ)*((q : ℝ)-1)^2/2 ≤ d) :
    ∃ X : Finset (E d), X.card = q^3 ∧ Separated X ∧
      2 * (noncontacts X : ℝ) = (q : ℝ)^3*((q : ℝ)^2+q-2) ∧ ¬ ContainsCross X := by
  subst q
  obtain ⟨X,hn,hs,he,hh⟩ := (field_scheme F hq).packing hfit hd
  exact ⟨X,by exact_mod_cast hn,hs,he,hh⟩

/-- The first finite example from the family has 125 vertices. -/
theorem five_field_packing :
    ∃ X : Finset (E 40), X.card = 125 ∧ Separated X ∧
      noncontacts X = 1750 ∧ ¬ ContainsCross X := by
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨X,hn,hs,he,hh⟩ := field_packing (ZMod 5) (ZMod.card 5) (by decide)
    (show 1 ≤ 40 by decide) (by norm_num)
  have h : (noncontacts X : ℝ) = 1750 := by norm_num at he; linarith
  exact ⟨X,hn,hs,by exact_mod_cast h,hh⟩

theorem counterexample_forty : ViolatesContainment 40 45 := by
  obtain ⟨X,hn,hs,he,hc⟩ := five_field_packing
  exact ⟨X,hn,hs,by omega,hc⟩

#print axioms field_scheme
#print axioms field_packing
#print axioms counterexample_forty

end ContactProofs.PaperA
