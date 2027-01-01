/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyUpper
import ContactProofs.PaperA.Constructions

/-! # The forbidden budget at three outsiders -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

def ThreeSparse (X : Finset (E d)) : Prop :=
  noncontacts X ≤ 4*d+1 ∧ (Values.OddSquare d → noncontacts X < 4*d)

theorem three_choose (hd : 1 ≤ d) : (2*d+3).choose 2 = 2*d^2+5*d+3 := by
  rw [many_choose hd,show Nat.choose 3 2 = 3 by decide]
  have h : d-1+1 = d := Nat.sub_add_cancel hd
  nlinarith only [congrArg (fun t => 2*d*t) h]

theorem three_sparse (hd : 6 ≤ d) (hn : X.card = 2*d+3)
    (he : Values.twoDPlusThreeValue d < contacts X) : ThreeSparse X := by
  rw [Values.twoDPlusThreeValue,if_neg (by omega : d ≠ 5)] at he
  unfold ThreeSparse noncontacts
  rw [hn,three_choose (by omega)]
  by_cases h : Values.OddSquare d
  · rw [if_pos h] at he
    exact ⟨by omega,fun _ => by omega⟩
  · rw [if_neg h] at he
    exact ⟨by omega,fun hh => (h hh).elim⟩

/-- The nonintegral cap penalty at j=3 needs no triangle exclusion. -/
theorem no_three_core (hd : 1 ≤ d) (hn : X.card = 2*d+3)
    (hX : Separated X) (he : ThreeSparse X) : ¬ ContainsCross X := by
  intro h
  have hk : 4*d ≤ noncontacts X := many_core_lower hd hn hX h
  have ho : ¬ Values.OddSquare d := fun hh => (he.2 hh).not_ge hk
  obtain ⟨f,hf⟩ := h
  have hu := he.1
  have hh := (many_survivors hd hn hX ho f hf (by omega)).1
  norm_num at hh
  omega

theorem three_core_bound (hd : 6 ≤ d) (hn : X.card = 2*d+3)
    (hX : Separated X) (hc : ContainsCross X) :
    contacts X ≤ Values.twoDPlusThreeValue d := by
  by_contra! he
  exact no_three_core (by omega) hn hX (three_sparse hd hn he) hc

#print axioms no_three_core
#print axioms three_core_bound

end ContactProofs.PaperA
