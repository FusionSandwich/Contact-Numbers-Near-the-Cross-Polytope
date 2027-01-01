/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.States27
import ContactProofs.PaperA.FourLarge

/-! # The value at `2d+4` points in dimensions 17 to 25 -/

noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

theorem core_of_table {e : ℕ} (hd : 11 ≤ d) (hd' : d ≤ 25) (he : e ≤ 5*d+3) {t : Table.Tab}
    (h : Table.Inv (d+2) t) (hf : Table.final (d+2) e t = true) (hn : X.card = 2*d+4)
    (hX : Separated X) (hk : noncontacts X ≤ e) : ContainsCross X := by
  by_contra hc
  refine Table.no_level (by omega) (by omega) (by omega) h hf
    (level_of_no_core hd hn hX (hk.trans he) hc) ?_ ?_
  · rw [Fintype.card_coe]; omega
  · rw [deg_noncontacts hX]; omega

namespace Table
verified f19 : final 19 88 t19
verified f20 : final 20 93 t20
verified f21 : final 21 98 t21
verified f22 : final 22 103 t22
verified f23 : final 23 108 t23
verified f24 : final 24 113 t24
verified f25 : final 25 118 t25
verified f26 : final 26 123 t26
verified f27 : final 27 128 t27
end Table

/-- In dimensions 17 to 25 at most `5d+3` noncontacts force the core. -/
theorem four_middle_core (hd : 17 ≤ d) (hd' : d ≤ 25) (hn : X.card = 2*d+4) (hX : Separated X)
    (he : noncontacts X ≤ 5*d+3) : ContainsCross X := by
  have : d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨ d = 25 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact core_of_table (by omega) (by omega) le_rfl Table.inv19 Table.f19 hn hX he
  · exact core_of_table (by omega) (by omega) le_rfl Table.inv20 Table.f20 hn hX he
  · exact core_of_table (by omega) (by omega) le_rfl Table.inv21 Table.f21 hn hX he
  · exact core_of_table (by omega) (by omega) le_rfl Table.inv22 Table.f22 hn hX he
  · exact core_of_table (by omega) (by omega) le_rfl Table.inv23 Table.f23 hn hX he
  · exact core_of_table (by omega) (by omega) le_rfl Table.inv24 Table.f24 hn hX he
  · exact core_of_table (by omega) (by omega) le_rfl Table.inv25 Table.f25 hn hX he
  · exact core_of_table (by omega) (by omega) le_rfl Table.inv26 Table.f26 hn hX he
  · exact core_of_table (by omega) (by omega) le_rfl Table.inv27 Table.f27 hn hX he

/-- The value at `2d+4` points for every `d ≥ 17`. -/
theorem four_seventeen (hd : 17 ≤ d) : IsMaxContacts d (2*d+4) (fourValue d) :=
  four_of_containment (by omega) fun _ hn hX he _ => by
    by_cases h : d ≤ 25
    · exact four_middle_core hd h hn hX he
    · exact four_large_core (by omega) hn hX he

#print axioms four_seventeen
end ContactProofs.PaperA
