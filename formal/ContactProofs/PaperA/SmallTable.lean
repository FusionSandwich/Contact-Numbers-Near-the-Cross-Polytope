/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Interior integer cases in Section three_small -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- After removing a full cross-polytope section, either the
noncontact count within the sphere is minimal or the only extra
edge is spent there. -/
theorem small_rows {d i q z k : ℕ} (hd : d = 6 ∨ d = 7)
    (hi : 4 ≤ i) (hi' : i+1 ≤ d) (hq : d+3 ≤ i+q) (hz : q ≤ z)
    (he : k ≤ 4*d+1) (hb : z+i*q ≤ k) :
    (z = q ∧ i+q = d+3 ∧ k+2 ≤ i+q+i*q) ∨
    (i+1 = d ∧ q = 4 ∧ z = 5) := by
  have hu : i ≤ 6 := by omega
  interval_cases i <;> omega

/-- The absolute endpoint has precisely three critical components. -/
theorem three_end_count {d q : ℕ} (hd : d = 6 ∨ d = 7)
    (hl : 3 ≤ q) (he : (d+1)*q ≤ 4*d+1) : q = 3 := by
  rcases hd with rfl|rfl <;> omega

#print axioms small_rows
#print axioms three_end_count

end ContactProofs.PaperA
