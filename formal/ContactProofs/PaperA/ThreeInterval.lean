/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The two integer endpoints in the three-outsider count -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- Simultaneous use of the critical-component and simplex budgets
in Section three_deletion. The slack variable w cancels. -/
theorem three_interval {d i q k : ℕ} (hd : 8 ≤ d) (hi : 3 ≤ i) (hu : i+1 ≤ d)
    (hq : d+3 ≤ i+q) (he : k ≤ 4*d+1) (hb : (i+1)*q ≤ k)
    (hs : 2*d+3+i*q ≤ d+1+k+q) : i = 3 := by
  by_contra h
  by_cases h4 : i = 4
  · subst i; omega
  have hi' : 5 ≤ i := by omega
  have hx : 5*d ≤ k+6 := by
    have hl := Nat.mul_le_mul_left (i-1) hq
    have hp := Nat.mul_le_mul_left (i-5) hu
    have h1 := Nat.sub_add_cancel (show 1 ≤ i by omega)
    have h5 := Nat.sub_add_cancel hi'
    generalize i-1 = a at hl h1
    generalize i-5 = b at hp h5
    have h1' := congrArg (fun n => n*(d+3)) h1
    have h1'' := congrArg (fun n => n*(i+q)) h1
    have h5' := congrArg (fun n => n*d) h5
    have h5'' := congrArg (fun n => n*(i+1)) h5
    nlinarith only [hl,hp,hs,h1',h1'',h5',h5'']
  omega

#print axioms three_interval

end ContactProofs.PaperA
