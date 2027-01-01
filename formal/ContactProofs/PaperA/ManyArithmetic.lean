/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyStatements

/-! # Converting the general contact target to a noncontact budget -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d j : ℕ}

theorem many_choose (hd : 1 ≤ d) (j : ℕ) :
    (2*d+j).choose 2 = 2*d*(d-1) + j*d + j.choose 2 + (j+1)*d := by
  induction j with
  | zero =>
    rw [Nat.add_zero,Nat.choose_two_right]
    have he : 2*d*(2*d-1) = (2*d*(d-1)+d)*2 := by
      have ha : 2*d-1+1 = 2*d := by omega
      have hb := Nat.sub_add_cancel hd
      nlinarith [congrArg (fun n => 2*d*n) ha,congrArg (fun n => 4*d*n) hb]
    rw [he]
    simp
  | succ j ih =>
    change ((2*d+j)+1).choose (1+1) = _
    rw [Nat.choose_succ_succ,Nat.choose_one_right,ih]
    have he : (j+1).choose 2 = j + j.choose 2 := by
      rw [Nat.choose_succ_succ,Nat.choose_one_right]
    rw [he]
    ring

theorem manyLoss_le (d j : ℕ) : manyLoss d j ≤ j := by
  unfold manyLoss
  split
  · omega
  · split <;> omega

theorem many_balance (hd : 1 ≤ d) (j : ℕ) :
    (2*d+j).choose 2 = manyValue d j + ((j+1)*d + manyLoss d j) := by
  rw [many_choose hd,manyValue]
  have h := manyLoss_le d j
  have hj := Nat.mul_le_mul_left j hd
  rw [Nat.mul_one] at hj
  omega

theorem many_range (hj : 1 ≤ j) (hd : 900*(j+2)^2 ≤ d) :
    8100 ≤ d ∧ 2*j+3 ≤ d := by constructor <;> nlinarith

theorem many_strict (hd : 2*j+3 ≤ d) :
    (j+1)*d + manyLoss d j < (j+2)*(d-1) := by
  have hu := manyLoss_le d j
  have he := Nat.sub_add_cancel (show 1 ≤ d by omega)
  have h := congrArg (fun n => (j+2)*n) he
  nlinarith

/-- The numerical implication used at a maximizing configuration. -/
theorem few_of_many {X : Finset (E d)} (hn : X.card = 2*d+j)
    (hd : 2*j+3 ≤ d) (hc : manyValue d j ≤ contacts X) :
    noncontacts X < (j+2)*(d-1) := by
  rw [noncontacts,hn,many_balance (by omega)]
  have := many_strict hd
  omega

theorem cap_penalty (c : ℕ) :
    c ≤ c.choose 2 + 1 ∧ (c.choose 2 < c → c = 1 ∨ c = 2) := by
  by_cases hc : c ≤ 2
  · interval_cases c <;> decide
  have h : c ≤ c.choose 2 := by
    rw [Nat.choose_two_right]
    have h' := Nat.mul_le_mul_left c (show 2 ≤ c-1 by omega)
    omega
  omega

#print axioms many_choose
#print axioms many_balance
#print axioms cap_penalty

end ContactProofs.PaperA
