/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The powers-of-two dimensions and their asymptotic ratio -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Filter Topology

def fieldOrder (n : ℕ) := 2^(n+3)
def fieldExtra (n : ℕ) := fieldOrder n ^ 2 + 3*fieldOrder n
def fieldDim (n : ℕ) := 2^(n+2) * (fieldOrder n ^ 2 - fieldOrder n - 3)

theorem field_order_ge (n : ℕ) : 8 ≤ fieldOrder n := by
  unfold fieldOrder
  rw [pow_add]
  have : 0 < 2^n := by positivity
  omega

theorem field_size (n : ℕ) : 2*fieldDim n + fieldExtra n = fieldOrder n ^ 3 := by
  have hq := field_order_ge n
  have h : 2 * 2^(n+2) = fieldOrder n := by
    change 2 * 2^(n+2) = 2^((n+2)+1)
    rw [pow_succ 2 (n+2),mul_comm]
  have he : fieldOrder n ^ 2 - fieldOrder n - 3 + (fieldOrder n + 3) = fieldOrder n ^ 2 := by
    have hh : fieldOrder n + 3 ≤ fieldOrder n ^ 2 := by nlinarith
    omega
  unfold fieldDim fieldExtra
  rw [← Nat.mul_assoc,h]
  have hh := congrArg (fun k => fieldOrder n*k) he
  nlinarith only [hh]

theorem field_size_real (n : ℕ) :
    2*(fieldDim n : ℝ) + (fieldExtra n : ℝ) = (fieldOrder n : ℝ)^3 := by
  exact_mod_cast field_size n

theorem field_fit (n : ℕ) :
    (fieldOrder n : ℝ)*((fieldOrder n : ℝ)-1)^2/2 ≤ fieldDim n ∧
      1 ≤ fieldDim n ∧ fieldExtra n + 2 < 2*fieldDim n := by
  have hq : (8 : ℝ) ≤ fieldOrder n := by exact_mod_cast field_order_ge n
  have hs := field_size_real n
  have hjs : (fieldExtra n : ℝ) = (fieldOrder n : ℝ)^2 + 3*fieldOrder n := by
    unfold fieldExtra
    push_cast <;> rfl
  have hc := mul_le_mul_of_nonneg_right hq (sq_nonneg (fieldOrder n : ℝ))
  have hh : (fieldExtra n : ℝ) + 2 < 2*(fieldDim n : ℝ) := by nlinarith
  have ht : fieldExtra n + 2 < 2*fieldDim n := by exact_mod_cast hh
  exact ⟨by nlinarith,by omega,ht⟩

/-- The identity 2(jd-e)=q²(q²-4q-9) in the last subsection. -/
theorem field_edge_gap (n e : ℕ)
    (he : 2*(e : ℝ) = (fieldOrder n : ℝ)^3*((fieldOrder n : ℝ)^2+fieldOrder n-2)) :
    e < fieldExtra n * fieldDim n := by
  have hq : (8 : ℝ) ≤ fieldOrder n := by exact_mod_cast field_order_ge n
  have hs := field_size_real n
  have hjs : (fieldExtra n : ℝ) = (fieldOrder n : ℝ)^2 + 3*fieldOrder n := by
    simp [fieldExtra]
  have hp : 0 < (fieldOrder n : ℝ)^2 * ((fieldOrder n : ℝ)^2-4*fieldOrder n-9) :=
    mul_pos (by nlinarith) (by nlinarith)
  have eq : 2*((fieldExtra n : ℝ)*fieldDim n-e) =
      (fieldOrder n : ℝ)^2 * ((fieldOrder n : ℝ)^2-4*fieldOrder n-9) := by
    rw [hjs] at hs ⊢
    linear_combination ((fieldOrder n : ℝ)^2 + 3*fieldOrder n) * hs - he
  have hl : (e : ℝ) < (fieldExtra n : ℝ)*fieldDim n := by linarith
  exact_mod_cast hl

theorem field_strict (n : ℕ) :
    fieldExtra n * fieldDim n < (fieldExtra n + 2)*(fieldDim n-1) := by
  obtain ⟨_,hd,hj⟩ := field_fit n
  have h := congrArg (fun t => (fieldExtra n+2)*t) (Nat.sub_add_cancel hd)
  nlinarith

#print axioms field_size
#print axioms field_fit
#print axioms field_edge_gap

end ContactProofs.PaperA
