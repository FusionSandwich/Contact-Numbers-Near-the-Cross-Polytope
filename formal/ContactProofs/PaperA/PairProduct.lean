/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairMatrices

/-! # Entries and block support of the transformed matrix -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Pairing

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
variable (P : Pairing A)

def G : Matrix ι ι ℝ := A - P.A₀
def Q : Matrix ι ι ℝ := P.C * P.G
def T : Matrix ι ι ℝ := P.Q * P.C

theorem G_nonneg (i j : ι) : 0 ≤ P.G i j := by
  by_cases h : j = P.p i
  · subst j; simp [G,A₀,w]
  · simpa [G,A₀,h] using P.nn i j

theorem G_zero (i : ι) : P.G i i = 0 ∧ P.G i (P.p i) = 0 := by
  constructor
  · by_cases h : i = P.p i
    · simp [G,A₀,w,← h]
    · simp [G,A₀,h,P.diag]
  · simp [G,A₀,w]

theorem G_of_zero {i j : ι} (h : A i j = 0) : P.G i j = 0 := by
  by_cases he : j = P.p i
  · rw [he]; exact (P.G_zero i).2
  · simp [G,A₀,he,h]

theorem G_hermitian : P.G.IsHermitian := by
  refine Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j => ?_)
  simp only [G,Matrix.sub_apply,P.symm j i,P.A₀_symm j i]

theorem Q_entry (i j : ι) :
    P.Q i j = P.a i * P.G i j + P.b i * P.G (P.p i) j :=
  P.C_vec (P.G.col j) i

theorem T_entry (i j : ι) :
    P.T i j = P.a j * P.Q i j + P.b j * P.Q i (P.p j) := by
  have h : P.T i j = (P.C *ᵥ P.Q i) j := by
    simp only [T,Matrix.mul_apply,mulVec,dotProduct]
    apply sum_congr rfl
    intro k _
    rw [P.C_symm k j,mul_comm]
  exact h.trans (P.C_vec _ j)

theorem T_hermitian : P.T.IsHermitian := by
  change (P.C * P.G * P.C)ᴴ = _
  rw [conjTranspose_mul,conjTranspose_mul,P.C_hermitian.eq,P.G_hermitian.eq,
      ← Matrix.mul_assoc]
  try rfl

theorem Q_nonneg (i j : ι) : 0 ≤ P.Q i j := by
  rw [P.Q_entry]
  exact add_nonneg (mul_nonneg (P.coeff i).1 (P.G_nonneg _ _))
    (mul_nonneg (P.coeff i).2 (P.G_nonneg _ _))

theorem T_nonneg (i j : ι) : 0 ≤ P.T i j := by
  rw [P.T_entry]
  exact add_nonneg (mul_nonneg (P.coeff j).1 (P.Q_nonneg _ _))
    (mul_nonneg (P.coeff j).2 (P.Q_nonneg _ _))

theorem T_zero (i : ι) : P.T i i = 0 ∧ P.T i (P.p i) = 0 := by
  have h : P.G (P.p i) i = 0 := by simpa only [P.inv] using (P.G_zero (P.p i)).2
  simp only [P.T_entry,P.Q_entry,P.inv,(P.G_zero i).1,(P.G_zero i).2,
    (P.G_zero (P.p i)).1,h,mul_zero,add_zero,and_self]

theorem T_shift : 1 - P.T = P.C * (1-A) * P.C := by
  have h : 1-A = (1-P.A₀) - P.G := by unfold G; abel
  rw [h,Matrix.mul_sub,Matrix.sub_mul,P.inverse_eq]
  try rfl

theorem T_energy (x : ι → ℝ) : energy P.T x = energy A (P.C *ᵥ x) := by
  rw [energy,energy,P.T_shift,← mulVec_mulVec,← mulVec_mulVec,hermitian_swap P.C_hermitian,
    dotProduct_comm]

#print axioms T_shift
#print axioms T_energy
#print axioms T_hermitian

end ContactProofs.PaperA.Pairing
