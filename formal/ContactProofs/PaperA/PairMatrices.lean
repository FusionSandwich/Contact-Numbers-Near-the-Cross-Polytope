/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairScalars
import ContactProofs.PaperA.CenterShift

/-! # The disjoint-pairs change of variables in Corollary `cor:j` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An involution recording the two-element blocks, fixing singletons. -/
structure Pairing (A : Matrix ι ι ℝ) where
  p : Equiv.Perm ι
  inv : ∀ i, p (p i) = i
  symm : ∀ i j, A i j = A j i
  diag : ∀ i, A i i = 0
  nn : ∀ i j, 0 ≤ A i j
  lt : ∀ i, A i (p i) < 1
  edge : ∀ i, p i ≠ i → 0 < A i (p i)

namespace Pairing
variable {A : Matrix ι ι ℝ} (P : Pairing A)

def w (i : ι) := A i (P.p i)
def a (i : ι) := pairDiag (P.w i)
def b (i : ι) := pairOff (P.w i)

theorem w_mate (i : ι) : P.w (P.p i) = P.w i := by
  unfold w
  rw [P.inv,P.symm]

theorem a_mate (i : ι) : P.a (P.p i) = P.a i := by simp only [a,P.w_mate]
theorem b_mate (i : ι) : P.b (P.p i) = P.b i := by simp only [b,P.w_mate]

theorem coeff (i : ι) : 0 ≤ P.a i ∧ 0 ≤ P.b i :=
  pair_coeff_nonneg (P.nn _ _) (P.lt i)

/-- The internal edges and the inverse square root, including singleton blocks. -/
def A₀ : Matrix ι ι ℝ := Matrix.of fun i j => if j = P.p i then P.w i else 0
def C : Matrix ι ι ℝ := Matrix.of fun i j =>
  (if j = i then P.a i else 0) + (if j = P.p i then P.b i else 0)

theorem mate_iff {i j : ι} : j = P.p i ↔ i = P.p j := by
  constructor
  · intro h; rw [h,P.inv]
  · intro h; rw [h,P.inv]

theorem A₀_symm (i j : ι) : P.A₀ i j = P.A₀ j i := by
  by_cases h : j = P.p i
  · subst j
    simp only [A₀,of_apply,P.inv,P.w_mate,if_true]
  · simp only [A₀,of_apply,if_neg h,if_neg (mt P.mate_iff.mpr h)]

theorem C_symm (i j : ι) : P.C i j = P.C j i := by
  have h₁ : (if j = i then P.a i else 0) = (if i = j then P.a j else 0) := by
    by_cases h : i = j
    · subst j; rfl
    · rw [if_neg h,if_neg (Ne.symm h)]
  have h₂ : (if j = P.p i then P.b i else 0) =
      (if i = P.p j then P.b j else 0) := by
    by_cases h : j = P.p i
    · subst j; rw [P.b_mate,P.inv,if_pos rfl,if_pos rfl]
    · rw [if_neg h,if_neg (mt P.mate_iff.mpr h)]
  exact congrArg₂ (· + ·) h₁ h₂

theorem C_hermitian : P.C.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (Matrix.IsSymm.ext fun i j => P.C_symm j i)

theorem A₀_vec (x : ι → ℝ) (i : ι) : (P.A₀ *ᵥ x) i = P.w i * x (P.p i) := by
  simp [mulVec,dotProduct,A₀,ite_mul]

theorem C_vec (x : ι → ℝ) (i : ι) :
    (P.C *ᵥ x) i = P.a i * x i + P.b i * x (P.p i) := by
  simp [mulVec,dotProduct,C,add_mul,sum_add_distrib,ite_mul]

theorem inverse_vec (x : ι → ℝ) :
    P.C *ᵥ ((1-P.A₀) *ᵥ (P.C *ᵥ x)) = x := by
  funext i
  simp only [sub_mulVec,one_mulVec,P.C_vec,Pi.sub_apply,P.A₀_vec,
    P.a_mate,P.b_mate,P.w_mate,P.inv]
  exact pair_inverse (P.nn i (P.p i)) (P.lt i) (x i) (x (P.p i))

theorem inverse_eq : P.C * (1-P.A₀) * P.C = 1 := by
  ext i j
  have h := P.inverse_vec (Pi.single j 1)
  rw [mulVec_mulVec,mulVec_mulVec,mulVec_single_one] at h
  have h' := congrFun h i
  change (P.C * (1-P.A₀) * P.C) i j = (Pi.single j (1:ℝ) : ι → ℝ) i at h'
  rw [h',Matrix.one_apply]
  by_cases he : i = j
  · subst j; simp
  · simp [Pi.single_eq_of_ne he,he]

#print axioms inverse_eq
end Pairing

end ContactProofs.PaperA
