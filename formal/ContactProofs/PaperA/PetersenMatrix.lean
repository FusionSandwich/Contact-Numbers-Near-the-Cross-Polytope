/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The Petersen matrix and the incidence factorization -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Petersen

open Matrix
abbrev V := Fin 10
abbrev I := Fin 5

/-- Lexicographic numbering of the two-element subsets. -/
def edge : V → I × I := ![(0,1),(0,2),(0,3),(0,4),(1,2),(1,3),(1,4),(2,3),(2,4),(3,4)]

def incident (a : I) (i : V) : Bool := a == (edge i).1 || a == (edge i).2

def adjacent (i j : V) : Bool :=
  !(incident (edge i).1 j) && !(incident (edge i).2 j)

def A : Matrix V V ℝ := Matrix.of fun i j => if adjacent i j then 1 else 0
def M : Matrix V V ℝ := 1-A

def flag (a : I) (i : V) : ℝ := if incident a i then 1 else 0

theorem edge_test : ∀ i j : V, adjacent i j = adjacent j i ∧
    (i = j ↔ incident (edge i).1 j = true ∧ incident (edge i).2 j = true) := by
  decide +kernel

theorem symm (i j : V) : M i j = M j i := by
  simp only [M,A,Matrix.sub_apply,Matrix.one_apply,Matrix.of_apply,
    (edge_test i j).1]
  by_cases h : i = j
  · subst h; rfl
  · rw [if_neg h,if_neg (Ne.symm h)]

theorem entry (i j : V) :
    M i j = flag (edge i).1 j + flag (edge i).2 j - 1 := by
  simp only [M,A,Matrix.sub_apply,Matrix.one_apply,Matrix.of_apply,
    (edge_test i j).2,adjacent,flag]
  rcases Bool.eq_false_or_eq_true (incident (edge i).1 j) with h | h <;>
    rcases Bool.eq_false_or_eq_true (incident (edge i).2 j) with h' | h' <;>
    simp [h,h']

/-- Equation (star) as a linear map. -/
def stars : (I → ℝ) →ₗ[ℝ] (V → ℝ) where
  toFun z i := z (edge i).1 + z (edge i).2
  map_add' u v := by ext i; simp only [Pi.add_apply]; ring
  map_smul' t u := by ext i; simp only [Pi.smul_apply,smul_eq_mul,mul_add,RingHom.id_apply]

theorem stars_apply (z : I → ℝ) (i : V) :
    stars z i = z (edge i).1 + z (edge i).2 := rfl

def coeff (y : V → ℝ) (a : I) : ℝ :=
  (∑ i, flag a i * y i) - (∑ i, y i)/2

theorem factor (y : V → ℝ) : M *ᵥ y = stars (coeff y) := by
  funext i
  simp only [mulVec,dotProduct,entry,sub_mul,add_mul,one_mul,sum_add_distrib,
    sum_sub_distrib,stars_apply,coeff]
  ring

#print axioms entry
#print axioms factor

end ContactProofs.PaperA.Petersen
