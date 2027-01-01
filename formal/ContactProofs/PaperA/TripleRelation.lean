/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The two relations on field triples in the counterexamples -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- The two incidence relations in the last subsection of the general bound. -/
abbrev TriplePoint (F : Type*) := F × F × F

variable {F : Type*} [Field F] [DecidableEq F]

def planeHeight (i : TriplePoint F) (x y : F) := i.2.2 + i.1*y - i.2.1*x

def planeEntry (i j : TriplePoint F) : ℝ :=
  if j.2.2 = planeHeight i j.1 j.2.1 then 1 else 0

def fibreEntry (i j : TriplePoint F) : ℝ :=
  if j.1 = i.1 ∧ j.2.1 = i.2.1 then 1 else 0

/-- H=B+U=A+2I. -/
def tripleH : Matrix (TriplePoint F) (TriplePoint F) ℝ :=
  Matrix.of fun i j => planeEntry i j + fibreEntry i j

theorem tripleH_symm (i j : TriplePoint F) : tripleH i j = tripleH j i := by
  have he : j.2.2 = planeHeight i j.1 j.2.1 ↔ i.2.2 = planeHeight j i.1 i.2.1 := by
    unfold planeHeight
    constructor <;> intro h <;> linear_combination -h
  have hf : j.1 = i.1 ∧ j.2.1 = i.2.1 ↔ i.1 = j.1 ∧ i.2.1 = j.2.1 :=
    and_congr eq_comm eq_comm
  simp only [tripleH,Matrix.of_apply,planeEntry,fibreEntry,he,hf]

theorem tripleH_diag (i : TriplePoint F) : tripleH i i = 2 := by
  have h : planeHeight i i.1 i.2.1 = i.2.2 := by unfold planeHeight; ring
  norm_num [tripleH,planeEntry,fibreEntry,h]

theorem tripleH_off {i j : TriplePoint F} (h : i ≠ j) :
    tripleH i j = 0 ∨ tripleH i j = 1 := by
  rcases i with ⟨a,b,c⟩
  rcases j with ⟨x,y,z⟩
  by_cases ha : x = a
  · subst x
    by_cases hb : y = b
    · subst y
      have hn : z ≠ c := fun he => h (by rw [he])
      have he : c+a*b-b*a = c := by ring
      simp [tripleH,planeEntry,fibreEntry,planeHeight,he,hn]
    · by_cases h' : z = planeHeight (a,b,c) a y <;> simp [tripleH,planeEntry,fibreEntry,hb,h']
  · by_cases h' : z = planeHeight (a,b,c) x y <;> simp [tripleH,planeEntry,fibreEntry,ha,h']

variable [Fintype F]

theorem plane_row (i : TriplePoint F) :
    (∑ k, planeEntry i k) = (Fintype.card F : ℝ)^2 := by
  have hr (a b : F) : ∑ z : F, planeEntry i (a,b,z) = 1 := by
    simp only [planeEntry]
    simp
  simp only [Fintype.sum_prod_type,hr]
  simp [sq]

theorem fibre_row (i : TriplePoint F) :
    (∑ k, fibreEntry i k) = (Fintype.card F : ℝ) := by
  have hr (a b : F) : ∑ z : F, fibreEntry i (a,b,z) =
      if a = i.1 then (if b = i.2.1 then (Fintype.card F : ℝ) else 0) else 0 := by
    by_cases ha : a = i.1 <;> by_cases hb : b = i.2.1 <;> simp [fibreEntry,ha,hb]
  have hs (a : F) : (∑ b : F, ∑ z : F, fibreEntry i (a,b,z)) =
      if a = i.1 then (Fintype.card F : ℝ) else 0 := by
    simp only [hr,sum_ite_irrel,sum_const_zero,sum_ite_eq',mem_univ,if_true]
  simp only [Fintype.sum_prod_type,hs,sum_ite_eq',mem_univ,if_true]

theorem tripleH_row (i : TriplePoint F) :
    (∑ k, tripleH i k) = (Fintype.card F : ℝ)^2 + Fintype.card F := by
  simp only [tripleH,Matrix.of_apply,sum_add_distrib,plane_row,fibre_row]

#print axioms tripleH_off
#print axioms tripleH_row

end ContactProofs.PaperA
