/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PlaneIntersections

/-! # The restricted eigenvalue identity for field triples -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

theorem fibre_gram (i j : TriplePoint F) :
    (∑ k, fibreEntry i k * fibreEntry j k) = Fintype.card F * fibreEntry i j := by
  have he (k : TriplePoint F) : fibreEntry i k * fibreEntry j k = fibreEntry i j * fibreEntry i k := by
    by_cases h : k.1 = i.1 ∧ k.2.1 = i.2.1
    · have h' : k.1 = j.1 ∧ k.2.1 = j.2.1 ↔ j.1 = i.1 ∧ j.2.1 = i.2.1 := by
        rw [h.1,h.2]
        exact and_congr eq_comm eq_comm
      simp only [fibreEntry,if_pos h,h',one_mul,mul_one]
    · simp [fibreEntry,h]
  simp only [he,← mul_sum,fibre_row]
  ring

theorem plane_fibre (i j : TriplePoint F) :
    (∑ k, planeEntry i k * fibreEntry j k) = 1 := by
  have he (x y : F) :
      (∑ z : F, planeEntry i (x,y,z) * fibreEntry j (x,y,z)) =
        if x = j.1 ∧ y = j.2.1 then 1 else 0 := by
    by_cases h : x = j.1 ∧ y = j.2.1 <;> simp [planeEntry,fibreEntry,h]
  simp only [Fintype.sum_prod_type,he,ite_and]
  simp [sum_ite_irrel]

/-- Equation H²=q²I+(q+2)J, in entry form for the symmetric H=A+2I. -/
theorem tripleH_gram (i j : TriplePoint F) :
    (∑ k, tripleH i k * tripleH j k) =
      (if i = j then (Fintype.card F : ℝ)^2 else 0) + (Fintype.card F + 2) := by
  have h : (∑ k, fibreEntry i k * planeEntry j k) = 1 := by
    simpa only [mul_comm] using plane_fibre j i
  simp only [tripleH,Matrix.of_apply,mul_add,add_mul,sum_add_distrib,
    plane_gram,plane_fibre,h,fibre_gram]
  ring

#print axioms tripleH_gram

end ContactProofs.PaperA
