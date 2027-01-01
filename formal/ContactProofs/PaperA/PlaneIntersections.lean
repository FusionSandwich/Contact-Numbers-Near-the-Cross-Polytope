/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TripleRelation

/-! # Common neighbours of the affine planes over a finite field -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {F : Type*} [Field F] [DecidableEq F] [Fintype F]

/-- Sum over the last coordinate first. -/
theorem plane_slice (i j : TriplePoint F) (x y : F) :
    (∑ z : F, planeEntry i (x,y,z) * planeEntry j (x,y,z)) =
      if planeHeight i x y = planeHeight j x y then 1 else 0 := by
  simp [planeEntry,eq_comm]

theorem plane_cut_y (i j : TriplePoint F) (h : i.1 ≠ j.1) (x : F) :
    (∑ y : F, if planeHeight i x y = planeHeight j x y then (1 : ℝ) else 0) = 1 := by
  let t := (j.2.2-i.2.2 + (i.2.1-j.2.1)*x)/(i.1-j.1)
  have he (y : F) : planeHeight i x y = planeHeight j x y ↔ y = t := by
    unfold planeHeight t
    rw [eq_div_iff (sub_ne_zero.mpr h)]
    constructor <;> intro ha <;> linear_combination ha
  simp only [he]
  simp

theorem plane_cut_x (i j : TriplePoint F) (h : i.2.1 ≠ j.2.1) (y : F) :
    (∑ x : F, if planeHeight i x y = planeHeight j x y then (1 : ℝ) else 0) = 1 := by
  let t := (i.2.2-j.2.2 + (i.1-j.1)*y)/(i.2.1-j.2.1)
  have he (x : F) : planeHeight i x y = planeHeight j x y ↔ x = t := by
    unfold planeHeight t
    rw [eq_div_iff (sub_ne_zero.mpr h)]
    constructor <;> intro ha <;> linear_combination -ha
  simp only [he]
  simp

theorem plane_gram (i j : TriplePoint F) :
    (∑ k, planeEntry i k * planeEntry j k) =
      (if i = j then (Fintype.card F : ℝ)^2 else 0) +
        Fintype.card F * (1 - fibreEntry i j) := by
  simp only [Fintype.sum_prod_type,plane_slice]
  by_cases ha : i.1 = j.1
  · by_cases hb : i.2.1 = j.2.1
    · by_cases hc : i = j
      · subst j
        simp [fibreEntry,sq]
      · have hne : i.2.2 ≠ j.2.2 := fun he => hc (Prod.ext ha (Prod.ext hb he))
        have hn (x y : F) : planeHeight i x y ≠ planeHeight j x y := by
          unfold planeHeight
          rw [ha,hb]
          exact fun h => hne (by linear_combination h)
        simp [hn,hc,fibreEntry,ha,hb]
    · have hc : i ≠ j := fun h => hb (by rw [h])
      rw [sum_comm]
      simp only [plane_cut_x i j hb]
      simp [hc,fibreEntry,Ne.symm hb]
  · have hc : i ≠ j := fun h => ha (by rw [h])
    simp only [plane_cut_y i j ha]
    simp [hc,fibreEntry,Ne.symm ha]

#print axioms plane_gram

end ContactProofs.PaperA
