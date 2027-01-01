/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourOrthogonal
import ContactProofs.PaperA.Segment

/-! # The common sphere and chords in the ten-point problem -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

namespace SegmentSphere
variable {U : Finset (E 4)} {p : E 4 → E 4} {n x y a b : E 4}
variable (H : SegmentSphere U p n)
include H

/-- Two distinct common contacts are reflections in the radial line
through the midpoint of the two points. -/
theorem reflection (hx : x ∈ U) (hy : y ∈ U) (ha : a ∈ U) (hb : b ∈ U)
    (hxy : x ≠ y) (hab : a ≠ b)
    (hxa : dist x a = 1) (hxb : dist x b = 1) (hya : dist y a = 1) (hyb : dist y b = 1) :
    (3 - dist x y ^ 2) • (p a + p b) = p x + p y := by
  let s := p x + p y
  let t := p a + p b
  have hs : s ≠ 0 := by
    have he : ⟪s,p a⟫ = 1/2 := by
      rw [show s = p x+p y from rfl,inner_add_left,H.contact hx ha hxa,H.contact hy ha hya]
      norm_num
    intro h
    rw [h,inner_zero_left] at he
    norm_num at he
  have hd : p x - p y ≠ 0 := by rw [H.diff]; exact sub_ne_zero.mpr hxy
  have he : p a - p b ≠ 0 := by rw [H.diff]; exact sub_ne_zero.mpr hab
  have hns : ⟪n,s⟫ = 0 := by simp [s,inner_add_right,H.perp _ hx,H.perp _ hy]
  have hnt : ⟪n,t⟫ = 0 := by simp [t,inner_add_right,H.perp _ ha,H.perp _ hb]
  have hsd : ⟪s,p x - p y⟫ = 0 := by
    simp only [s,inner_sub_right,inner_add_left,H.self _ hx,H.self _ hy,real_inner_comm (p x) (p y)]
    ring
  have hte : ⟪t,p a - p b⟫ = 0 := by
    simp only [t,inner_sub_right,inner_add_left,H.self _ ha,H.self _ hb,real_inner_comm (p a) (p b)]
    ring
  have hse : ⟪s,p a - p b⟫ = 0 := by
    simp [s,inner_add_left,inner_sub_right,H.contact hx ha hxa,H.contact hx hb hxb,
      H.contact hy ha hya,H.contact hy hb hyb]
  have hdt : ⟪p x - p y,t⟫ = 0 := by
    simp [t,inner_sub_left,inner_add_right,H.contact hx ha hxa,H.contact hx hb hxb,
      H.contact hy ha hya,H.contact hy hb hyb]
  have hst : ⟪s,t⟫ = 1 := by
    simp only [s,t,inner_add_left,inner_add_right,H.contact hx ha hxa,H.contact hx hb hxb,
      H.contact hy ha hya,H.contact hy hb hyb]
    norm_num
  change (3 - dist x y ^ 2) • t = s
  apply sub_eq_zero.mp
  refine perpendicular_four H.normal hs hd he hns ?_ ?_ hsd hse ?_ ?_ ?_ ?_ ?_
  · rw [inner_sub_right,H.perp _ hx,H.perp _ hy,sub_self]
  · rw [inner_sub_right,H.perp _ ha,H.perp _ hb,sub_self]
  · simp [inner_sub_left,inner_sub_right,H.contact hx ha hxa,H.contact hx hb hxb,
      H.contact hy ha hya,H.contact hy hb hyb]
  · rw [real_inner_comm n,inner_sub_right,real_inner_smul_right,hnt,hns,mul_zero,sub_self]
  · have hss : ⟪s,s⟫ = 3 - dist x y ^ 2 := H.sum_sq hx hy
    rw [inner_sub_left,real_inner_smul_left,real_inner_comm s t,hst,hss,mul_one,sub_self]
  · rw [inner_sub_left,real_inner_smul_left,real_inner_comm (p x-p y) t,hdt,hsd,mul_zero,sub_self]
  · rw [inner_sub_left,real_inner_smul_left,hte,hse,mul_zero,sub_self]

end SegmentSphere
#print axioms SegmentSphere.reflection
end ContactProofs.PaperA
