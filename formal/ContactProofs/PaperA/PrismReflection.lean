/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourOrthogonal

/-! # The two diagonals of a prism face on the unit sphere -/

open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

/-- Two different common neighbours of a non-antipodal pair on the
unit sphere in three dimensions are reflections in the radial line. -/
theorem prism_reflect (x y a b : E 3) (hx : ⟪x,x⟫ = 1) (hy : ⟪y,y⟫ = 1)
    (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1)
    (hxy : ⟪x,y⟫ ≤ 1/3) (hab : ⟪a,b⟫ ≤ 1/3)
    (hxa : ⟪x,a⟫ = 1/3) (hxb : ⟪x,b⟫ = 1/3)
    (hya : ⟪y,a⟫ = 1/3) (hyb : ⟪y,b⟫ = 1/3) :
    (2 + 2*⟪x,y⟫) • (a+b) = (4/3 : ℝ) • (x+y) := by
  let s := x+y
  let t := a+b
  let u := x-y
  let v := a-b
  have hss : ⟪s,s⟫ = 2+2*⟪x,y⟫ := by
    simp only [s,inner_add_left,inner_add_right,hx,hy,real_inner_comm x y]
    ring
  have hst : ⟪s,t⟫ = 4/3 := by
    simp only [s,t,inner_add_left,inner_add_right,hxa,hxb,hya,hyb]
    norm_num
  have hs : s ≠ 0 := by intro h; rw [h,inner_zero_left] at hst; norm_num at hst
  have hu : u ≠ 0 := by
    intro h
    have he : x = y := sub_eq_zero.mp h
    rw [he,hy] at hxy
    norm_num at hxy
  have hv : v ≠ 0 := by
    intro h
    have he : a = b := sub_eq_zero.mp h
    rw [he,hb] at hab
    norm_num at hab
  have hsu : ⟪s,u⟫ = 0 := by
    simp only [s,u,inner_add_left,inner_sub_right,hx,hy,real_inner_comm x y]
    ring
  have htv : ⟪t,v⟫ = 0 := by
    simp only [t,v,inner_add_left,inner_sub_right,ha,hb,real_inner_comm a b]
    ring
  have hsv : ⟪s,v⟫ = 0 := by simp [s,v,inner_add_left,inner_sub_right,hxa,hxb,hya,hyb]
  have hut : ⟪u,t⟫ = 0 := by simp [u,t,inner_sub_left,inner_add_right,hxa,hxb,hya,hyb]
  have huv : ⟪u,v⟫ = 0 := by simp [u,v,inner_sub_left,inner_sub_right,hxa,hxb,hya,hyb]
  let w := (2+2*⟪x,y⟫) • t - (4/3 : ℝ) • s
  have hsw : ⟪s,w⟫ = 0 := by
    simp only [w,inner_sub_right,real_inner_smul_right,hst,hss]
    ring
  have huw : ⟪u,w⟫ = 0 := by
    simp [w,inner_sub_right,real_inner_smul_right,hut,real_inner_comm s u,hsu]
  have hvw : ⟪v,w⟫ = 0 := by
    simp [w,inner_sub_right,real_inner_smul_right,real_inner_comm t v,htv,real_inner_comm s v,hsv]
  apply sub_eq_zero.mp
  change w = 0
  by_contra hw
  have rev {f g : E 3} (h : ⟪f,g⟫ = 0) : ⟪g,f⟫ = 0 := (real_inner_comm _ _).trans h
  have h := orthogonal_limit ![s,u,v,w] (by
    intro i
    fin_cases i <;> simp [hs,hu,hv,hw]) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [hsu,hsv,hsw,huv,huw,hvw,rev hsu,rev hsv,rev hsw,rev huv,rev huw,rev hvw] at hij ⊢)
  omega

/-- On each rectangular face the difference of the two matching
chords is parallel to the sum of the corresponding radial sums. -/
theorem prism_face (a b c d : E 3) (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1)
    (hc : ⟪c,c⟫ = 1) (hd : ⟪d,d⟫ = 1)
    (hab : ⟪a,b⟫ = 1/3) (hcd : ⟪c,d⟫ = 1/3)
    (hac : ⟪a,c⟫ = 1/3) (hbd : ⟪b,d⟫ = 1/3)
    (had : ⟪a,d⟫ ≤ 1/3) (hcb : ⟪c,b⟫ ≤ 1/3) :
    0 ≤ ⟪a+b,c+d⟫ ∧ ⟪a+b,c+d⟫ < 4/3 ∧
      ∃ r : ℝ, (a-b) - (c-d) = r • ((a+b)+(c+d)) := by
  have he := prism_reflect a d c b ha hd hc hb had hcb hac hab
    ((real_inner_comm c d).trans hcd) ((real_inner_comm b d).trans hbd)
  have hpr := congrArg (fun v : E 3 => ⟪v,c+b⟫) he
  simp only [real_inner_smul_left,inner_add_left,inner_add_right,real_inner_comm c b,
    real_inner_comm c d,real_inner_comm b d,hc,hb,hac,hab,hcd,hbd] at hpr
  have hpos := sq_nonneg ‖(a+d)-(c+b)‖
  rw [← real_inner_self_eq_norm_sq] at hpos
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_comm c b,real_inner_comm a d,real_inner_comm c d,real_inner_comm b d,
    real_inner_comm a b,real_inner_comm a c,ha,hb,hc,hd,hab,hcd,hac,hbd] at hpos
  have hub : ⟪a,d⟫ + ⟪c,b⟫ < 2/3 := by
    by_contra! hn
    have hh : ⟪a,d⟫ = 1/3 := by linarith
    rw [hh] at hpr
    linarith
  rw [inner_add_left,inner_add_right,inner_add_right,hac,hbd,real_inner_comm c b]
  refine ⟨by linarith,by linarith,?_⟩
  let k := 2+2*⟪a,d⟫
  have hp : 0 < k + 4/3 := by dsimp only [k]; linarith
  refine ⟨(k-4/3)/(k+4/3),?_⟩
  apply sub_eq_zero.mp
  have cancel {z : E 3} (h : (k+4/3) • z = 0) : z = 0 :=
    (smul_eq_zero.mp h).resolve_left hp.ne'
  apply cancel
  rw [smul_sub,smul_smul,mul_div_cancel₀ _ hp.ne']
  change k • (c+b) = (4/3 : ℝ) • (a+d) at he
  linear_combination (norm := module) (-2 : ℝ) • he

#print axioms prism_face
end ContactProofs.PaperA
