/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Rates
import ContactProofs.PaperA.CapCriterion

/-! # First- and second-order motions of points outside a fixed cross-polytope

The coordinates `v = 2x/(|x|²-1)` of Theorem `th:allsecond`, with their first and second
derivatives along a motion, written as algebraic expressions. The scale is contact length `√2`. -/

open Classical Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-! ### Normalizing the motion on the core -/

theorem skew_symm {W : E d →ₗ[ℝ] E d} (hW : ∀ x, ⟪W x, x⟫ = 0) (x y : E d) : ⟪W x, y⟫ = -⟪x, W y⟫ := by
  have h := hW (x+y)
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hW, hW, real_inner_comm x (W y)] at h
  linarith

/-- The second-order equations of a contact. -/
def Bent (X : Finset (E d)) (u w : E d → E d) : Prop := ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
  ‖u x - u y‖^2 + 2 * ⟪x - y, w x - w y⟫ = 0

/-- Subtracting a trivial motion at first order changes the second-order term accordingly. -/
theorem Bent.sub_trivial {X : Finset (E d)} {u w : E d → E d} (h : Bent X u w)
    (b : E d) (W : E d →ₗ[ℝ] E d) (hW : ∀ x, ⟪W x, x⟫ = 0) :
    Bent X (fun x => u x - (b + W x)) fun x => w x - W (u x) + (1/2:ℝ) • W (W x) := by
  intro x hx y hy hxy
  have h1 := h x hx y hy hxy
  set D := x - y
  set U := u x - u y
  have e1 : u x - (b + W x) - (u y - (b + W y)) = U - W D := by
    simp only [U, D, map_sub]; abel
  have e2 : w x - W (u x) + (1/2:ℝ) • W (W x) - (w y - W (u y) + (1/2:ℝ) • W (W y)) =
      (w x - w y) - W U + (1/2:ℝ) • W (W D) := by
    simp only [U, D, map_sub, smul_sub]; abel
  rw [e1, e2, norm_sub_sq_real, inner_add_right, inner_sub_right, inner_smul_right]
  have e3 : ⟪D, W U⟫ = -⟪W D, U⟫ := by rw [skew_symm hW]; ring
  have e4 : ⟪D, W (W D)⟫ = -‖W D‖^2 := by
    have := skew_symm hW D (W D)
    rw [real_inner_self_eq_norm_sq] at this; linarith
  rw [e3, e4, real_inner_comm U (W D)]
  linarith

theorem Bent.sub_second {X : Finset (E d)} {u w : E d → E d} (h : Bent X u w)
    (b : E d) (W : E d →ₗ[ℝ] E d) (hW : ∀ x, ⟪W x, x⟫ = 0) : Bent X u fun x => w x - (b + W x) := by
  intro x hx y hy hxy
  have h1 := h x hx y hy hxy
  have e1 : w x - (b + W x) - (w y - (b + W y)) = (w x - w y) - W (x - y) := by rw [map_sub]; abel
  rw [e1, inner_sub_right, real_inner_comm (W (x-y)), hW, sub_zero]
  exact h1

/-- To prove second-order rigidity one may keep the core fixed to second order. -/
theorem second_of_fixed (hd : 3 ≤ d) {X : Finset (E d)} (hc : cross d ⊆ X)
    (h : ∀ u w : E d → E d, Motion X u → Bent X u w → (∀ z ∈ cross d, u z = 0) → (∀ z ∈ cross d, w z = 0) →
      ∀ x ∈ X, u x = 0) : SecondRigid X := by
  intro u w h1 h2
  obtain ⟨b,W,hW,he⟩ := cross_motion hd u fun a ha c hc' => h1 a (hc ha) c (hc hc')
  have m1 := h1.sub_trivial b W hW
  have m2 : Bent X _ _ := Bent.sub_trivial h2 b W hW
  set u' := fun x => u x - (b + W x)
  set w' := fun x => w x - W (u x) + (1/2:ℝ) • W (W x)
  have h0 : ∀ z ∈ cross d, u' z = 0 := fun z hz => by simp only [u', he z hz, sub_self]
  have hw' : Motion (cross d) w' := by
    intro x hx y hy hxy
    have := m2 x (hc hx) y (hc hy) hxy
    rw [h0 x hx, h0 y hy, sub_self, norm_zero] at this
    linarith
  obtain ⟨b',W',hW',he'⟩ := cross_motion hd w' hw'
  refine ⟨b,W,hW,fun x hx => ?_⟩
  exact sub_eq_zero.mp (h u' _ m1 (m2.sub_second b' W' hW') h0
    (fun z hz => by rw [he' z hz, sub_self]) x hx)

/-- To prove rigidity one may keep the core fixed. -/
theorem rigid_of_fixed (hd : 3 ≤ d) {X : Finset (E d)} (hc : cross d ⊆ X)
    (h : ∀ u : E d → E d, Motion X u → (∀ z ∈ cross d, u z = 0) → ∀ x ∈ X, u x = 0) : Rigid X := by
  intro u h1
  obtain ⟨b,W,hW,he⟩ := cross_motion hd u fun a ha c hc' => h1 a (hc ha) c (hc hc')
  exact ⟨b,W,hW,fun x hx => sub_eq_zero.mp (h _ (h1.sub_trivial b W hW)
    (fun z hz => by rw [he z hz, sub_self]) x hx)⟩

/-! ### The coordinates of one point -/

/-- The coordinates of an added point: `v`, the radius `R`, their first derivatives `a, r` and
second derivatives `c, s`. -/
structure Jet (d : ℕ) where
  v : Fin d → ℝ
  a : Fin d → ℝ
  c : Fin d → ℝ
  R : ℝ
  r : ℝ
  s : ℝ
  one : 1 < R
  rad : R^2 = 1 + v ⬝ᵥ v
  rad1 : R * r = v ⬝ᵥ a
  rad2 : R * s + r^2 = v ⬝ᵥ c + a ⬝ᵥ a
  bound : ∀ k, |v k| ≤ 1

/-- The jet of the point `x/√2` moving with velocity `U` and acceleration `W`. -/
def jet (x U W : Fin d → ℝ) (h : 0 < height x) (hx : ∀ k, |x k| ≤ height x) : Jet d where
  v := (height x)⁻¹ • x
  a := (height x)⁻¹ • (U - (x ⬝ᵥ U) • (height x)⁻¹ • x)
  c := (height x)⁻¹ • (W - (U ⬝ᵥ U + x ⬝ᵥ W) • (height x)⁻¹ • x -
    (2 * (x ⬝ᵥ U)) • (height x)⁻¹ • (U - (x ⬝ᵥ U) • (height x)⁻¹ • x))
  R := 1 + (height x)⁻¹
  r := -(x ⬝ᵥ U) * (height x)⁻¹^2
  s := -(U ⬝ᵥ U + x ⬝ᵥ W) * (height x)⁻¹^2 + 2 * (x ⬝ᵥ U)^2 * (height x)⁻¹^3
  one := by have := inv_pos.mpr h; linarith
  rad := by
    have h1 : x ⬝ᵥ x = 2 * height x + 1 := by
      unfold height dotProduct; simp only [← sq]; ring
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, h1]
    field_simp; ring
  rad1 := by
    have h1 : x ⬝ᵥ x = 2 * height x + 1 := by
      unfold height dotProduct; simp only [← sq]; ring
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_sub, h1]
    field_simp; ring
  rad2 := by
    have h1 : x ⬝ᵥ x = 2 * height x + 1 := by
      unfold height dotProduct; simp only [← sq]; ring
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_sub, sub_dotProduct, h1,
      dotProduct_comm U x]
    field_simp; ring
  bound := fun k => by
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr h), inv_mul_le_iff₀ h, mul_one]
    exact hx k

theorem jet_pole {x U W : Fin d → ℝ} (h : 0 < height x) (hx : ∀ k, |x k| ≤ height x) {k : Fin d} {σ : ℝ}
    (hk : x k = σ * height x) (hσ : σ * σ = 1) (h1 : x ⬝ᵥ U = σ * U k) :
    (jet x U W h hx).v k = σ ∧ (jet x U W h hx).a k = 0 ∧
      (U ⬝ᵥ U + x ⬝ᵥ W = σ * W k → (jet x U W h hx).c k = 0) := by
  have hv : (height x)⁻¹ * x k = σ := by rw [hk]; field_simp
  have ha : (jet x U W h hx).a k = 0 := by
    simp only [jet, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hv, h1]
    linear_combination -(height x)⁻¹ * U k * hσ
  refine ⟨by simpa [jet] using hv,ha,fun h2 => ?_⟩
  simp only [jet, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hv] at ha ⊢
  rw [ha, h2]
  linear_combination -(height x)⁻¹ * W k * hσ

/-- The equations of two touching points, up to second order. -/
theorem jet_contact {x U W y U' W' : Fin d → ℝ} (h : 0 < height x) (hx : ∀ k, |x k| ≤ height x)
    (h' : 0 < height y) (hy : ∀ k, |y k| ≤ height y) (h0 : (x-y) ⬝ᵥ (x-y) = 2) :
    let p := jet x U W h hx
    let q := jet y U' W' h' hy
    p.R + q.R - p.v ⬝ᵥ q.v = 2 ∧
    ((x-y) ⬝ᵥ (U-U') = 0 → p.a ⬝ᵥ q.v + p.v ⬝ᵥ q.a = p.r + q.r ∧
      ((U-U') ⬝ᵥ (U-U') + (x-y) ⬝ᵥ (W-W') = 0 →
        p.c ⬝ᵥ q.v + 2 * (p.a ⬝ᵥ q.a) + p.v ⬝ᵥ q.c = p.s + q.s)) := by
  intro p q
  have e1 : x ⬝ᵥ x = 2 * height x + 1 := by unfold height dotProduct; simp only [← sq]; ring
  have e2 : y ⬝ᵥ y = 2 * height y + 1 := by unfold height dotProduct; simp only [← sq]; ring
  have e3 : x ⬝ᵥ y = height x + height y := by
    simp only [dotProduct_sub, sub_dotProduct, e1, e2, dotProduct_comm y x] at h0
    linarith
  simp only [p, q, jet]
  refine ⟨?_,fun h1 => ?_⟩
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, e3]
    field_simp; ring
  have e4 : U ⬝ᵥ y = x ⬝ᵥ U + y ⬝ᵥ U' - x ⬝ᵥ U' := by
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm y U] at h1
    linarith
  constructor
  · simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_sub, sub_dotProduct, e3, e4]
    field_simp; ring
  · intro h2
    have e5 : W ⬝ᵥ y = U ⬝ᵥ U - 2 * (U ⬝ᵥ U') + U' ⬝ᵥ U' + x ⬝ᵥ W + y ⬝ᵥ W' - x ⬝ᵥ W' := by
      simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm y W, dotProduct_comm U' U] at h2
      linarith
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_sub, sub_dotProduct, e3, e4, e5]
    field_simp; ring

theorem jet_zero {x U W : Fin d → ℝ} (h : 0 < height x) (hx : ∀ k, |x k| ≤ height x)
    (h1 : (jet x U W h hx).a = 0) : U = 0 := by
  have h2 := (jet x U W h hx).rad1
  rw [h1, dotProduct_zero] at h2
  have h3 : x ⬝ᵥ U = 0 := by
    have h4 := (mul_eq_zero.mp h2).resolve_left (by linarith [(jet x U W h hx).one])
    simp only [jet] at h4
    have h5 : (height x)⁻¹^2 ≠ 0 := by positivity
    linarith [(mul_eq_zero.mp h4).resolve_right h5]
  simp only [jet, h3, zero_smul, sub_zero] at h1
  exact (smul_eq_zero.mp h1).resolve_left (by positivity)

/-! ### From the points to the coordinates -/

/-- A vector in the scale with contacts of length `√2`. -/
def up (x : E d) : Fin d → ℝ := fun k => Real.sqrt 2 * x k

theorem up_dot (x y : E d) : up x ⬝ᵥ up y = 2 * ⟪x,y⟫ := by
  rw [PiLp.inner_apply, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [up, RCLike.inner_apply, conj_trivial]
  linear_combination (x k * y k) * root2_sq

theorem up_sub (x y : E d) : up (x - y) = up x - up y := by
  ext k; simp [up, mul_sub]

theorem site_up (x : E d) : site (up x) = x := by
  ext k
  have : Real.sqrt 2 ≠ 0 := by positivity
  rw [site_apply, up]; field_simp

theorem up_eq_zero {x : E d} (h : up x = 0) : x = 0 := by
  rw [← site_up x, h]; ext k; simp

theorem up_smul (a : ℝ) (x : E d) : up (a • x) = a • up x := by
  ext k; simp [up]; ring

/-- First- and second-order equations at a contact, in the larger scale. -/
theorem up_contact {x y u u' w w' : E d} :
    (dist x y = 1 → (up x - up y) ⬝ᵥ (up x - up y) = 2) ∧
    (⟪x - y, u - u'⟫ = 0 → (up x - up y) ⬝ᵥ (up u - up u') = 0) ∧
    (‖u - u'‖^2 + 2 * ⟪x - y, w - w'⟫ = 0 → (up u - up u') ⬝ᵥ (up u - up u') +
      (up x - up y) ⬝ᵥ (up ((2:ℝ) • w) - up ((2:ℝ) • w')) = 0) := by
  rw [← up_sub, ← up_sub, ← up_sub, up_dot, up_dot, up_dot, up_dot, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← smul_sub, inner_smul_right, dist_eq_norm]
  exact ⟨fun h => by rw [h]; norm_num,fun h => by rw [h]; norm_num,fun h => by linarith⟩

/-- An added point sees one sign and no velocity on an axis where it touches a pole. -/
theorem pole_equations {x u w : E d} {k : Fin d} (hd : |up x k| = height (up x)) (hp : 0 < height (up x))
    (h1 : ∀ z ∈ cross d, dist x z = 1 → ⟪x - z, u⟫ = 0) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ up x k = σ * height (up x) ∧ up x ⬝ᵥ up u = σ * up u k ∧
      ((∀ z ∈ cross d, dist x z = 1 → ‖u‖^2 + 2 * ⟪x - z, w⟫ = 0) →
        up u ⬝ᵥ up u + up x ⬝ᵥ up ((2:ℝ) • w) = σ * up ((2:ℝ) • w) k) := by
  have r2 := root2_sq
  have hax : ∀ y : E d, ⟪axis k,y⟫ = 1/Real.sqrt 2 * y k := fun y => by rw [real_inner_comm, axis_inner]
  have h3 : 2 * (1/Real.sqrt 2) = Real.sqrt 2 := by
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; linarith
  rcases abs_choice (up x k) with h | h
  · have hc : dist x (axis k) = 1 := by
      have := (site_positive_contact (up x) k).mpr (h ▸ hd)
      rwa [site_up] at this
    have hm := mem_cross.mpr ⟨k,Or.inl rfl⟩
    refine ⟨1,Or.inl rfl,by rw [one_mul, ← h, hd],?_,fun h2 => ?_⟩
    · have := h1 _ hm hc
      rw [inner_sub_left, hax] at this
      rw [up_dot, up]
      linear_combination 2 * this + u k * h3
    · have := h2 _ hm hc
      rw [inner_sub_left, hax] at this
      rw [up_dot, up_dot, inner_smul_right, real_inner_self_eq_norm_sq, up, PiLp.smul_apply, smul_eq_mul]
      linear_combination 2 * this + 2 * w k * h3
  · have hc : dist x (-axis k) = 1 := by
      have := (site_negative_contact (up x) k).mpr (by rw [← hd, h, neg_neg])
      rwa [site_up] at this
    have hm := mem_cross.mpr ⟨k,Or.inr rfl⟩
    refine ⟨-1,Or.inr rfl,by rw [← hd, h]; ring,?_,fun h2 => ?_⟩
    · have := h1 _ hm hc
      rw [inner_sub_left, inner_neg_left, hax] at this
      rw [up_dot, up]
      linear_combination 2 * this - u k * h3
    · have := h2 _ hm hc
      rw [inner_sub_left, inner_neg_left, hax] at this
      rw [up_dot, up_dot, inner_smul_right, real_inner_self_eq_norm_sq, up, PiLp.smul_apply, smul_eq_mul]
      linear_combination 2 * this - 2 * w k * h3

#print axioms second_of_fixed
#print axioms jet_contact
#print axioms pole_equations

end ContactProofs.PaperA
