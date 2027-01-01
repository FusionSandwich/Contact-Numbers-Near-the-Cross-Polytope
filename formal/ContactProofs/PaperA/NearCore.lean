/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Hybrid
import ContactProofs.PaperA.HybridWindow

/-! # Points beside an almost regular cross-polytope

`p i b` is a point near the vertex `vertex (i,b)`. A further point is described by its scaled
coordinates `W`, with `1 + 2 a` the sum of their squares. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- Sign of an end of an axis. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

@[simp] theorem sgn_true : sgn true = 1 := rfl
@[simp] theorem sgn_false : sgn false = -1 := rfl

theorem dist_vertex_site (W : Fin d → ℝ) (i : Fin d) (b : Bool) :
    dist (site W) (vertex (i,b)) ^ 2 = ((∑ j, W j ^ 2) + 1) / 2 - sgn b * W i := by
  cases b
  · unfold vertex
    rw [sgn_false]
    rw [show (if (i,false).2 = true then axis (i,true).1 else -axis (i,true).1) = -axis i from rfl, (site_axis W i).2]; ring
  · unfold vertex
    rw [sgn_true]
    rw [show (if (i,true).2 = true then axis (i,true).1 else -axis (i,true).1) = axis i from rfl, (site_axis W i).1]; ring

theorem vertex_norm (i : Fin d) (b : Bool) : ‖vertex (i,b)‖ ≤ 71/100 := by
  have h : ‖vertex (i,b)‖ ^ 2 = 1/2 := by
    cases b <;> simp [vertex, axis_norm]
  nlinarith [norm_nonneg (vertex (i,b))]

/-- The estimates for one added point. -/
structure Beside (W : Fin d → ℝ) (a β : ℝ) (S : Fin d → Bool → Prop) : Prop where
  eq : ∑ i, W i ^ 2 = 1 + 2*a
  le : ∀ i, |W i| ≤ a + β
  ge : ∀ i b, S i b → a - β ≤ sgn b * W i

theorem beside {η δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1/100) (hη0 : 0 ≤ η) (hη : η ≤ 1/100)
    {p : Fin d → Bool → E d} (hp : ∀ i b, dist (p i b) (vertex (i,b)) ≤ η)
    (W : Fin d → ℝ) (hs : ∀ i b, 1 ≤ dist (site W) (p i b))
    (hc : ∃ i b, dist (site W) (p i b) ^ 2 ≤ 1 + δ) :
    Beside W (((∑ i, W i ^ 2) - 1)/2) (5*η + δ) (fun i b => dist (site W) (p i b) ^ 2 ≤ 1 + δ) := by
  have hw : ‖site W‖ ≤ 177/100 := by
    obtain ⟨i,b,h⟩ := hc
    have h2 : dist (site W) (p i b) ≤ 101/100 := by
      nlinarith [dist_nonneg (x := site W) (y := p i b)]
    have h3 := hp i b
    have h4 := vertex_norm i b
    have h5 : ‖site W‖ ≤ dist (site W) (p i b) + dist (p i b) (vertex (i,b)) + ‖vertex (i,b)‖ := by
      rw [← dist_zero_right, ← dist_zero_right]
      exact (dist_triangle4 _ _ _ _)
    linarith
  have key : ∀ i b, |dist (site W) (p i b) ^ 2 - dist (site W) (vertex (i,b)) ^ 2| ≤ 5*η := by
    intro i b
    set u := dist (site W) (p i b)
    set v := dist (site W) (vertex (i,b))
    have hv : v ≤ 249/100 + 1/100 := by
      have h5 : v ≤ ‖site W‖ + ‖vertex (i,b)‖ := by
        simp only [v]
        rw [dist_eq_norm]
        exact norm_sub_le _ _
      linarith [vertex_norm i b]
    have h1 : u ≤ v + η := by
      have := dist_triangle (site W) (vertex (i,b)) (p i b)
      rw [dist_comm (vertex (i,b))] at this
      linarith [hp i b]
    have h2 : v ≤ u + η := by
      have := dist_triangle (site W) (p i b) (vertex (i,b))
      linarith [hp i b]
    have hu0 : 0 ≤ u := dist_nonneg
    have hv0 : 0 ≤ v := dist_nonneg
    have hv3 : v ≤ 2489/1000 := by
      have h5 : v ≤ ‖site W‖ + ‖vertex (i,b)‖ := by
        simp only [v]
        rw [dist_eq_norm]
        exact norm_sub_le _ _
      linarith [vertex_norm i b]
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨by ring,?_,?_⟩
  · have h3 : ∀ i b, sgn b * W i ≤ ((∑ i, W i ^ 2) - 1)/2 + (5*η + δ) := by
      intro i b
      have h4 := (abs_le.mp (key i b)).2
      have h5 : 1 ≤ dist (site W) (p i b) ^ 2 := one_le_pow₀ (hs i b)
      rw [dist_vertex_site] at h4
      linarith
    intro i
    have h4 := h3 i true
    have h5 := h3 i false
    rw [sgn_true] at h4
    rw [sgn_false] at h5
    rw [abs_le]
    constructor <;> linarith
  · intro i b h
    have h4 := (abs_le.mp (key i b)).1
    rw [dist_vertex_site] at h4
    linarith

namespace Beside

variable {W : Fin d → ℝ} {a β s : ℝ} {S : Fin d → Bool → Prop}

theorem low (h : Beside W a β S) (hs : 0 < s) (hd : s * s = d) (h0 : 0 ≤ β)
    (hβ : s * β ≤ 1/100) (h1 : 1 ≤ s) : 1 ≤ 2 * s * a := by
  have hn : ∀ i, W i ^ 2 ≤ (a+β)^2 := fun i => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h.le i) 2
  have h2 : ∑ i, W i ^ 2 ≤ d * (a+β)^2 :=
    (sum_le_sum fun i _ => hn i).trans (by simp)
  rw [h.eq, ← hd] at h2
  have hβ1 : β ≤ 1/100 := by nlinarith
  by_contra! h3
  by_cases h4 : 0 ≤ a + β
  · have h5 : s * (a+β) ≤ 51/100 := by linarith
    have h6 : 0 ≤ s * (a+β) := by positivity
    nlinarith
  · have hd0 : d ≠ 0 := fun he => by
      rw [he] at hd
      norm_num at hd
      linarith
    exact h4 ((abs_nonneg _).trans (h.le ⟨0,Nat.pos_of_ne_zero hd0⟩))

/-- A point is short to at most one end of an axis. -/
theorem one_end (h : Beside W a β S) (hs : 0 < s) (hd : s * s = d) (h0 : 0 ≤ β)
    (hβ : s * β ≤ 1/100) (h1 : 1 ≤ s) (i : Fin d) (h2 : S i true) (h3 : S i false) : False := by
  have h4 := h.low hs hd h0 hβ h1
  have h5 := h.ge i true h2
  have h6 := h.ge i false h3
  rw [sgn_true] at h5
  rw [sgn_false] at h6
  have h7 : a ≤ β := by linarith
  nlinarith

theorem unit_le_one (hd : 3 ≤ d) : capUnit d ≤ 1 := by
  have h1 : 2 ≤ capRoot d := by
    have h2 : (3:ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [root_sq d, root_gt_one (show 1 ≤ d by omega)]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- Short to one end of every axis: the coordinates are almost those of a cap. -/
theorem cap_near (h : Beside W a β S) (hd3 : 3 ≤ d) (h0 : 0 ≤ β) (hβa : β ≤ a)
    (σ : Fin d → Bool) (hσ : ∀ i, S i (σ i)) :
    |a - capUnit d| ≤ 3*β ∧ ∀ i, |sgn (σ i) * W i - capUnit d| ≤ 4*β := by
  have hd1 : 1 ≤ d := by omega
  have hq := unit_equation hd1
  have hc := unit_pos hd1
  have hc1 := unit_le_one hd3
  set c := capUnit d
  have hsq : ∀ i, (sgn (σ i) * W i)^2 = W i ^ 2 := fun i => by
    cases σ i <;> simp
  have hle : ∀ i, sgn (σ i) * W i ≤ a + β := fun i => by
    refine (le_abs_self _).trans ?_
    have : |sgn (σ i) * W i| = |W i| := by cases σ i <;> simp
    rw [this]
    exact h.le i
  have h1 : (d:ℝ) * (a-β)^2 ≤ 1 + 2*a := by
    rw [← h.eq]
    calc _ = ∑ _i : Fin d, (a-β)^2 := by simp
      _ ≤ _ := sum_le_sum fun i _ => by
        rw [← hsq]
        exact pow_le_pow_left₀ (by linarith) (h.ge i _ (hσ i)) 2
  have h2 : 1 + 2*a ≤ (d:ℝ) * (a+β)^2 := by
    rw [← h.eq]
    calc _ ≤ ∑ _i : Fin d, (a+β)^2 := sum_le_sum fun i _ => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h.le i) 2
      _ = _ := by simp
  have hdc : 1 ≤ (d:ℝ)*c - 2 := by
    by_contra! hx
    nlinarith
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd1
  have h3 : a ≤ c + 3*β := by
    by_contra! hx
    have h4 : 1 ≤ (d:ℝ)*(a-β+c) - 2 := by nlinarith [mul_nonneg hd0.le (sub_nonneg.mpr hβa)]
    have h5 : (a-β-c)*((d:ℝ)*(a-β+c) - 2) ≤ 2*β := by nlinarith
    nlinarith
  have h4 : c - 3*β ≤ a := by
    by_contra! hx
    have h4 : 1 ≤ (d:ℝ)*(a+β+c) - 2 := by nlinarith [mul_nonneg hd0.le (show 0 ≤ a+β by linarith)]
    have h5 : (c-(a+β))*((d:ℝ)*(a+β+c) - 2) ≤ 2*β := by nlinarith
    nlinarith
  refine ⟨abs_le.mpr ⟨by linarith,by linarith⟩,fun i => abs_le.mpr ⟨?_,?_⟩⟩
  · linarith [h.ge i _ (hσ i)]
  · linarith [hle i]

end Beside

#print axioms beside
#print axioms Beside.cap_near

end ContactProofs.PaperA
