/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Threshold

/-! # The two parameters of a hybrid in scaled coordinates -/

noncomputable section
namespace ContactProofs.PaperA

def delta (d k : ℕ) : ℝ := (d : ℝ) + 1 - capRoot d - 2 * k
def hybridDen (d k : ℕ) : ℝ := (d : ℝ) - 1 + (1 - delta d k) ^ 2
def hybridT (d k : ℕ) : ℝ := 2 * delta d k / hybridDen d k
def hybridU (d k : ℕ) : ℝ := 1 + (1 - delta d k) * hybridT d k

variable {d k : ℕ}

theorem den_pos (hd : 2 ≤ d) (k : ℕ) : 0 < hybridDen d k := by
  have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
  unfold hybridDen
  linarith [sq_nonneg (1 - delta d k)]

lemma t_mul_den (hd : 2 ≤ d) (k : ℕ) :
    hybridT d k * hybridDen d k = 2 * delta d k :=
  div_mul_cancel₀ _ (den_pos hd k).ne'

/-- Equation `eq:hybrid-sol`, exceptional coordinate. -/
theorem u_mul_den (hd : 2 ≤ d) (k : ℕ) :
    hybridU d k * hybridDen d k = (d : ℝ) - delta d k ^ 2 := by
  rw [hybridU, add_mul, one_mul, mul_assoc, t_mul_den hd, hybridDen]
  ring

/-- The first equation of `eq:hybrid`. -/
theorem hybrid_equation (hd : 2 ≤ d) (k : ℕ) :
    ((d : ℝ) - 1) * hybridT d k ^ 2 + hybridU d k ^ 2 = 1 + 2 * hybridT d k := by
  have he := t_mul_den hd k
  unfold hybridDen at he
  rw [hybridU]
  linear_combination hybridT d k * he

theorem hybrid_dot (hd : 1 ≤ d) (k : ℕ) :
    capUnit d * (hybridU d k + ((d : ℝ) - 1 - 2 * k) * hybridT d k) =
      hybridT d k + capUnit d := by
  have h : (d : ℝ) - 2 * k - delta d k = capRoot d - 1 := by
    unfold delta
    ring
  calc
    _ = capUnit d + capUnit d * ((d : ℝ) - 2 * k - delta d k) * hybridT d k := by
      rw [hybridU]
      ring
    _ = _ := by rw [h, unit_mul hd]; ring

/-- The strict interval for the sign count, in the two equivalent forms
used in the completion and the three-point construction. -/
theorem delta_window (d k : ℕ) :
    (capRoot d - 1 < delta d k ∧ delta d k < capRoot d + 1) ↔
    (threshold d - 1 < k ∧ (k : ℝ) < threshold d) := by
  rw [threshold_eq, delta]
  constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

/-- Equation `eq:hybrid-sol` lies strictly inside the exceptional pair of faces. -/
theorem hybrid_interior (hd : 2 ≤ d)
    (hk : threshold d - 1 < k ∧ (k : ℝ) < threshold d) :
    0 < hybridT d k ∧ |hybridU d k| < hybridT d k := by
  obtain ⟨hl, hr⟩ := (delta_window d k).mpr hk
  have hroot := root_gt_one (d := d) (by omega)
  have hL : 0 < delta d k := by linarith
  have hp := den_pos hd k
  have ht : 0 < hybridT d k := div_pos (by linarith : 0 < 2 * delta d k) hp
  have hi : (d : ℝ) - delta d k ^ 2 < 2 * delta d k := by
    have h := mul_pos (show 0 < delta d k + 1 - capRoot d by linarith)
      (show 0 < delta d k + 1 + capRoot d by linarith)
    nlinarith [root_sq d]
  have lo : -(2 * delta d k) < (d : ℝ) - delta d k ^ 2 := by
    have h := mul_pos (show 0 < capRoot d - (delta d k - 1) by linarith)
      (show 0 < capRoot d + (delta d k - 1) by linarith)
    nlinarith [root_sq d]
  refine ⟨ht, abs_lt.mpr ⟨?_, ?_⟩⟩
  · by_contra! h
    have h' := mul_le_mul_of_nonneg_right h hp.le
    rw [neg_mul, t_mul_den hd, u_mul_den hd] at h'
    exact lo.not_ge h'
  · by_contra! h
    have h' := mul_le_mul_of_nonneg_right h hp.le
    rw [u_mul_den hd, t_mul_den hd] at h'
    exact hi.not_ge h'

/-- Uniqueness of the positive solution of the two hybrid equations. -/
theorem hybrid_unique (hd : 2 ≤ d) {a u : ℝ} (ha : 0 < a)
    (hn : ((d : ℝ) - 1) * a ^ 2 + u ^ 2 = 1 + 2 * a)
    (hu : u = 1 + (1 - delta d k) * a) :
    a = hybridT d k ∧ u = hybridU d k := by
  rw [hu] at hn
  have he : a * (a * hybridDen d k - 2 * delta d k) = 0 := by
    unfold hybridDen
    linear_combination hn
  have he' := sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha.ne')
  have ht : a = hybridT d k := (eq_div_iff (den_pos hd k).ne').mpr he'
  exact ⟨ht, by rw [hu, ht, hybridU]⟩

#print axioms hybrid_interior
#print axioms hybrid_unique

end ContactProofs.PaperA
