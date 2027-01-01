/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The arithmetic of the cap threshold in equation `eq:cap` -/

noncomputable section
namespace ContactProofs.PaperA

def capRoot (d : ℕ) : ℝ := Real.sqrt ((d : ℝ) + 1)
def capUnit (d : ℕ) : ℝ := (capRoot d - 1)⁻¹
def threshold (d : ℕ) : ℝ := (capRoot d - 1) ^ 2 / 2

variable {d : ℕ}

theorem root_sq (d : ℕ) : capRoot d ^ 2 = (d : ℝ) + 1 :=
  Real.sq_sqrt (by positivity)

theorem root_gt_one (hd : 1 ≤ d) : 1 < capRoot d := by
  have hn : 0 ≤ capRoot d := Real.sqrt_nonneg _
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [root_sq d]

theorem unit_pos (hd : 1 ≤ d) : 0 < capUnit d :=
  inv_pos.mpr (sub_pos.mpr (root_gt_one hd))

theorem unit_mul (hd : 1 ≤ d) : capUnit d * (capRoot d - 1) = 1 :=
  inv_mul_cancel₀ (sub_pos.mpr (root_gt_one hd)).ne'

theorem unit_equation (hd : 1 ≤ d) :
    (d : ℝ) * capUnit d ^ 2 = 1 + 2 * capUnit d := by
  have he : (d : ℝ) = (capRoot d - 1) ^ 2 + 2 * (capRoot d - 1) := by
    nlinarith [root_sq d]
  calc
    _ = (capUnit d * (capRoot d - 1)) ^ 2 +
        2 * capUnit d * (capUnit d * (capRoot d - 1)) := by
      conv_lhs => lhs; rw [he]
      ring
    _ = _ := by rw [unit_mul hd]; ring

theorem threshold_pos (hd : 1 ≤ d) : 0 < threshold d := by
  have h := sub_pos.mpr (root_gt_one hd)
  unfold threshold
  positivity

theorem threshold_eq (d : ℕ) : threshold d = ((d : ℝ) + 2) / 2 - capRoot d := by
  unfold threshold
  nlinarith [root_sq d]

theorem threshold_lt_half (hd : 1 ≤ d) : 2 * threshold d < d := by
  rw [threshold_eq]
  linarith [root_gt_one hd]

theorem threshold_gt_one (hd : 5 ≤ d) : 1 < threshold d := by
  have h : (5 : ℝ) ≤ d := by exact_mod_cast hd
  have hh : capRoot d < (d : ℝ) / 2 := by
    nlinarith [root_sq d, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (d : ℝ) + 1 by positivity)]
  rw [threshold_eq]
  linarith

theorem threshold_mul (hd : 1 ≤ d) : 2 * capUnit d ^ 2 * threshold d = 1 := by
  unfold threshold
  calc
    _ = (capUnit d * (capRoot d - 1)) ^ 2 := by ring
    _ = 1 := by rw [unit_mul hd, one_pow]

theorem root_odd (m : ℕ) : capRoot (4 * m * (m + 1)) = 2 * (m : ℝ) + 1 := by
  have h : ((4 * m * (m + 1) : ℕ) : ℝ) + 1 = (2 * (m : ℝ) + 1) ^ 2 := by
    push_cast
    ring
  unfold capRoot
  rw [h, Real.sqrt_sq (by positivity)]

theorem threshold_odd (m : ℕ) :
    threshold (4 * m * (m + 1)) = ((2 * m ^ 2 : ℕ) : ℝ) := by
  rw [threshold, root_odd]
  push_cast
  ring

/-- If `M_d` is integral, twice the square root is an even integer,
and the square root itself must be odd. -/
theorem oddSquare_of_threshold (hd : 1 ≤ d) {n : ℕ} (hn : threshold d = n) :
    Values.OddSquare d := by
  let k := d + 2 - 2 * n
  have hn' : 2 * n ≤ d + 2 := by
    have h : 2 * (n : ℝ) ≤ d + 2 := by linarith [threshold_lt_half hd]
    exact_mod_cast h
  have he : (k : ℝ) = 2 * capRoot d := by
    rw [show (k : ℝ) = ((d + 2 : ℕ) : ℝ) - ((2 * n : ℕ) : ℝ) from Nat.cast_sub hn']
    push_cast
    linarith [threshold_eq d]
  have hk : k ^ 2 = 4 * (d + 1) := by
    have h : (k : ℝ) ^ 2 = 4 * ((d : ℝ) + 1) := by rw [he]; nlinarith [root_sq d]
    exact_mod_cast h
  have hk2 : k = 2 * (k / 2) := by
    by_contra hne
    have hodd : k = 2 * (k / 2) + 1 := by omega
    have heq : 4 * ((k / 2) ^ 2 + k / 2) + 1 = 4 * (d + 1) := by
      rw [← hk]
      conv_rhs => rw [hodd]
      ring
    omega
  let r := k / 2
  have hsq : r ^ 2 = d + 1 := by
    have h : 4 * r ^ 2 = 4 * (d + 1) := by
      rw [← hk]
      conv_rhs => rw [hk2]
      dsimp only [r]
      ring
    omega
  have hr : r = 2 * (r / 2) + 1 := by
    by_contra hne
    have h2 : r = 2 * (r / 2) := by omega
    have heq : 4 * (r / 2) ^ 2 = d + 1 := by
      rw [← hsq]
      conv_rhs => rw [h2]
      ring
    omega
  have hd' : d = 4 * (r / 2) * (r / 2 + 1) := by
    have h : (2 * (r / 2) + 1) ^ 2 = d + 1 := by rw [← hr, hsq]
    nlinarith
  refine ⟨r / 2, ?_, hd'⟩
  by_contra h
  have hz : r / 2 = 0 := by omega
  rw [hz] at hd'
  simp at hd'
  omega

theorem threshold_integral (hd : 1 ≤ d) :
    (∃ n : ℕ, threshold d = n) ↔ Values.OddSquare d := by
  constructor
  · rintro ⟨n, hn⟩
    exact oddSquare_of_threshold hd hn
  · rintro ⟨m, _, rfl⟩
    exact ⟨_, threshold_odd m⟩

/-- The interval for the number of minus signs in the hybrid construction. -/
theorem threshold_floor (hd : 5 ≤ d) (h : ¬ Values.OddSquare d) :
    1 ≤ ⌊threshold d⌋₊ ∧ 2 * ⌊threshold d⌋₊ < d ∧
    threshold d - 1 < (⌊threshold d⌋₊ : ℝ) ∧ (⌊threshold d⌋₊ : ℝ) < threshold d := by
  have hd1 : 1 ≤ d := by omega
  have hlo := Nat.floor_le (threshold_pos hd1).le
  have hhi := Nat.lt_floor_add_one (threshold d)
  have hl : (⌊threshold d⌋₊ : ℝ) < threshold d :=
    lt_of_le_of_ne hlo fun he => h (oddSquare_of_threshold hd1 he.symm)
  have ha : 0 < (⌊threshold d⌋₊ : ℝ) := by linarith [threshold_gt_one hd]
  have hb : 2 * (⌊threshold d⌋₊ : ℝ) < d := by linarith [threshold_lt_half hd1]
  refine ⟨?_, by exact_mod_cast hb, by linarith, hl⟩
  have : 0 < ⌊threshold d⌋₊ := by exact_mod_cast ha
  omega

#print axioms threshold_integral
#print axioms threshold_floor

end ContactProofs.PaperA
