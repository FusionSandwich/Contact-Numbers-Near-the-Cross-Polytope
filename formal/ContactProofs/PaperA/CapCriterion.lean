/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CapBounds

/-! # Equation `eq:cap` and its equality case -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- The bound on each coordinate in scaled units. -/
def height (v : Fin d → ℝ) : ℝ := ((∑ i, v i ^ 2) - 1) / 2

theorem site_separated_iff (v : Fin d → ℝ) :
    (∀ y ∈ cross d, 1 ≤ dist (site v) y) ↔ ∀ i, |v i| ≤ height v := by
  constructor
  · intro h i
    have hp := (sep_sq _ _).mp (h (axis i) (mem_cross.mpr ⟨i, Or.inl rfl⟩))
    have hn := (sep_sq _ _).mp (h (-axis i) (mem_cross.mpr ⟨i, Or.inr rfl⟩))
    rw [(site_axis v i).1] at hp
    rw [(site_axis v i).2] at hn
    unfold height
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro h y hy
    rw [sep_sq]
    obtain ⟨i, rfl | rfl⟩ := mem_cross.mp hy
    · have hu := (abs_le.mp (h i)).2
      unfold height at hu
      rw [(site_axis v i).1]
      linarith
    · have hl := (abs_le.mp (h i)).1
      unfold height at hl
      rw [(site_axis v i).2]
      linarith

theorem height_pos (hd : 1 ≤ d) {v : Fin d → ℝ}
    (hv : ∀ i, |v i| ≤ height v) : 0 < height v := by
  by_contra! hn
  have hz (i : Fin d) : v i = 0 :=
    abs_eq_zero.mp (le_antisymm ((hv i).trans hn) (abs_nonneg _))
  have h := hv ⟨0, hd⟩
  norm_num [height, hz] at h

theorem site_positive_contact (v : Fin d → ℝ) (i : Fin d) :
    dist (site v) (axis i) = 1 ↔ v i = height v := by
  rw [contact_sq, (site_axis v i).1, height]
  constructor <;> intro h <;> linarith

theorem site_negative_contact (v : Fin d → ℝ) (i : Fin d) :
    dist (site v) (-axis i) = 1 ↔ v i = -height v := by
  rw [contact_sq, (site_axis v i).2, height]
  constructor <;> intro h <;> linarith

/-- Precisely the saturated coordinates contribute one contact. -/
theorem degree_site (hd : 1 ≤ d) {v : Fin d → ℝ} (hv : ∀ i, |v i| ≤ height v) :
    degree (cross d) (site v) = (univ.filter fun i => |v i| = height v).card := by
  have hp := height_pos hd hv
  rw [degree_cross]
  calc
    _ = ∑ i : Fin d, if |v i| = height v then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases h : 0 ≤ v i
      · have hn : v i ≠ -height v := by linarith
        simp [site_positive_contact, site_negative_contact, abs_of_nonneg h, hn]
      · have hn : v i ≠ height v := by linarith
        have he : |v i| = height v ↔ v i = -height v := by
          rw [abs_of_neg (lt_of_not_ge h)]
          constructor <;> intro hh <;> linarith
        simp [site_positive_contact, site_negative_contact, he, hn]
    _ = _ := by simp

theorem unit_unique (hd : 1 ≤ d) {a : ℝ} (ha : 0 < a)
    (he : (d : ℝ) * a ^ 2 = 1 + 2 * a) : a = capUnit d := by
  have hc := unit_equation hd
  have hp := unit_pos hd
  have hh : ((d : ℝ) * a * capUnit d + 1) * (a - capUnit d) = 0 := by
    linear_combination capUnit d * he - a * hc
  have hn : 0 < (d : ℝ) * a * capUnit d + 1 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hn.ne')

theorem cap_of_saturated (hd : 1 ≤ d) {v : Fin d → ℝ}
    (h : ∀ i, |v i| = height v) : ∃ s, site v = cap s := by
  have hp := height_pos hd (v := v) fun i => (h i).le
  have hs : (∑ i, v i ^ 2) = (d : ℝ) * height v ^ 2 := by
    calc
      _ = ∑ _i : Fin d, height v ^ 2 := by
        apply sum_congr rfl
        intro i _
        rw [← h i, sq_abs]
      _ = _ := by simp
  have hu : height v = capUnit d := by
    apply unit_unique hd hp
    rw [← hs, height]
    ring
  refine ⟨univ.filter (fun i => v i = -capUnit d), ?_⟩
  unfold cap
  apply congrArg site
  funext i
  have he := (h i).trans hu
  rw [capVector]
  by_cases hn : v i = -capUnit d
  · simp [hn]
  · have hi : 0 ≤ v i := by
      by_contra! hi
      rw [abs_of_neg hi] at he
      exact hn (by linarith)
    rw [abs_of_nonneg hi] at he
    simp only [mem_filter, mem_univ, true_and, ite_eq_right hn]
    exact he

/-- Theorem `th:values`, local bound at the core and characterization of equality. -/
theorem cross_bound (hd : 1 ≤ d) {x : E d} (hx : ∀ y ∈ cross d, 1 ≤ dist x y) :
    degree (cross d) x ≤ d ∧ (degree (cross d) x = d ↔ ∃ s, x = cap s) := by
  obtain ⟨v, rfl⟩ := site_surjective x
  have hdeg := degree_site hd ((site_separated_iff v).mp hx)
  constructor
  · rw [hdeg]
    simpa using card_filter_le (univ : Finset (Fin d)) (fun i => |v i| = height v)
  · constructor
    · intro h
      apply cap_of_saturated hd
      have ht : (univ.filter fun i => |v i| = height v).card =
          (univ : Finset (Fin d)).card := by rw [← hdeg, h]; simp
      exact fun i => card_filter_eq_iff.mp ht i (mem_univ i)
    · rintro ⟨s, he⟩
      rw [he, cap_degree hd]

#print axioms site_separated_iff
#print axioms cross_bound

end ContactProofs.PaperA
