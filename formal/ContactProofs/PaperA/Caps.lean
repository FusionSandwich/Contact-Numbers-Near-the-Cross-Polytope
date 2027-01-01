/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Threshold
import ContactProofs.PaperA.Scaled

/-! # Cap coordinates and Hamming distance -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- A word is encoded by the set of positions with a minus sign. -/
def capVector (s : Finset (Fin d)) (i : Fin d) : ℝ :=
  if i ∈ s then -capUnit d else capUnit d

def cap (s : Finset (Fin d)) : E d := site (capVector s)

theorem cap_apply (s : Finset (Fin d)) (i : Fin d) :
    cap s i = (if i ∈ s then (-1 : ℝ) else 1) / (Real.sqrt 2 * (capRoot d - 1)) := by
  rw [cap, site_apply, capVector, capUnit]
  split <;> simp [div_eq_mul_inv, mul_comm]

theorem cap_norm (hd : 1 ≤ d) (s : Finset (Fin d)) :
    (∑ i, capVector s i ^ 2) = 1 + 2 * capUnit d := by
  calc
    _ = ∑ _i : Fin d, capUnit d ^ 2 := by
      apply sum_congr rfl
      intro i _
      unfold capVector
      split <;> ring
    _ = _ := by simpa using unit_equation hd

/-- Distances to the two ends of each axis. -/
theorem cap_axis (hd : 1 ≤ d) (s : Finset (Fin d)) (i : Fin d) :
    dist (cap s) (axis i) ^ 2 = (if i ∈ s then 1 + 2 * capUnit d else 1) ∧
    dist (cap s) (-axis i) ^ 2 = (if i ∈ s then 1 else 1 + 2 * capUnit d) := by
  have h := site_axis (capVector s) i
  rw [cap_norm hd] at h
  unfold cap
  rw [h.1, h.2, capVector]
  by_cases hi : i ∈ s <;> simp only [hi, ite_true, ite_false, not_false_eq_true] <;>
    constructor <;> ring

theorem cap_separated (hd : 1 ≤ d) (s : Finset (Fin d)) :
    ∀ y ∈ cross d, 1 ≤ dist (cap s) y := by
  intro y hy
  obtain ⟨i, rfl | rfl⟩ := mem_cross.mp hy
  · rw [sep_sq, (cap_axis hd s i).1]
    split <;> linarith [unit_pos hd]
  · rw [sep_sq, (cap_axis hd s i).2]
    split <;> linarith [unit_pos hd]

def hamming (s t : Finset (Fin d)) : ℕ := ((s \ t) ∪ (t \ s)).card

theorem hamming_disjoint {s t : Finset (Fin d)} (h : Disjoint s t) :
    hamming s t = s.card + t.card := by
  rw [hamming, sdiff_eq_self_of_disjoint h, sdiff_eq_self_of_disjoint h.symm,
    card_union_of_disjoint h]

theorem cap_differences (s t : Finset (Fin d)) :
    (∑ i, (capVector s i - capVector t i) ^ 2) =
      (hamming s t : ℝ) * (2 * capUnit d) ^ 2 := by
  let D := (s \ t) ∪ (t \ s)
  calc
    _ = ∑ i : Fin d, if i ∈ D then (2 * capUnit d) ^ 2 else 0 := by
      apply sum_congr rfl
      intro i _
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
        simp [D, capVector, hs, ht] <;> ring
    _ = _ := by
      rw [← sum_filter]
      have hD : univ.filter (fun i => i ∈ D) = D := by ext; simp
      rw [hD, sum_const, nsmul_eq_mul]
      rfl

/-- The cap distance formula of the introduction. -/
theorem cap_distance (hd : 1 ≤ d) (s t : Finset (Fin d)) :
    dist (cap s) (cap t) ^ 2 = (hamming s t : ℝ) / threshold d := by
  unfold cap
  rw [site_dist_sq, cap_differences, eq_div_iff (threshold_pos hd).ne']
  calc
    _ = (hamming s t : ℝ) * (2 * capUnit d ^ 2 * threshold d) := by ring
    _ = _ := by rw [threshold_mul hd, mul_one]

theorem cap_sep_iff (hd : 1 ≤ d) (s t : Finset (Fin d)) :
    1 ≤ dist (cap s) (cap t) ↔ threshold d ≤ hamming s t := by
  rw [sep_sq, cap_distance hd, le_div_iff₀ (threshold_pos hd), one_mul]

theorem cap_contact_iff (hd : 1 ≤ d) (s t : Finset (Fin d)) :
    dist (cap s) (cap t) = 1 ↔ threshold d = hamming s t := by
  rw [contact_sq, cap_distance hd, div_eq_iff (threshold_pos hd).ne', one_mul, eq_comm]

theorem no_cap_contact (hd : 1 ≤ d) (hn : ¬ Values.OddSquare d)
    (s t : Finset (Fin d)) : dist (cap s) (cap t) ≠ 1 :=
  fun he => hn (oddSquare_of_threshold hd ((cap_contact_iff hd s t).mp he))

#print axioms cap_distance
#print axioms cap_contact_iff

end ContactProofs.PaperA
