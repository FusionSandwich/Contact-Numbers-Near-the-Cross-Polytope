/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.HybridParameters
import ContactProofs.PaperA.Caps

/-! # Hybrid coordinates and incidences with the core and caps -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- Ordinary coordinates are positive and the exceptional coordinate is at `e`. -/
def hybridVector (e : Fin d) (k : ℕ) (i : Fin d) : ℝ :=
  if i = e then hybridU d k else hybridT d k

def hybrid (e : Fin d) (k : ℕ) : E d := site (hybridVector e k)

theorem hybrid_norm (hd : 2 ≤ d) (e : Fin d) (k : ℕ) :
    (∑ i, hybridVector e k i ^ 2) = 1 + 2 * hybridT d k := by
  calc
    _ = ∑ i : Fin d, (hybridT d k ^ 2 +
        (if i = e then hybridU d k ^ 2 - hybridT d k ^ 2 else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases h : i = e <;> simp [hybridVector, h] <;> ring
    _ = _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
        Fintype.sum_ite_eq']
      linarith [hybrid_equation hd k]

/-- The dot product in the hybrid contact calculation, with a positive cap
coordinate at the exceptional position. -/
theorem hybrid_cap_dot (hd : 1 ≤ d) (e : Fin d) (s : Finset (Fin d)) (he : e ∉ s) :
    (∑ i, hybridVector e s.card i * capVector s i) = hybridT d s.card + capUnit d := by
  let a := hybridT d s.card
  let u := hybridU d s.card
  let c := capUnit d
  calc
    _ = ∑ i : Fin d, (a * c + (if i = e then (u - a) * c else 0) -
                        (if i ∈ s then 2 * a * c else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = e
      · subst i
        simp [hybridVector, capVector, he, a, u, c]
        <;> ring
      · by_cases hs : i ∈ s <;> simp [hybridVector, capVector, hs, hi, a, c] <;> ring
    _ = c * (u + ((d : ℝ) - 1 - 2 * s.card) * a) := by
      rw [sum_sub_distrib, sum_add_distrib, Fintype.sum_ite_eq',
        Finset.sum_ite_mem_eq s (fun _ => 2 * a * c), sum_const, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      ring
    _ = _ := hybrid_dot hd _

/-- Equation `eq:hybrid`. All caps with the indicated sign count and
positive exceptional coordinate touch this point. -/
theorem hybrid_contact (hd : 2 ≤ d) (e : Fin d) (s : Finset (Fin d)) (he : e ∉ s) :
    dist (hybrid e s.card) (cap s) = 1 := by
  have hd1 : 1 ≤ d := by omega
  rw [contact_sq, hybrid, cap, site_distance, hybrid_norm hd, cap_norm hd1,
    hybrid_cap_dot hd1 e s he]
  ring

theorem hybrid_axis (hd : 2 ≤ d) (e : Fin d) (k : ℕ) (i : Fin d) :
    dist (hybrid e k) (axis i) ^ 2 = 1 + hybridT d k - hybridVector e k i ∧
    dist (hybrid e k) (-axis i) ^ 2 = 1 + hybridT d k + hybridVector e k i := by
  have h := site_axis (hybridVector e k) i
  rw [hybrid_norm hd] at h
  unfold hybrid
  rw [h.1, h.2]
  constructor <;> ring

variable {k : ℕ}

theorem hybrid_incidence (hd : 2 ≤ d)
    (hk : threshold d - 1 < k ∧ (k : ℝ) < threshold d) (e i : Fin d) :
    1 ≤ dist (hybrid e k) (axis i) ∧ 1 < dist (hybrid e k) (-axis i) ∧
    (dist (hybrid e k) (axis i) = 1 ↔ i ≠ e) := by
  obtain ⟨ht, hu⟩ := hybrid_interior hd hk
  obtain ⟨hl, hh⟩ := abs_lt.mp hu
  obtain ⟨hp, hn⟩ := hybrid_axis hd e k i
  have h1 : 1 ≤ dist (hybrid e k) (axis i) ^ 2 := by
    rw [hp, hybridVector]
    split <;> linarith
  have h2 : 1 < dist (hybrid e k) (-axis i) ^ 2 := by
    rw [hn, hybridVector]
    split <;> linarith
  refine ⟨(sep_sq _ _).mpr h1, ?_, ?_⟩
  · nlinarith [dist_nonneg (x := hybrid e k) (y := -axis i)]
  · rw [contact_sq, hp, hybridVector]
    by_cases he : i = e
    · rw [ite_eq_left he]
      exact iff_of_false (by linarith) (not_not.mpr he)
    · rw [ite_eq_right he]
      exact iff_of_true (by ring) he

theorem hybrid_separated (hd : 2 ≤ d)
    (hk : threshold d - 1 < k ∧ (k : ℝ) < threshold d) (e : Fin d) :
    ∀ y ∈ cross d, 1 ≤ dist (hybrid e k) y := by
  intro y hy
  obtain ⟨i, rfl | rfl⟩ := mem_cross.mp hy
  · exact (hybrid_incidence hd hk e i).1
  · exact (hybrid_incidence hd hk e i).2.1.le

#print axioms hybrid_contact
#print axioms hybrid_incidence
#print axioms hybrid_separated

end ContactProofs.PaperA
