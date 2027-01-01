/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.NearCore

/-! # Two added points beside an almost regular cross-polytope -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- The threshold keeps a distance from the integers. -/
theorem threshold_gap (hd : 1 ≤ d) (h : ℕ) (hn : (h:ℝ) ≠ threshold d) :
    1 ≤ 12 * capRoot d * |(h:ℝ) - threshold d| := by
  have hr := root_gt_one hd
  have hs := root_sq d
  have he := threshold_eq d
  set r := capRoot d
  set M := threshold d
  let K : ℤ := d + 2 - 2*h
  have hK : (h:ℝ) - M = r - (K:ℝ)/2 := by
    simp only [K]
    push_cast
    linarith
  rw [hK]
  rcases le_or_gt (K:ℝ) 0 with h0 | h0
  · rw [abs_of_nonneg (by linarith)]
    nlinarith
  have h1 : (4*(d+1) : ℤ) - K^2 ≠ 0 := by
    intro h1
    have h2 : (4*((d:ℝ)+1)) - (K:ℝ)^2 = 0 := by exact_mod_cast h1
    have h3 : (2*r-K)*(2*r+K) = 0 := by nlinarith
    rcases mul_eq_zero.mp h3 with h4 | h4
    · exact hn (by linarith)
    · linarith
  have h2 : (1:ℝ) ≤ |4*((d:ℝ)+1) - (K:ℝ)^2| := by exact_mod_cast Int.one_le_abs h1
  have h3 : 4*((d:ℝ)+1) - (K:ℝ)^2 = (2*r+K)*(2*(r-K/2)) := by nlinarith
  rw [h3, abs_mul, abs_mul, abs_of_pos (by linarith : 0 < 2*r+K), abs_two] at h2
  rcases le_or_gt (K:ℝ) (4*r) with h4 | h4
  · have := abs_nonneg (r - (K:ℝ)/2)
    nlinarith
  · rw [abs_of_neg (by linarith)]
    nlinarith

/-- Coordinatewise comparison of squared distances. -/
theorem compare_dist {W Z V U : Fin d → ℝ} {ε m : ℝ} (hε : 0 ≤ ε) (hm : 0 ≤ m)
    (hW : ∀ i, |W i - V i| ≤ ε) (hZ : ∀ i, |Z i - U i| ≤ ε) (hV : ∀ i, |V i| ≤ m)
    (hU : ∀ i, |U i| ≤ m) :
    |dist (site W) (site Z) ^ 2 - dist (site V) (site U) ^ 2| ≤ d * (4*m*ε + 2*ε^2) := by
  rw [site_dist_sq, site_dist_sq, ← sub_div, ← sum_sub_distrib, abs_div, abs_two,
    div_le_iff₀ (by norm_num)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i : Fin d, (8*m*ε + 4*ε^2) := sum_le_sum fun i _ => by
        have h1 := abs_le.mp (hW i)
        have h2 := abs_le.mp (hZ i)
        have h3 := abs_le.mp (hV i)
        have h4 := abs_le.mp (hU i)
        set x := W i - V i
        set y := Z i - U i
        have h5 : (W i - Z i)^2 - (V i - U i)^2 = (x-y)*(2*(V i - U i) + (x-y)) := by
          simp only [x,y]; ring
        rw [h5, abs_mul]
        have h6 : |x-y| ≤ 2*ε := abs_le.mpr ⟨by linarith,by linarith⟩
        have h7 : |2*(V i - U i) + (x-y)| ≤ 4*m + 2*ε := abs_le.mpr ⟨by linarith,by linarith⟩
        calc _ ≤ (2*ε)*(4*m+2*ε) := mul_le_mul h6 h7 (abs_nonneg _) (by positivity)
          _ = _ := by ring
    _ = _ := by simp; ring

theorem abs_capVector (hd : 1 ≤ d) (s : Finset (Fin d)) (i : Fin d) :
    |capVector s i| ≤ capUnit d := by
  have := unit_pos hd
  unfold capVector
  split <;> simp [abs_of_pos this]

variable {W Z : Fin d → ℝ} {S T : Finset (Fin d)} {β δ s : ℝ}

private theorem root_le (hd : 3 ≤ d) (hs : 0 < s) (hss : s*s = d) :
    capRoot d ≤ 7/6 * s ∧ capRoot d - 1 ≤ s ∧ 17/10 ≤ s ∧ s * capUnit d ≤ 7/4 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h1 := root_sq d
  have h2 := root_gt_one (show 1 ≤ d by omega)
  have h3 : 17/10 ≤ s := by nlinarith
  have h4 := unit_equation (show 1 ≤ d by omega)
  have h5 := unit_pos (show 1 ≤ d by omega)
  have h6 := Beside.unit_le_one hd
  refine ⟨by nlinarith,by nlinarith,h3,?_⟩
  have h7 : (s*capUnit d)^2 ≤ 3 := by
    calc _ = (d:ℝ)*capUnit d^2 := by rw [← hss]; ring
      _ ≤ _ := by linarith
  nlinarith [mul_pos hs h5]

set_option maxHeartbeats 1000000 in
/-- Two almost caps: the Hamming distance is decided by the squared distance. -/
theorem near_caps (hd : 3 ≤ d) (hs : 0 < s) (hss : s*s = d) (h0 : 0 ≤ β)
    (hβ : d^2*β ≤ 1/100000) (hδ0 : 0 ≤ δ) (hδ : δ ≤ β)
    (hW : ∀ i, |W i - capVector S i| ≤ 4*β) (hZ : ∀ i, |Z i - capVector T i| ≤ 4*β)
    (h1 : 1 ≤ dist (site W) (site Z)) :
    threshold d ≤ hamming S T ∧
    (dist (site W) (site Z) ^ 2 ≤ 1 + δ → threshold d = hamming S T) := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨hr1,hr2,hs1,hc⟩ := root_le hd hs hss
  have hc0 := unit_pos hd1
  have h2 := compare_dist (mul_nonneg (by norm_num) h0) hc0.le hW hZ
    (abs_capVector hd1 S) (abs_capVector hd1 T)
  have h3 : dist (site (capVector S)) (site (capVector T)) ^ 2 = (hamming S T : ℝ) / threshold d :=
    cap_distance hd1 S T
  rw [h3] at h2
  have hM := threshold_pos hd1
  have hM2 := threshold_lt_half hd1
  have hh : (hamming S T : ℝ) = (hamming S T : ℝ) / threshold d * threshold d := by field_simp
  set q := (hamming S T : ℝ) / threshold d
  set M := threshold d
  have h1' : 1 ≤ dist (site W) (site Z) ^ 2 := one_le_pow₀ h1
  have hdβ : (d:ℝ)*β ≤ 1/300000 := by
    have h := mul_le_mul_of_nonneg_right hd' (show 0 ≤ (d:ℝ)*β by positivity)
    nlinarith
  have hββ : β ≤ 1/900000 := by nlinarith
  have h4 : (d:ℝ) * (4*capUnit d*(4*β) + 2*(4*β)^2) ≤ 29*(s*β) := by
    have h5 : (d:ℝ)*capUnit d*β = s*(s*capUnit d)*β := by rw [← hss]; ring
    have h6 : s*(s*capUnit d)*β ≤ s*(7/4)*β := by gcongr
    have h7 : (d:ℝ)*β*β ≤ 1/300000*β := by gcongr
    have h8 : β ≤ s*β := by nlinarith
    nlinarith
  obtain ⟨h5,h6⟩ := abs_le.mp (h2.trans h4)
  -- everything is far below the gap
  have hsmall : 30*(s*β)*M*(12*capRoot d) < 1 := by
    have h7 : 30*(s*β)*M*(12*capRoot d) ≤ 30*(s*β)*(d/2)*(12*(7/6*s)) := by
      have : 0 < capRoot d := by linarith [root_gt_one hd1]
      gcongr
      linarith
    have h8 : 30*(s*β)*(d/2)*(12*(7/6*s)) = 210*(d^2*β) := by
      have : 30*(s*β)*(d/2)*(12*(7/6*s)) = 210*((s*s)*d*β) := by ring
      rw [this, hss]; ring
    linarith
  have hroot : 0 < 12*capRoot d := by linarith [root_gt_one hd1]
  have hsβ : β ≤ s*β := by nlinarith
  have near : ∀ {x : ℝ}, |x| ≤ 30*(s*β)*M → 12*capRoot d*|x| < 1 := fun {x} hx => by
    nlinarith [mul_le_mul_of_nonneg_left hx hroot.le]
  have hsβ0 : 0 ≤ s*β := by positivity
  have hsep : M ≤ hamming S T := by
    by_contra! hx
    have h7 := threshold_gap hd1 (hamming S T) hx.ne
    refine absurd h7 (not_le.mpr (near ?_))
    rw [abs_of_neg (by linarith), hh]
    nlinarith
  refine ⟨hsep,fun hshort => ?_⟩
  by_contra hx
  have h7 := threshold_gap hd1 (hamming S T) (Ne.symm hx)
  refine absurd h7 (not_le.mpr (near ?_))
  rw [abs_of_nonneg (by linarith), hh]
  nlinarith

/-- The dot product of a cap with a vector constant off one axis. -/
theorem cap_dot_general (e : Fin d) (m : Finset (Fin d)) (he : e ∉ m) (a u : ℝ) :
    ∑ i, capVector m i * (if i = e then u else a) =
      capUnit d * (u + ((d:ℝ) - 1 - 2*m.card)*a) := by
  let c := capUnit d
  calc
    _ = ∑ i : Fin d, (a * c + (if i = e then (u - a) * c else 0) -
                        (if i ∈ m then 2 * a * c else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = e
      · subst i
        simp [capVector, he, c]
        ring
      · by_cases hs : i ∈ m <;> simp [capVector, hs, hi, c] <;> ring
    _ = _ := by
      rw [sum_sub_distrib, sum_add_distrib, Fintype.sum_ite_eq',
        Finset.sum_ite_mem_eq m (fun _ => 2 * a * c), sum_const, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
      ring

#print axioms threshold_gap
#print axioms near_caps
end ContactProofs.PaperA
