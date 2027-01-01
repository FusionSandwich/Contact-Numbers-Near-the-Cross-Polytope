/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.NearPairs

/-! # A cap and a second point short to it: the second point is almost a hybrid -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

private theorem sum_split (e : Fin d) (x y : ℝ) :
    ∑ i, (if i = e then x else y) = x + ((d:ℝ)-1)*y := by
  have : ∀ i : Fin d, (if i = e then x else y) = y + (if i = e then x-y else 0) := fun i => by
    split <;> ring
  rw [sum_congr rfl fun i _ => this i, sum_add_distrib, Fintype.sum_ite_eq']
  simp
  ring

/-- The first equation: the short pair determines the free coordinate from the common one. -/
theorem free_coordinate_near (hd : 3 ≤ d) {s β δ a : ℝ} (hs : 0 < s) (hss : s*s = d)
    (h0 : 0 ≤ β) (hδ0 : 0 ≤ δ) (hδ : δ ≤ β) (hβ : β ≤ 1/100)
    {X W : Fin d → ℝ} {m : Finset (Fin d)} {e : Fin d} (he : e ∉ m)
    (hX : ∀ i, |X i - capVector m i| ≤ 4*β)
    (hXa : |((∑ i, X i ^ 2) - 1)/2 - capUnit d| ≤ 3*β)
    (hW : ∑ i, W i ^ 2 = 1 + 2*a) (hWa : ∀ i, i ≠ e → |W i - a| ≤ β) (ha0 : 0 ≤ a) (ha : a ≤ 3/2)
    (h1 : 1 ≤ dist (site X) (site W)) (h2 : dist (site X) (site W) ^ 2 ≤ 1 + δ) :
    |W e - 1 - (1 - delta d m.card)*a| ≤ 13*(d*β) := by
  have hd1 : 1 ≤ d := by omega
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hc0 := unit_pos hd1
  have hr := root_sq d
  have hr1 := root_gt_one hd1
  have hu := unit_mul hd1
  have h1' : 1 ≤ dist (site X) (site W) ^ 2 := one_le_pow₀ h1
  rw [site_distance] at h1' h2
  let V : Fin d → ℝ := fun i => if i = e then W e else a
  have hdot := cap_dot_general e m he a (W e)
  -- decompose the product
  have hsum : ∑ i, X i * W i = ∑ i, capVector m i * V i + ∑ i, capVector m i * (W i - V i) +
      ∑ i, (X i - capVector m i) * W i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e1 : |∑ i, capVector m i * (W i - V i)| ≤ d*(capUnit d*β) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin d, capUnit d*β := sum_le_sum fun i _ => by
          rw [abs_mul]
          refine mul_le_mul (abs_capVector hd1 m i) ?_ (abs_nonneg _) hc0.le
          by_cases hi : i = e
          · subst hi; simp [V, h0]
          · simp only [V, if_neg hi]
            exact hWa i hi
      _ = _ := by simp
  have e2 : |∑ i, (X i - capVector m i) * W i| ≤ 8*(s*β) := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h3 : ∑ i, (X i - capVector m i)^2 ≤ d*(4*β)^2 := by
      calc _ ≤ ∑ _i : Fin d, (4*β)^2 := sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hX i) 2
        _ = _ := by simp
    rw [hW]
    calc _ ≤ (d*(4*β)^2)*4 := mul_le_mul h3 (by linarith) (by linarith) (by positivity)
      _ = _ := by rw [← hss]; ring
  obtain ⟨f1,f2⟩ := abs_le.mp e1
  obtain ⟨f3,f4⟩ := abs_le.mp e2
  obtain ⟨f5,f6⟩ := abs_le.mp hXa
  have hV : ∑ i, capVector m i * V i = capUnit d * (W e + ((d:ℝ) - 1 - 2*m.card)*a) := hdot
  rw [hV] at hsum
  have hmain : |capUnit d * (W e + ((d:ℝ) - 1 - 2*m.card)*a) - capUnit d - a| ≤
      d*(capUnit d*β) + 8*(s*β) + 4*β := by
    rw [abs_le]
    constructor <;> linarith
  have hmul : W e - 1 - (1 - delta d m.card)*a =
      (capUnit d * (W e + ((d:ℝ) - 1 - 2*m.card)*a) - capUnit d - a) * (capRoot d - 1) := by
    unfold delta
    linear_combination (-(W e + ((d:ℝ) - 1 - 2*m.card)*a) + 1) * hu
  rw [hmul, abs_mul, abs_of_pos (by linarith : 0 < capRoot d - 1)]
  have hrs : capRoot d - 1 ≤ s := by nlinarith
  calc _ ≤ (d*(capUnit d*β) + 8*(s*β) + 4*β) * (capRoot d - 1) := by
        gcongr
    _ = d*β*(capUnit d * (capRoot d - 1)) + (8*(s*β) + 4*β)*(capRoot d - 1) := by ring
    _ ≤ d*β + (8*(s*β) + 4*β)*s := by
        rw [hu, mul_one]
        gcongr
    _ = 9*(d*β) + 4*(s*β) := by rw [← hss]; ring
    _ ≤ _ := by
        have : s*β ≤ d*β := by
          rw [← hss]
          have : 1 ≤ s := by nlinarith
          nlinarith
        linarith

/-- The norm equation then says that `a` almost solves the quadratic equation of the hybrid. -/
theorem quadratic_near (hd : 3 ≤ d) {β a : ℝ} (h0 : 0 ≤ β) (hβ : d*β ≤ 1/1000)
    {W : Fin d → ℝ} {k : ℕ} {e : Fin d}
    (hW : ∑ i, W i ^ 2 = 1 + 2*a) (hWa : ∀ i, i ≠ e → |W i - a| ≤ β) (ha0 : 0 ≤ a) (ha : a ≤ 3/2)
    (hu : |W e| ≤ a + β) (hf : |W e - 1 - (1 - delta d k)*a| ≤ 13*(d*β)) :
    |a*(a*hybridDen d k - 2*delta d k)| ≤ 60*(d*β) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hdβ : 0 ≤ d*β := by positivity
  have hββ : β ≤ d*β := by nlinarith
  have h1 : |(1 + 2*a) - (W e ^2 + ((d:ℝ)-1)*a^2)| ≤ 4*(d*β) := by
    rw [← hW, ← sum_split e, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ _i : Fin d, 4*β := sum_le_sum fun i _ => by
          by_cases hi : i = e
          · subst hi; simp [h0]
          · rw [if_neg hi]
            have h2 := hWa i hi
            have h3 : W i ^2 - a^2 = (W i - a)*(W i - a + 2*a) := by ring
            rw [h3, abs_mul]
            have h4 : |W i - a + 2*a| ≤ 4 := by
              have := abs_le.mp h2
              rw [abs_le]
              constructor <;> linarith
            calc _ ≤ β*4 := mul_le_mul h2 h4 (abs_nonneg _) h0
              _ = _ := by ring
      _ = _ := by simp; ring
  set f := W e - 1 - (1 - delta d k)*a
  have h2 : a*(a*hybridDen d k - 2*delta d k) =
      ((1 + 2*a) - (W e ^2 + ((d:ℝ)-1)*a^2))*(-1) + f*(f - 2*W e) := by
    simp only [f, hybridDen]; ring
  have h3 : |f*(f - 2*W e)| ≤ 13*(d*β)*(4) := by
    rw [abs_mul]
    refine mul_le_mul hf ?_ (abs_nonneg _) (by positivity)
    have h4 := abs_le.mp hf
    have h5 := abs_le.mp hu
    rw [abs_le]
    constructor <;> linarith
  rw [h2]
  refine (abs_add_le _ _).trans ?_
  rw [mul_neg_one, abs_neg]
  linarith

/-- The sign count lies in the open interval of the hybrid, and the point is near it. -/
theorem near_hybrid (hd : 3 ≤ d) (ho : ¬ Values.OddSquare d) {s β a : ℝ} (hs : 0 < s)
    (hss : s*s = d) (h0 : 0 ≤ β) (hβ : d^2*β ≤ 1/500000)
    {W : Fin d → ℝ} {k : ℕ} {e : Fin d}
    (hW : ∑ i, W i ^ 2 = 1 + 2*a) (hWa : ∀ i, i ≠ e → |W i - a| ≤ β)
    (ha1 : 1 ≤ 2*s*a) (ha : a ≤ 3/2) (hu : |W e| ≤ a + β)
    (hf : |W e - 1 - (1 - delta d k)*a| ≤ 13*(d*β)) :
    (threshold d - 1 < k ∧ (k:ℝ) < threshold d) ∧ |a - hybridT d k| ≤ 180*(s*β) ∧
      |W e - hybridU d k| ≤ 1100*(d*β) := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hs1 : 1 ≤ s := by nlinarith
  have ha0 : 0 < a := by
    by_contra! hx
    nlinarith
  have hdβ : (d:ℝ)*β ≤ 1/1500000 := by
    have h := mul_le_mul_of_nonneg_right hd' (show 0 ≤ (d:ℝ)*β by positivity)
    nlinarith
  have hdβ0 : 0 ≤ (d:ℝ)*β := by positivity
  have hsd : s*β ≤ d*β := by
    rw [← hss]
    nlinarith [mul_nonneg hs.le h0]
  have hsβ0 : 0 ≤ s*β := by positivity
  have hββ : β ≤ s*β := by nlinarith
  have hq := quadratic_near hd h0 (by linarith) hW hWa ha0.le ha hu hf
  have hA := den_pos hd2 k
  have hA1 : (2/3)*(d:ℝ) ≤ hybridDen d k := by
    unfold hybridDen
    nlinarith [sq_nonneg (1 - delta d k)]
  have ht := t_mul_den hd2 k
  have hu' := u_mul_den hd2 k
  have hr := root_sq d
  have hr1 := root_gt_one hd1
  set A := hybridDen d k
  set t := hybridT d k
  set v := hybridU d k
  set D := delta d k with hD
  set r := capRoot d
  have hv : v = 1 + (1-D)*t := rfl
  -- a is close to t
  have h1 : |a - t| ≤ 180*(s*β) := by
    have h2 : a*A - 2*D = (a-t)*A := by rw [← ht]; ring
    rw [h2, abs_mul, abs_mul, abs_of_pos ha0, abs_of_pos hA] at hq
    have h3 : |a-t| * A ≤ 120*(d*(s*β)) := by
      have h4 : 0 ≤ |a-t| * A := by positivity
      calc |a-t| * A ≤ (2*s*a)*(|a-t| * A) := le_mul_of_one_le_left h4 ha1
        _ = 2*s*(a*(|a-t| * A)) := by ring
        _ ≤ 2*s*(60*(d*β)) := by gcongr
        _ = _ := by ring
    have h5 : |a-t| * ((2/3)*(d:ℝ)) ≤ 120*(d*(s*β)) :=
      (mul_le_mul_of_nonneg_left hA1 (abs_nonneg _)).trans h3
    have h6 : (d:ℝ)*(|a-t| - 180*(s*β)) ≤ 0 := by linarith
    nlinarith
  obtain ⟨g1,g2⟩ := abs_le.mp h1
  obtain ⟨g3,g4⟩ := abs_le.mp hf
  obtain ⟨g5,g6⟩ := abs_le.mp hu
  have ht0 : 0 < t := by
    have h2 : 180*(s*β)*(2*s) < 1 := by
      have : 180*(s*β)*(2*s) = 360*(d*β) := by rw [← hss]; ring
      linarith
    by_contra! hx
    nlinarith
  have hD0 : 0 < D := by nlinarith
  have h2 : |1-D| ≤ 6*s := by
    have h3 : |1-D| * a ≤ 3 := by
      rw [show |1-D| * a = |(1-D)*a| by rw [abs_mul, abs_of_pos ha0], abs_le]
      constructor <;> linarith
    calc |1-D| ≤ |1-D| * (2*s*a) := le_mul_of_one_le_right (abs_nonneg _) ha1
      _ = 2*s*(|1-D| * a) := by ring
      _ ≤ 2*s*3 := by gcongr
      _ = _ := by ring
  have h3 : A ≤ 37*d := by
    have h4 : (1-D)^2 ≤ (6*s)^2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    have h5 : (6*s)^2 = 36*d := by rw [← hss]; ring
    simp only [A, hybridDen]
    linarith
  have h4 : |W e - v| ≤ 1100*(d*β) := by
    have h5 : W e - v = (W e - 1 - (1-D)*a) + (1-D)*(a-t) := by rw [hv]; ring
    rw [h5]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h6 : |1-D| * |a-t| ≤ (6*s)*(180*(s*β)) := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
    have h7 : (6*s)*(180*(s*β)) = 1080*(d*β) := by rw [← hss]; ring
    linarith
  refine ⟨?_,h1,h4⟩
  -- the interval
  have h5 : |v| - t ≤ 1281*(d*β) := by
    have h6 := abs_le.mp h4
    have h7 : |v| ≤ a + β + 1100*(d*β) := abs_le.mpr ⟨by linarith,by linarith⟩
    linarith
  have h6 : (|v| - t)*A < 1/6 := by
    have h7 : (|v| - t)*A ≤ 1281*(d*β)*A := mul_le_mul_of_nonneg_right h5 hA.le
    have h8 : 1281*(d*β)*A ≤ 1281*(d*β)*(37*d) := by gcongr
    have h9 : 1281*(d*β)*(37*d) = 47397*(d^2*β) := by ring
    linarith
  have hM := threshold_eq d
  have hDd : D = (d:ℝ) + 1 - r - 2*k := rfl
  have hne : ∀ n : ℕ, (n:ℝ) ≠ threshold d := fun n hn => ho (oddSquare_of_threshold hd1 hn.symm)
  apply (delta_window d k).mp
  constructor
  · by_contra! hx
    have g := threshold_gap hd1 k (hne k)
    have h7 : 2*((k:ℝ) - threshold d) = r - 1 - D := by
      rw [hM, hDd]; ring
    have h8 : 0 ≤ (k:ℝ) - threshold d := by linarith
    rw [abs_of_nonneg h8] at g
    have h9 : 1 ≤ 6*r*(r-1-D) := by rw [← h7]; linarith
    have h10 : v*A - t*A = (r-1-D)*(r+1+D) := by
      rw [ht, hu']; linear_combination -hr
    have h11 : v*A - t*A ≤ (|v| - t)*A := by
      have := mul_le_mul_of_nonneg_right (le_abs_self v) hA.le
      linarith
    have h12 : (r-1-D)*r ≤ (r-1-D)*(r+1+D) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · by_contra! hx
    have g := threshold_gap hd1 (k+1) (hne (k+1))
    have h7 : 2*(((k+1 : ℕ):ℝ) - threshold d) = -(D - 1 - r) := by
      rw [hM, hDd]; push_cast; ring
    have h8 : ((k+1 : ℕ):ℝ) - threshold d ≤ 0 := by linarith
    rw [abs_of_nonpos h8] at g
    rw [show -(((k+1 : ℕ):ℝ) - threshold d) = (D-1-r)/2 by linarith] at g
    have h9 : 1 ≤ 6*r*(D-1-r) := by linarith
    have h10 : -(v*A) - t*A = (D-1-r)*(D-1+r) := by
      rw [ht, hu']; linear_combination hr
    have h11 : -(v*A) - t*A ≤ (|v| - t)*A := by
      have := mul_le_mul_of_nonneg_right (neg_abs_le v) hA.le
      linarith
    have h12 : (D-1-r)*r ≤ (D-1-r)*(D-1+r) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith

#print axioms near_hybrid

end ContactProofs.PaperA
