/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TripleClassification
import ContactProofs.PaperA.FiveList

/-! # The gap above the contact length

Theorem `th:conditioning`: in every maximizer at `2d+2` points, and at `2d+3` points for `d = 5`
and `d ≥ 8`, a distance that is not one is at least `1 + 1/(100 (d+1)^(3/2))`. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d k l : ℕ} {X Y : Finset (E d)} {x y z : E d}

/-- The gap in squared lengths. -/
def SquareGap (X : Finset (E d)) : Prop := ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y ≠ 1 →
  1 + 1/(45*capRoot d^3) ≤ dist x y^2

theorem SquareGap.congruent (h : SquareGap X) (g : Congruent X Y) : SquareGap Y := by
  obtain ⟨f,rfl⟩ := g
  intro a ha b hb hab h1
  obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
  rw [f.isometry.dist_eq] at h1 ⊢
  exact h a ha' b hb' (fun h => hab (h ▸ rfl)) h1

theorem SquareGap.insert (h : SquareGap X) (hx : ∀ y ∈ X, x ≠ y → dist x y ≠ 1 →
    1 + 1/(45*capRoot d^3) ≤ dist x y^2) : SquareGap (insert x X) := by
  intro a ha b hb hab h1
  rcases mem_insert.mp ha with ha' | ha' <;> rcases mem_insert.mp hb with hb' | hb'
  · exact absurd (ha'.trans hb'.symm) hab
  · subst ha'; exact hx b hb' hab h1
  · subst hb'; rw [dist_comm] at h1 ⊢; exact hx a ha' hab.symm h1
  · exact h a ha' b hb' hab h1

theorem root_two (hd : 5 ≤ d) : 12/5 ≤ capRoot d := by
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  have := root_sq d
  have h0 := root_gt_one (show 1 ≤ d by omega)
  nlinarith

/-- The gap for lengths. -/
theorem SquareGap.length (h : SquareGap X) (hd : 5 ≤ d) : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    dist x y ≠ 1 → 1 + 1/(100*capRoot d^3) ≤ dist x y := by
  intro a ha b hb hab h1
  have h2 := h a ha b hb hab h1
  have hr := root_two hd
  have h3 : 0 < capRoot d := by linarith
  set g := 1/(100*capRoot d^3) with hg
  have hg0 : 0 < g := by positivity
  have hg1 : g ≤ 1/100 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : 1 ≤ capRoot d^3 := one_le_pow₀ (by linarith)
    linarith
  have h4 : 1/(45*capRoot d^3) = 100/45*g := by rw [hg]; field_simp
  rw [h4] at h2
  refine le_of_sq_le_sq ?_ dist_nonneg
  nlinarith

theorem gap_small {a b : ℝ} (hr : 1 ≤ a) (hb : 1/(45*a^2) ≤ b) : 1/(45*a^3) ≤ b := by
  refine le_trans ?_ hb
  refine one_div_le_one_div_of_le (by positivity) ?_
  have : a^3 = a*a^2 := by ring
  nlinarith [sq_nonneg a]

theorem cross_gap (hd : 5 ≤ d) : SquareGap (cross d) := by
  intro a ha b hb hab h1
  obtain ⟨⟨i,s⟩,-,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨j,t⟩,-,rfl⟩ := mem_image.mp hb
  have h2 : ¬ j ≠ i := fun h => h1 ((vertex_contact i j s t).mpr h)
  push Not at h2
  subst h2
  have h3 : s ≠ t := fun h => hab (h ▸ rfl)
  have hr := root_two hd
  have h4 : 1/(45*capRoot d^3) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : 1 ≤ capRoot d^3 := one_le_pow₀ (by linarith)
    linarith
  rw [vertex_distance]
  simp [h3]
  norm_num at h4 ⊢
  linarith

/-- An integer different from the threshold is at distance at least `1/(10 r)` from it. -/
theorem integer_gap (hd : 5 ≤ d) (n : ℕ) (hn : (n:ℝ) ≠ threshold d) :
    1/(10*capRoot d) ≤ |n - threshold d| := by
  have hr := root_two hd
  have hq := root_sq d
  set r := capRoot d
  have hr0 : 0 < r := by linarith
  rw [threshold_eq] at hn ⊢
  change (n:ℝ) ≠ ((d:ℝ)+2)/2 - r at hn
  change _ ≤ |(n:ℝ) - (((d:ℝ)+2)/2 - r)|
  set q : ℝ := ((d:ℝ)+2)/2 - n with hqd
  rw [show (n:ℝ) - (((d:ℝ)+2)/2 - r) = r - q by rw [hqd]; ring]
  by_cases h1 : 1 ≤ |r - q|
  · refine le_trans ?_ h1
    rw [div_le_one (by positivity)]; linarith
  push Not at h1
  obtain ⟨h2,h3⟩ := abs_lt.mp h1
  have hne : r - q ≠ 0 := fun h => hn (by rw [hqd] at h; linarith)
  let I : ℤ := 4*(d+1) - (d+2-2*n)^2
  have hI : (I:ℝ) = 4*((r-q)*(r+q)) := by
    simp only [I]; push_cast; rw [hqd]; linear_combination -4*hq
  have hI0 : I ≠ 0 := by
    intro h
    rw [h] at hI
    push_cast at hI
    rcases mul_eq_zero.mp (by linarith : (r-q)*(r+q) = 0) with h | h
    · exact hne h
    · linarith
  have h4 : (1:ℝ) ≤ |(I:ℝ)| := by exact_mod_cast Int.one_le_abs hI0
  rw [hI,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),abs_of_pos (by linarith : 0 < r+q)] at h4
  rw [div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (r-q)]

theorem cap_pole_gap (hd : 5 ≤ d) (s : Finset (Fin d)) : ∀ y ∈ cross d, cap s ≠ y →
    dist (cap s) y ≠ 1 → 1 + 1/(45*capRoot d^3) ≤ dist (cap s) y^2 := by
  intro y hy _ h1
  have hr := root_two hd
  have hc : 1/(45*capRoot d^3) ≤ 2*capUnit d := by
    have a1 : capUnit d*(capRoot d - 1) = 1 := unit_mul (by omega)
    have a2 : 0 < capUnit d := unit_pos (by omega)
    refine gap_small (by linarith) ?_
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_pos a2 (by linarith : 0 < capRoot d)]
  rw [Ne,contact_sq] at h1
  obtain ⟨i,rfl | rfl⟩ := mem_cross.mp hy
  · rw [(cap_axis (by omega) s i).1] at h1 ⊢
    split_ifs at h1 ⊢
    · linarith
    · exact absurd rfl h1
  · rw [(cap_axis (by omega) s i).2] at h1 ⊢
    split_ifs at h1 ⊢
    · exact absurd rfl h1
    · linarith

theorem cap_cap_gap (hd : 5 ≤ d) (s t : Finset (Fin d)) (h : 1 ≤ dist (cap s) (cap t))
    (h1 : dist (cap s) (cap t) ≠ 1) : 1 + 1/(45*capRoot d^3) ≤ dist (cap s) (cap t)^2 := by
  have hr := root_two hd
  have hr0 : 0 < capRoot d := by linarith
  have hd1 : 1 ≤ d := by omega
  have h2 := (cap_sep_iff hd1 s t).mp h
  have h3 := integer_gap hd (hamming s t) fun h => h1 ((cap_contact_iff hd1 s t).mpr h.symm)
  rw [abs_of_nonneg (by linarith)] at h3
  have hM := threshold_pos hd1
  have hM2 : threshold d ≤ capRoot d^2/2 := by unfold threshold; nlinarith
  rw [cap_distance hd1,le_div_iff₀ hM]
  have h4 : 1/(45*capRoot d^3)*threshold d ≤ 1/(10*capRoot d) := by
    refine (mul_le_mul_of_nonneg_left hM2 (by positivity)).trans ?_
    rw [show 1/(45*capRoot d^3)*(capRoot d^2/2) = 1/(90*capRoot d) by field_simp; norm_num]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  linarith

theorem hybrid_gap (hd : 5 ≤ d) (hk : threshold d - 1 < k ∧ (k:ℝ) < threshold d) :
    1/(45*capRoot d^3) ≤ hybridT d k - |hybridU d k| := by
  have hr := root_two hd
  have hd2 : 2 ≤ d := by omega
  have hq := root_sq d
  have hr0 : 0 < capRoot d := by linarith
  have g1 := integer_gap hd k hk.2.ne
  have g2 := integer_gap hd (k+1) (by push_cast; linarith [hk.1])
  rw [abs_of_neg (by linarith [hk.2])] at g1
  push_cast at g2
  rw [abs_of_pos (by linarith [hk.1])] at g2
  have hD := den_pos hd2 k
  have t1 := t_mul_den hd2 k
  have u1 := u_mul_den hd2 k
  have hdel : delta d k = capRoot d - 1 + 2*(threshold d - k) := by
    rw [threshold_eq,delta]; ring
  set r := capRoot d
  set φ := threshold d - k
  have p1 : 1/(10*r) ≤ φ := by linarith
  have p2 : 1/(10*r) ≤ 1 - φ := by simp only [φ]; linarith
  have q1 : 1 ≤ 10*(φ*r) := by rw [div_le_iff₀ (by positivity)] at p1; linarith
  have q2 : 1 ≤ 10*((1-φ)*r) := by rw [div_le_iff₀ (by positivity)] at p2; linarith
  have hφ0 : 0 < φ := lt_of_lt_of_le (by positivity) p1
  have hφ1 : 0 < 1 - φ := lt_of_lt_of_le (by positivity) p2
  have hD2 : hybridDen d k ≤ 2*r^2 := by
    unfold hybridDen
    rw [hdel]
    nlinarith [mul_pos hφ0 hφ1]
  have key (a : ℝ) (ha : 1/10 ≤ a*hybridDen d k) : 1/(45*r^3) ≤ a := by
    have ha0 : 0 < a := by
      by_contra! h
      have := mul_nonpos_of_nonpos_of_nonneg h hD.le
      linarith
    refine gap_small (by linarith) ?_
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left hD2 ha0.le
    linarith
  have e1 : (hybridT d k - hybridU d k)*hybridDen d k = 4*φ*(r+φ) := by
    rw [sub_mul,t1,u1,hdel]; linear_combination hq
  have e2 : (hybridT d k + hybridU d k)*hybridDen d k = 4*(1-φ)*(r-1+φ) := by
    rw [add_mul,t1,u1,hdel]; linear_combination -hq
  have f1 := key _ (by rw [e1]; nlinarith)
  have f2 := key _ (by
    rw [e2]
    have : (1-φ)*r ≤ 2*((1-φ)*(r-1+φ)) := by nlinarith [mul_nonneg hφ1.le (by linarith : 0 ≤ r - 2)]
    linarith)
  rcases abs_cases (hybridU d k) with ⟨h,-⟩ | ⟨h,-⟩ <;> rw [h] <;> linarith

theorem hybrid_pole_gap (hd : 5 ≤ d) (hk : threshold d - 1 < k ∧ (k:ℝ) < threshold d) (e : Fin d) :
    ∀ y ∈ cross d, hybrid e k ≠ y → dist (hybrid e k) y ≠ 1 →
      1 + 1/(45*capRoot d^3) ≤ dist (hybrid e k) y^2 := by
  intro y hy _ h1
  have h2 := hybrid_gap hd hk
  have h3 := abs_nonneg (hybridU d k)
  have h6 : 0 < 1/(45*capRoot d^3) := by
    have := root_two hd
    positivity
  have h4 := le_abs_self (hybridU d k)
  have h5 := neg_abs_le (hybridU d k)
  rw [Ne,contact_sq] at h1
  obtain ⟨i,rfl | rfl⟩ := mem_cross.mp hy
  · rw [(hybrid_axis (by omega) e k i).1,hybridVector] at h1 ⊢
    split_ifs at h1 ⊢
    · linarith
    · exact absurd (by ring) h1
  · rw [(hybrid_axis (by omega) e k i).2,hybridVector] at h1 ⊢
    split_ifs at h1 ⊢ <;> linarith

theorem PairModel.gap (h : PairModel k x y) (hd : 5 ≤ d) : SquareGap (completion x y) := by
  have hs := (h.atValue hd).2.1
  have hx : x ∈ completion x y := by simp [completion]
  have hy : y ∈ completion x y := by simp [completion]
  rcases h with ⟨_,s,t,_,rfl,rfl⟩ | ⟨_,ho,e,s,he,hk,rfl,rfl⟩
  · refine ((cross_gap hd).insert (cap_pole_gap hd s)).insert fun z hz h1 h2 => ?_
    rcases mem_insert.mp hz with rfl | hz
    · exact cap_cap_gap hd _ _ (hs hy hx h1) h2
    · exact cap_pole_gap hd t z hz h1 h2
  · have hw := floor_window hd ho
    rw [← hk] at hw
    refine ((cross_gap hd).insert (cap_pole_gap hd s)).insert fun z hz h1 h2 => ?_
    rcases mem_insert.mp hz with rfl | hz
    · exact absurd (hybrid_contact (by omega) e s he) h2
    · exact hybrid_pole_gap hd hw e z hz h1 h2

theorem TripleModel.gap (h : TripleModel l x y z) (hd : 6 ≤ d) : SquareGap (triple x y z) := by
  have hd5 : 5 ≤ d := by omega
  have hs := (h.atThree hd).2.1
  have hx : x ∈ triple x y z := by simp [triple,completion]
  have hy : y ∈ triple x y z := by simp [triple,completion]
  rcases h with ⟨_,_,s,t,u,rfl,rfl,rfl,h1,h2,h3⟩ | ⟨ho,_,e,s,t,he,hf,hks,hkt,_,rfl,rfl,rfl⟩
  · refine (((cross_gap hd5).insert (cap_pole_gap hd5 s)).insert fun w hw a1 a2 => ?_).insert
      fun w hw a1 a2 => ?_
    · rcases mem_insert.mp hw with rfl | hw
      · exact absurd (by rw [dist_comm]; exact h1) a2
      · exact cap_pole_gap hd5 t w hw a1 a2
    · rcases mem_insert.mp hw with rfl | hw
      · exact absurd (by rw [dist_comm]; exact h3) a2
      rcases mem_insert.mp hw with rfl | hw
      · exact absurd (by rw [dist_comm]; exact h2) a2
      · exact cap_pole_gap hd5 u w hw a1 a2
  · have hw' := floor_window hd5 ho
    refine (((cross_gap hd5).insert (cap_pole_gap hd5 s)).insert fun w hw a1 a2 => ?_).insert
      fun w hw a1 a2 => ?_
    · rcases mem_insert.mp hw with rfl | hw
      · exact cap_cap_gap hd5 _ _ (hs hy hx a1) a2
      · exact cap_pole_gap hd5 t w hw a1 a2
    · rcases mem_insert.mp hw with rfl | hw
      · exact absurd (by rw [← hkt]; exact hybrid_contact (by omega) e t hf) a2
      rcases mem_insert.mp hw with rfl | hw
      · exact absurd (by rw [← hks]; exact hybrid_contact (by omega) e s he) a2
      · exact hybrid_pole_gap hd5 hw' e w hw a1 a2

theorem table_gap (f : Fin k → Fin 13) : SquareGap (exceptionSet f) := by
  intro a ha b hb hab h1
  obtain ⟨i,-,rfl⟩ := mem_image.mp ha
  obtain ⟨j,-,rfl⟩ := mem_image.mp hb
  have hij : f i ≠ f j := fun h => hab (by rw [h])
  have h2 := raw_spacing _ _ hij
  have h3 : rawSq (f i) (f j) ≠ 200 := fun h => h1 ((exception_contact _ _).mpr h)
  have h4 : (201:ℝ) ≤ rawSq (f i) (f j) := by exact_mod_cast (by omega : 201 ≤ rawSq (f i) (f j))
  rw [exception_dist]
  have hr := root_two (le_refl 5)
  have h5 : 1/(45*capRoot 5^3) ≤ 1/200 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have := pow_le_pow_left₀ (by norm_num) hr 3
    norm_num at this
    linarith
  linarith

#print axioms PairModel.gap
#print axioms TripleModel.gap
#print axioms table_gap
end ContactProofs.PaperA
