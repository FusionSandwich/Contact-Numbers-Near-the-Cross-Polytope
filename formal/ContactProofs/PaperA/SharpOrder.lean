/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SharpThree
import ContactProofs.PaperA.ModelStrain

/-! # Theorem `th:sharp`, linear part

For nonintegral threshold the best constant in the linear displacement estimate has order `d^{3/2}`
at `2d+2` and at `2d+3`. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d n f : ℕ} {X : Finset (E d)}

theorem worksWith_of_recovered {C δ₀ : ℝ} (h0 : 0 < δ₀) (h : ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ X : Finset (E d),
    X.card = n → Separated X → f ≤ shortPairs δ X → shortPairs δ X = f ∧ Recovered δ (C*δ) X) :
    WorksWith C 1 d n f := by
  refine ⟨δ₀,h0,fun δ h1 h2 X hn hX hf => ?_⟩
  obtain ⟨he,φ,a1,a2,-,a3,a4,a5⟩ := h δ h1 h2 X hn hX hf
  exact ⟨φ,a1,by rw [card_image_of_injOn a1, hn],a2,by rw [a3, he],fun x hx => by
    rw [Real.rpow_one]; exact a4 x hx,a5⟩

theorem three_value (hd : d ≠ 5) : Values.twoDPlusThreeValue d = threeMoreValue d := by
  rw [Values.twoDPlusThreeValue, if_neg hd, threeMoreValue]
  split_ifs <;> rfl

/-- Masks whose four parts have at least `d/5` elements. -/
theorem balanced_masks (hd : 1000 ≤ d) (ho : ¬ Values.OddSquare d) :
    ∃ (l : ℕ) (e : Fin d) (s t : Finset (Fin d)), e ∉ s ∧ e ∉ t ∧ s.card = ⌊threshold d⌋₊ ∧
      t.card = ⌊threshold d⌋₊ ∧ hamming s t = 2*l ∧ threshold d < 2*l ∧
      (d:ℝ)/5 ≤ (s \ t).card ∧ (d:ℝ)/5 ≤ (t \ s).card ∧ (d:ℝ)/5 ≤ (s ∩ t).card ∧
      (d:ℝ)/5 ≤ (univ \ insert e (s ∪ t)).card := by
  have hdR : (1000:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨k1,k2,k3,k4⟩ := threshold_floor (by omega : 5 ≤ d) ho
  set k := ⌊threshold d⌋₊ with hk
  have hr : capRoot d ≤ d/25 := by
    have h1 := root_sq d
    by_contra! h
    nlinarith
  have hkl : 23*(d:ℝ)/50 ≤ k := by rw [threshold_eq] at k3; linarith
  have hkd : 2*(k:ℝ) < d := by exact_mod_cast k2
  have hk4 : 460 ≤ k := by
    have : (460:ℝ) ≤ k := by linarith
    exact_mod_cast this
  obtain ⟨e,s,t,a,b,c,g,h⟩ := mask_pair (d := d) (h := k) (l := k/2+1) (by omega) (by omega)
  have c1 : (s \ t).card + (s ∩ t).card = k := by rw [card_sdiff_add_card_inter, c]
  have c2 : (t \ s).card + (s ∩ t).card = k := by rw [inter_comm, card_sdiff_add_card_inter, g]
  have c3 : hamming s t = (s \ t).card + (t \ s).card :=
    card_union_of_disjoint (disjoint_left.mpr fun i h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1)
  have c4 : (s ∪ t).card = (s \ t).card + t.card := by rw [← sdiff_union_self_eq_union,
    card_union_of_disjoint sdiff_disjoint]
  have c5 : (insert e (s ∪ t)).card = (s ∪ t).card + 1 :=
    card_insert_of_notMem fun h => (mem_union.mp h).elim a b
  have c6 : (univ \ insert e (s ∪ t)).card = d - (insert e (s ∪ t)).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have d1 : (s \ t).card = k/2+1 := by omega
  have d2 : (t \ s).card = k/2+1 := by omega
  have d3 : k ≤ 2*(s ∩ t).card + 2 := by omega
  have d4 : 2*d ≤ 2*(univ \ insert e (s ∪ t)).card + 3*k + 4 := by omega
  have d3' : (k:ℝ) ≤ 2*(s ∩ t).card + 2 := by exact_mod_cast d3
  have d4' : 2*(d:ℝ) ≤ 2*(univ \ insert e (s ∪ t)).card + 3*k + 4 := by exact_mod_cast d4
  have d5 : k ≤ 2*(k/2+1) := by omega
  have d5' : (k:ℝ) + 1 ≤ 2*((k/2+1 : ℕ):ℝ) := by
    have : k + 1 ≤ 2*(k/2+1) := by omega
    exact_mod_cast this
  refine ⟨k/2+1,e,s,t,a,b,c,g,h,by linarith,?_,?_,by linarith,by linarith⟩
  · rw [d1]; linarith
  · rw [d2]; linarith

/-- Theorem `th:sharp` at `2d+2` and `2d+3`: for nonintegral threshold the least constant in the
linear displacement estimate lies between `d^{3/2}/36000` and `20000 d^{3/2}`. -/
theorem linear_order (hd : 1000 ≤ d) (ho : ¬ Values.OddSquare d) :
    (WorksWith (20000*(d*Real.sqrt d)) 1 d (2*d+2) (twoMoreValue d) ∧
      ∀ C, WorksWith C 1 d (2*d+2) (twoMoreValue d) → d*Real.sqrt d ≤ 36000*C) ∧
    (WorksWith (20000*(d*Real.sqrt d)) 1 d (2*d+3) (Values.twoDPlusThreeValue d) ∧
      ∀ C, WorksWith C 1 d (2*d+3) (Values.twoDPlusThreeValue d) → d*Real.sqrt d ≤ 36000*C) := by
  obtain ⟨l,e,s,t,he,hf,hs,ht,hh,hl,b1,b2,b3,b4⟩ := balanced_masks hd ho
  have hw := floor_window (by omega : 5 ≤ d) ho
  have hk : threshold d - 1 < s.card ∧ (s.card:ℝ) < threshold d := by rw [hs]; exact hw
  refine ⟨⟨?_,fun C hC => ?_⟩,?_,fun C hC => ?_⟩
  · refine worksWith_of_recovered (δ₀ := 1/(10^34*(2*d+2)^23)) (by positivity) fun δ h1 h2 X hn hX hf => ?_
    obtain ⟨a1,q,-,-,a2,-⟩ := Tol.robust_two (by omega : 200 ≤ d) h1.le h2 hX hn hf
    exact ⟨a1,a2⟩
  · have hm : PairModel 0 (cap s) (hybrid e s.card) := Or.inr ⟨rfl,ho,e,s,he,hs,rfl,rfl⟩
    obtain ⟨g1,g2,g3⟩ := hm.atValue (by omega)
    refine companion_sharp (n := 2*d+1) (f := twoMoreValue d) (X := completion (cap s) (hybrid e s.card)) hd he hf
      (hs.trans ht.symm) hk b1 b2 b3 b4 (completion_sub _ _) (mem_insert_self _ _) ?_ g1 g2 g3
      (hm.rigid (by omega)) hC
    refine insert_subset_insert _ (insert_subset ?_ subset_union_left)
    exact mem_union_right _ (mem_insert_self _ _)
  · refine worksWith_of_recovered (δ₀ := 1/(10^38*(2*d+3)^35)) (by positivity) fun δ h1 h2 X hn hX hf => ?_
    rw [three_value (by omega)] at hf ⊢
    obtain ⟨a1,q,-,-,a2⟩ := Tol.poly_three (by omega : 200 ≤ d) h1.le h2 hX hn hf
    exact ⟨a1,a2⟩
  · have hm : TripleModel l (cap s) (cap t) (hybrid e s.card) :=
      Or.inr ⟨ho,by exact_mod_cast hl,e,s,t,he,hf,hs,ht,hh,rfl,rfl,by rw [hs]⟩
    obtain ⟨g1,g2,g3⟩ := hm.atThree (by omega)
    refine companion_sharp (n := 2*d+2) (X := triple (cap s) (cap t) (hybrid e s.card)) hd he hf
      (hs.trans ht.symm) hk b1 b2 b3 b4 (triple_sub _ _ _) (mem_insert_self _ _) ?_ g1 g2 g3
      (hm.rigid (by omega)) hC
    refine insert_subset_insert _ (insert_subset ?_ (insert_subset ?_ subset_union_left))
    · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
    · exact mem_union_right _ (mem_insert_self _ _)

#print axioms linear_order

end ContactProofs.PaperA
