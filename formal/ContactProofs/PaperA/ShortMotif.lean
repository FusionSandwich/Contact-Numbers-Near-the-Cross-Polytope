/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ShortTrace

/-! # Lemma `lm:matching` and the motif of an almost spherical set of `2d` points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Tol

variable {ι : Type*} [Fintype ι] {d : ℕ} {δ : ℝ} {p : ι → E d} {Y : Finset ι}
  {A : ι → ι → ℝ}

/-- Lemma `lm:matching`: a matrix whose square is almost the identity is almost a matching. -/
theorem partners {t : ℝ} (hA : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hY : Y.card = 2*d) (hd : 3 ≤ d) (ht0 : 0 ≤ t) (ht : 80*(d*t) ≤ 1)
    (h1 : ∀ i ∈ Y, 1 - 8*t ≤ sqr A Y i i)
    (h2 : ∀ i ∈ Y, ∀ j ∈ Y, i ≠ j → sqr A Y i j ≤ 4*t) (i : ι) (hi : i ∈ Y) :
    ∃ j ∈ Y, 9/10 ≤ A i j ∧ ∀ k ∈ Y, k ≠ j → A i k ≤ 5*t := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have ht1 : t ≤ 1/240 := by nlinarith
  have hsingle : ∀ a b, ∀ k ∈ Y, A a k * A k b ≤ sqr A Y a b := fun a b k hk =>
    single_le_sum (f := fun k => A a k * A k b) (fun j _ => mul_nonneg (hA _ _) (hA _ _)) hk
  obtain ⟨r,hr,hmax⟩ := exists_max_image Y (fun k => A i k) ⟨i,hi⟩
  have e1 : 29/30 ≤ 2*d*(A i r)^2 := by
    have h3 : sqr A Y i i ≤ ∑ _k ∈ Y, (A i r)^2 := sum_le_sum fun k hk => by
      rw [hs k i, ← sq]
      exact pow_le_pow_left₀ (hA i k) (hmax k hk) 2
    rw [sum_const, hY, nsmul_eq_mul] at h3
    push_cast at h3
    linarith [h1 i hi]
  have hpos : 0 < A i r := by
    refine lt_of_le_of_ne (hA i r) fun he => ?_
    rw [← he] at e1
    norm_num at e1
  -- the row of the partner
  have e2 : 9/10 ≤ A r i := by
    have h3 : sqr A Y r r = A r i ^ 2 + ∑ k ∈ Y.erase i, A r k ^ 2 := by
      rw [sqr, ← add_sum_erase Y _ hi]
      congr 1
      · rw [hs i r]; ring
      · exact sum_congr rfl fun k _ => by rw [hs k r]; ring
    have h4 : (A i r)^2 * ∑ k ∈ Y.erase i, A r k ^ 2 ≤ 2*d*(4*t)^2 := by
      rw [mul_sum]
      calc _ ≤ ∑ _k ∈ Y.erase i, (4*t)^2 := sum_le_sum fun k hk => by
            obtain ⟨k1,k2⟩ := mem_erase.mp hk
            rw [← mul_pow]
            exact pow_le_pow_left₀ (mul_nonneg (hA _ _) (hA _ _))
              ((hsingle i k r hr).trans (h2 i hi k k2 (Ne.symm k1))) 2
        _ = (Y.erase i).card * (4*t)^2 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ _ := by
            have : ((Y.erase i).card : ℝ) ≤ 2*d := by
              have := card_le_card (erase_subset i Y)
              rw [hY] at this
              exact_mod_cast this
            gcongr
    set S := ∑ k ∈ Y.erase i, A r k ^ 2
    have h5 : S ≤ 1/50 := by
      have h6 : 29/30 * S ≤ (2*d)*(2*d*(4*t)^2) := by
        have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
        calc _ ≤ (2*d*(A i r)^2) * S := mul_le_mul_of_nonneg_right e1 hS
          _ = (2*d)*((A i r)^2 * S) := by ring
          _ ≤ _ := by gcongr
      have h7 : (2*d)*(2*d*(4*t)^2) = 64*(d*t)^2 := by ring
      have h8 : (d*t)^2 ≤ (1/80)^2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      linarith
    have h6 := h1 r hr
    rw [h3] at h6
    nlinarith [hA r i]
  refine ⟨r,hr,by rw [hs]; exact e2,fun k hk hkr => ?_⟩
  have h3 := (hsingle r k i hi).trans (h2 r hr k hk (Ne.symm hkr))
  have h4 := hA i k
  nlinarith

/-- An involution without fixed points orders its set in pairs. -/
theorem order_pairs {π : ι → ι} (h1 : ∀ i ∈ Y, π i ∈ Y) (h2 : ∀ i ∈ Y, π (π i) = i)
    (h3 : ∀ i ∈ Y, π i ≠ i) (hY : Y.card = 2*d) :
    ∃ f : Fin d → ι, (∀ a, f a ∈ Y) ∧ ∀ a b, a ≠ b → f a ≠ f b ∧ f a ≠ π (f b) := by
  let e := Fintype.equivFin ι
  let R := Y.filter fun i => e i < e (π i)
  have hR : R.card = d := by
    have h4 : Y.filter (fun i => ¬ e i < e (π i)) = R.image π := by
      ext i
      simp only [mem_filter, mem_image, R]
      constructor
      · rintro ⟨hi,hlt⟩
        refine ⟨π i,⟨h1 i hi,?_⟩,h2 i hi⟩
        rw [h2 i hi]
        exact lt_of_le_of_ne (not_lt.mp hlt) fun he => h3 i hi (e.injective he)
      · rintro ⟨j,⟨hj,hlt⟩,rfl⟩
        exact ⟨h1 j hj,by rw [h2 j hj]; exact not_lt.mpr hlt.le⟩
    have h5 : (R.image π).card = R.card := card_image_of_injOn fun a ha b hb hab => by
      have := congrArg π hab
      rwa [h2 a (mem_filter.mp ha).1, h2 b (mem_filter.mp hb).1] at this
    have h6 := card_filter_add_card_filter_not (s := Y) (fun i => e i < e (π i))
    rw [h4, h5, hY] at h6
    simp only [R] at h6 ⊢
    omega
  let g := (R.equivFinOfCardEq hR).symm
  refine ⟨fun a => (g a).val,fun a => (mem_filter.mp (g a).property).1,fun a b hab => ⟨?_,?_⟩⟩
  · exact fun he => hab (g.injective (Subtype.ext he))
  · intro he
    have h4 := (mem_filter.mp (g a).property).2
    have h5 := (mem_filter.mp (g b).property)
    simp only at he
    rw [he, h2 _ h5.1] at h4
    exact lt_asymm h4 h5.2

/-- The passage from sphericity to the motif. -/
theorem motif_of_form (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hY : Y.card = 2*d) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : 80*(d^2*γ) ≤ 1) (hδγ : δ ≤ 5*(d*γ))
    (hb : Below (exc p) Y (1+γ)) (hr : Rich (far δ p) Y d (1-γ)) :
    ∃ q : Fin d → Bool → E d, Motif (5*(d*γ)) q ∧ ∀ i b, ∃ k ∈ Y, q i b = p k := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have hA := far_nonneg (δ := δ) hp
  have hγ1 : γ ≤ 1 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ d by linarith) hγ0]
  have hbf : Below (far δ p) Y (1+γ) := fun u hu => by
    have h1 := hb (fun i => |u i|) fun i hi => by simp [hu i hi]
    rw [nsq_abs] at h1
    exact (form_le_abs hA u).trans ((form_mono (far_le hp) fun i => abs_nonneg _).trans h1)
  obtain ⟨h1,h2⟩ := near_involution hA far_symm far_diag hY hγ0 hγ1 hbf hr
  have ht0 : 0 ≤ d*γ := by positivity
  have ht : 80*(d*(d*γ)) ≤ 1 := by linarith
  have ht1 : 5*(d*γ) < 9/10 := by nlinarith
  have hpart := partners hA far_symm hY hd ht0 ht h1 h2
  choose! π hπY hπ hrest using hpart
  have huniq : ∀ i ∈ Y, ∀ k ∈ Y, 9/10 ≤ far δ p i k → k = π i := fun i hi k hk h => by
    by_contra hne
    linarith [hrest i hi k hk hne]
  have hinv : ∀ i ∈ Y, π (π i) = i := fun i hi =>
    (huniq _ (hπY i hi) i hi (by rw [far_symm]; exact hπ i hi)).symm
  have hfix : ∀ i ∈ Y, π i ≠ i := fun i hi he => by
    have := hπ i hi
    rw [he, far_diag] at this
    norm_num at this
  obtain ⟨f,hfY,hf⟩ := order_pairs hπY hinv hfix hY
  have short : ∀ i ∈ Y, ∀ k ∈ Y, k ≠ π i → dist (p i) (p k) ^ 2 ≤ 1 + 5*(d*γ) := by
    intro i hi k hk hne
    have h3 := hrest i hi k hk hne
    unfold far at h3
    split at h3
    · linarith
    · by_cases hik : i = k
      · subst hik; simp; positivity
      · rw [exc, if_neg hik] at h3; linarith
  refine ⟨fun a b => if b then p (f a) else p (π (f a)),⟨?_,?_⟩,?_⟩
  · intro a
    exact hp _ _ (hfix _ (hfY a)).symm
  · intro a b s t hab
    obtain ⟨g1,g2⟩ := hf a b hab
    obtain ⟨_,g3⟩ := hf b a (Ne.symm hab)
    have g4 : π (f a) ≠ π (f b) := fun he => g1 (by
      rw [← hinv _ (hfY a), he, hinv _ (hfY b)])
    cases s <;> cases t <;> simp only [if_true, if_false, Bool.false_eq_true]
    · exact ⟨hp _ _ g4,short _ (hπY _ (hfY a)) _ (hπY _ (hfY b)) (by
        rw [hinv _ (hfY a)]; exact g2.symm)⟩
    · exact ⟨hp _ _ g3.symm,short _ (hπY _ (hfY a)) _ (hfY b) (by
        rw [hinv _ (hfY a)]; exact g1.symm)⟩
    · exact ⟨hp _ _ g2,short _ (hfY a) _ (hπY _ (hfY b)) g4.symm⟩
    · exact ⟨hp _ _ g1,short _ (hfY a) _ (hfY b) g3⟩
  · intro a b
    cases b
    · exact ⟨_,hπY _ (hfY a),rfl⟩
    · exact ⟨_,hfY a,rfl⟩

#print axioms motif_of_form

end ContactProofs.PaperA.Tol
