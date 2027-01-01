/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.NearCompanion

/-! # Reconstruction for three added points, given the core -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d K : ℕ} {δ : ℝ} {p : Fin d → Bool → E d} {w y z : E d} {X : Finset (E d)}

/-- The value at `2d+3` when the core is present. -/
def threeMoreValue (d : ℕ) : ℕ := 2*d^2 + d + (if Values.OddSquare d then 3 else 1)

theorem caps_short (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : 10^7 * (d^2 * Real.sqrt d * δ) ≤ 1)
    (hp : Motif δ p) (hw : ∀ i b, 1 ≤ dist w (p i b)) (hz : ∀ i b, 1 ≤ dist z (p i b))
    (hwz : 1 ≤ dist w z) (aw : axesTo δ p w = univ) (az : axesTo δ p z = univ)
    (hs : dist w z ^ 2 ≤ 1 + δ) : Values.OddSquare d :=
  (two_caps_case hd h0 hδ hp rfl hw hz hwz aw az fun _ => hs).1 hs

/-- The counts, with three points outside the core. -/
theorem three_counts (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : 10^7 * (d^2 * Real.sqrt d * δ) ≤ 1)
    (hp : Motif δ p) (hX : Separated X) (hn : X.card = 2*d+3) (hP : points p ⊆ X)
    (hc : threeMoreValue d ≤ shortPairs δ X) :
    shortPairs δ X = threeMoreValue d ∧
    (Values.OddSquare d → ∀ y ∈ X \ points p, axesTo δ p y = univ ∧
      ∀ z ∈ X \ points p, y ≠ z → dist y z ^ 2 ≤ 1 + δ) ∧
    (¬ Values.OddSquare d → ∀ y ∈ X \ points p,
      (axesTo δ p y = univ ∨ ((axesTo δ p y).card + 1 = d ∧
        ∃ w ∈ X \ points p, w ≠ y ∧ axesTo δ p w = univ ∧ dist w y ^ 2 ≤ 1 + δ)) ∧
      ∀ z ∈ X \ points p, y ≠ z → dist y z ^ 2 ≤ 1 + δ ∨
        (axesTo δ p y = univ ∧ axesTo δ p z = univ)) := by
  obtain ⟨hδ1,hδ2,hδ3⟩ := tolerance_two hd h0 hδ
  have hdiff : (X \ points p).card = 3 := by
    rw [card_sdiff_of_subset hP, hn, points_card hp]; omega
  have hsep : ∀ y ∈ X \ points p, ∀ i b, 1 ≤ dist y (p i b) := fun y hy i b =>
    hX (mem_sdiff.mp hy).1 (hP (mem_points.mpr ⟨i,b,rfl⟩)) fun he =>
      (mem_sdiff.mp hy).2 (mem_points.mpr ⟨i,b,he⟩)
  have full : ∀ y, axesTo δ p y = univ ↔ (axesTo δ p y).card = d := fun y => by
    rw [← card_eq_iff_eq_univ, Fintype.card_fin]
  obtain ⟨a,b,c,hab,hac,hbc,hO⟩ := card_eq_three.mp hdiff
  have ma : a ∈ X \ points p := by rw [hO]; simp
  have mb : b ∈ X \ points p := by rw [hO]; simp
  have mc : c ∈ X \ points p := by rw [hO]; simp
  have hXe : X = insert c (insert b (insert a (points p))) := by
    rw [← union_sdiff_of_subset hP, hO]; ext y; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have nc : ∀ {x y : E d}, x ∈ X \ points p → y ∈ X \ points p → x ≠ y →
      axesTo δ p x = univ → axesTo δ p y = univ → dist x y ^ 2 ≤ 1 + δ → Values.OddSquare d :=
    fun hx hy hne h1 h2 h3 => caps_short hd h0 hδ hp (hsep _ hx) (hsep _ hy)
      (hX (mem_sdiff.mp hx).1 (mem_sdiff.mp hy).1 hne) h1 h2 h3
  have nP : ∀ {x}, x ∈ X \ points p → x ∉ points p := fun h => (mem_sdiff.mp h).2
  have hb1 : b ∉ insert a (points p) := by
    simp only [mem_insert, not_or]; exact ⟨hab.symm,nP mb⟩
  have hc1 : c ∉ insert b (insert a (points p)) := by
    simp only [mem_insert, not_or]; exact ⟨hbc.symm,hac.symm,nP mc⟩
  have step : ∀ (Y : Finset (E d)) (u v : E d), u ∉ Y → (shortTo δ (insert u Y) v).card =
      (shortTo δ Y v).card + if dist u v ^ 2 ≤ 1 + δ then 1 else 0 := by
    intro Y u v hu
    unfold shortTo
    rw [filter_insert, dist_comm v u]
    split
    · rw [card_insert_of_notMem fun h => hu (mem_filter.mp h).1]
    · rfl
  have hcount : shortPairs δ X = shortPairs δ (points p) + (axesTo δ p a).card +
      ((axesTo δ p b).card + if dist a b ^ 2 ≤ 1 + δ then 1 else 0) +
      ((axesTo δ p c).card + (if dist a c ^ 2 ≤ 1 + δ then 1 else 0) +
        if dist b c ^ 2 ≤ 1 + δ then 1 else 0) := by
    rw [hXe, shortPairs_insert _ hc1, shortPairs_insert _ hb1, shortPairs_insert _ (nP ma),
      step _ _ _ hb1, step _ _ _ (nP ma), step _ _ _ (nP ma), shortTo_points hd h0 hδ1 hp (hsep _ ma),
      shortTo_points hd h0 hδ1 hp (hsep _ mb), shortTo_points hd h0 hδ1 hp (hsep _ mc)]
  have hmot := shortPairs_motif hd h0 hδ1 hp
  have la := axes_le (δ := δ) (p := p) a
  have lb := axes_le (δ := δ) (p := p) b
  have lc := axes_le (δ := δ) (p := p) c
  have hsq := core_value (show 1 ≤ d by omega)
  have fa := full a
  have fb := full b
  have fc := full c
  have nab := nc ma mb hab
  have nac := nc ma mc hac
  have nbc := nc mb mc hbc
  have dab := dist_comm a b
  have dac := dist_comm a c
  have dbc := dist_comm b c
  unfold threeMoreValue at hc ⊢
  have mem : ∀ {Q : E d → Prop}, Q a → Q b → Q c → ∀ y ∈ X \ points p, Q y := by
    intro Q h1 h2 h3 y hy
    rw [hO] at hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl <;> assumption
  have ex : ∀ {Q : E d → Prop} {x}, x ∈ X \ points p → Q x → ∃ w ∈ X \ points p, Q w :=
    fun h1 h2 => ⟨_,h1,h2⟩
  generalize hA : (axesTo δ p a).card = A at *
  generalize hB : (axesTo δ p b).card = B at *
  generalize hC : (axesTo δ p c).card = C at *
  by_cases ho : Values.OddSquare d
  · rw [if_pos ho] at hc ⊢
    have pab : dist a b ^ 2 ≤ 1 + δ := by
      by_contra h; rw [if_neg h] at hcount; split_ifs at hcount <;> omega
    have pac : dist a c ^ 2 ≤ 1 + δ := by
      by_contra h; rw [if_neg h] at hcount; split_ifs at hcount <;> omega
    have pbc : dist b c ^ 2 ≤ 1 + δ := by
      by_contra h; rw [if_neg h] at hcount; split_ifs at hcount <;> omega
    rw [if_pos pab, if_pos pac, if_pos pbc] at hcount
    refine ⟨by omega,fun _ => ?_,fun h => absurd ho h⟩
    refine mem ⟨fa.mpr (by omega),mem ?_ ?_ ?_⟩ ⟨fb.mpr (by omega),mem ?_ ?_ ?_⟩
      ⟨fc.mpr (by omega),mem ?_ ?_ ?_⟩ <;> intro hne <;>
      first
      | exact absurd rfl hne
      | assumption
      | (rw [dist_comm]; assumption)
  · rw [if_neg ho] at hc ⊢
    have nab' : ¬ (A = d ∧ B = d ∧ dist a b ^ 2 ≤ 1 + δ) := fun ⟨h1,h2,h3⟩ => ho (nab (fa.mpr h1) (fb.mpr h2) h3)
    have nac' : ¬ (A = d ∧ C = d ∧ dist a c ^ 2 ≤ 1 + δ) := fun ⟨h1,h2,h3⟩ => ho (nac (fa.mpr h1) (fc.mpr h2) h3)
    have nbc' : ¬ (B = d ∧ C = d ∧ dist b c ^ 2 ≤ 1 + δ) := fun ⟨h1,h2,h3⟩ => ho (nbc (fb.mpr h1) (fc.mpr h2) h3)
    have key : shortPairs δ X = 2*d^2+d+1 ∧
        (dist a b ^ 2 ≤ 1 + δ ∨ (A = d ∧ B = d)) ∧ (dist a c ^ 2 ≤ 1 + δ ∨ (A = d ∧ C = d)) ∧
        (dist b c ^ 2 ≤ 1 + δ ∨ (B = d ∧ C = d)) ∧
        (A = d ∨ (A+1 = d ∧ ((B = d ∧ dist a b ^ 2 ≤ 1 + δ) ∨ (C = d ∧ dist a c ^ 2 ≤ 1 + δ)))) ∧
        (B = d ∨ (B+1 = d ∧ ((A = d ∧ dist a b ^ 2 ≤ 1 + δ) ∨ (C = d ∧ dist b c ^ 2 ≤ 1 + δ)))) ∧
        (C = d ∨ (C+1 = d ∧ ((A = d ∧ dist a c ^ 2 ≤ 1 + δ) ∨ (B = d ∧ dist b c ^ 2 ≤ 1 + δ)))) := by
      clear fa fb fc nab nac nbc hO hXe hdiff hsep full nc nP hb1 hc1 step mem dab dac dbc hA hB hC ex
      by_cases h1 : dist a b ^ 2 ≤ 1 + δ <;> by_cases h2 : dist a c ^ 2 ≤ 1 + δ <;>
        by_cases h3 : dist b c ^ 2 ≤ 1 + δ <;>
        simp only [h1, h2, h3, if_true, if_false, not_true, not_false_iff, implies_true, true_or,
          false_or, and_true, and_false, true_and, or_false] at hcount nab' nac' nbc' ⊢ <;> omega
    obtain ⟨k0,k1,k2,k3,k4,k5,k6⟩ := key
    refine ⟨k0,fun h => absurd h ho,fun _ => mem ⟨?_,mem ?_ ?_ ?_⟩ ⟨?_,mem ?_ ?_ ?_⟩ ⟨?_,mem ?_ ?_ ?_⟩⟩
    · rw [fa]
      rcases k4 with h | ⟨h,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨hA ▸ h,b,mb,hab.symm,fb.mpr h1,by rwa [dist_comm]⟩
      · exact Or.inr ⟨hA ▸ h,c,mc,hac.symm,fc.mpr h1,by rwa [dist_comm]⟩
    · exact fun h => absurd rfl h
    · exact fun _ => by rw [fa,fb]; exact k1
    · exact fun _ => by rw [fa,fc]; exact k2
    · rw [fb]
      rcases k5 with h | ⟨h,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨hB ▸ h,a,ma,hab,fa.mpr h1,h2⟩
      · exact Or.inr ⟨hB ▸ h,c,mc,hbc.symm,fc.mpr h1,by rwa [dist_comm]⟩
    · exact fun _ => by rw [fa,fb,dist_comm,and_comm]; exact k1
    · exact fun h => absurd rfl h
    · exact fun _ => by rw [fb,fc]; exact k3
    · rw [fc]
      rcases k6 with h | ⟨h,⟨h1,h2⟩ | ⟨h1,h2⟩⟩
      · exact Or.inl h
      · exact Or.inr ⟨hC ▸ h,a,ma,hac,fa.mpr h1,h2⟩
      · exact Or.inr ⟨hC ▸ h,b,mb,hbc,fb.mpr h1,h2⟩
    · exact fun _ => by rw [fa,fc,dist_comm,and_comm]; exact k2
    · exact fun _ => by rw [fb,fc,dist_comm,and_comm]; exact k3
    · exact fun h => absurd rfl h

/-- Points near two exact points: a short pair is an exact contact. -/
theorem exact_of_near {x y x' y' : E d} {η g : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ 1) (hη : η ≤ 1/4)
    (hx : dist x x' ≤ η) (hy : dist y y' ≤ η) (h : 1 ≤ dist x y) (hg : 7*η + 3*δ < g)
    (hgap : dist x' y' = 1 ∨ g ≤ |dist x' y'^2 - 1|) :
    1 ≤ dist x' y' ∧ (dist x y^2 ≤ 1 + δ → dist x' y' = 1) := by
  have h1 : |dist x y - dist x' y'| ≤ dist x x' + dist y y' := by
    have := dist_dist_dist_le x y x' y'
    rwa [Real.dist_eq] at this
  obtain ⟨h2,h3⟩ := abs_le.mp h1
  have hη0 : 0 ≤ η := dist_nonneg.trans hx
  have hD := dist_nonneg (x := x') (y := y')
  rcases hgap with hgap | hgap
  · exact ⟨hgap.ge,fun _ => hgap⟩
  have h4 : 1 - 2*η ≤ dist x' y' := by linarith
  constructor
  · by_contra! hx
    rw [abs_of_nonpos (by nlinarith)] at hgap
    nlinarith
  · intro hs
    exfalso
    have h5 : dist x y ≤ 1 + δ/2 := by nlinarith
    have h6 : dist x' y' ≤ 1 + δ/2 + 2*η := by linarith
    rcases le_abs'.mp hgap with h7 | h7 <;> nlinarith

theorem tolerance_three (hd : 5 ≤ d) (h0 : 0 ≤ δ) (hδ : 10^9 * ((d+1)^4 * (d * Real.sqrt d) * δ) ≤ 1) :
    10^7 * (d^2 * Real.sqrt d * δ) ≤ 1 ∧ δ ≤ 1 ∧ 20000*(d*Real.sqrt d)*δ ≤ 1/4 ∧
      51*d*δ ≤ 20000*(d*Real.sqrt d)*δ ∧
      7*(20000*(d*Real.sqrt d)*δ) + 3*δ < 1/(2000*capRoot d^8) := by
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ Real.sqrt d := by rw [Real.one_le_sqrt]; linarith
  have hr : capRoot d^8 = ((d:ℝ)+1)^4 := by rw [← root_sq]; ring
  obtain ⟨u,hu⟩ : ∃ u, u = d*Real.sqrt d*δ := ⟨_,rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have e1 : (d+1:ℝ)^4 * (d * Real.sqrt d) * δ = (d+1)^4*u := by rw [hu]; ring
  have hds : 1 ≤ d*Real.sqrt d := by nlinarith
  have hδu : δ ≤ u := by rw [hu]; exact le_mul_of_one_le_left h0 hds
  rw [e1] at hδ
  have h2 : (d+1:ℝ) ≤ (d+1)^4 := le_self_pow₀ (by linarith) (by norm_num)
  have h3 : (d+1)*u ≤ (d+1:ℝ)^4*u := mul_le_mul_of_nonneg_right h2 hu0
  have h4 : (d:ℝ)^2*Real.sqrt d*δ = d*u := by rw [hu]; ring
  have h5 : 20000*(d*Real.sqrt d)*δ = 20000*u := by rw [hu]; ring
  have h6 : d*δ ≤ u := by
    rw [hu,mul_right_comm]; exact le_mul_of_one_le_right (by positivity) h1
  have h7 : 0 ≤ d*u := by positivity
  rw [h4,h5]
  refine ⟨by linarith,by linarith,by linarith,by linarith,?_⟩
  rw [hr,lt_div_iff₀ (by positivity)]
  have h8 : (0:ℝ) < (d+1)^4 := by positivity
  have h9 : δ*(d+1:ℝ)^4 ≤ u*(d+1)^4 := mul_le_mul_of_nonneg_right hδu h8.le
  calc _ = 280000000*((d+1:ℝ)^4*u) + 6000*(δ*(d+1)^4) := by ring
    _ < 1 := by linarith

set_option maxHeartbeats 1000000 in
/-- Three added points and the core. The short pairs are the contacts of a maximal arrangement. -/
theorem complete_three (hd : 5 ≤ d) (h0 : 0 ≤ δ)
    (hδ : 10^9 * ((d+1)^4 * (d * Real.sqrt d) * δ) ≤ 1)
    (hp : Motif δ p) (hX : Separated X) (hn : X.card = 2*d+3) (hP : points p ⊆ X) :
    shortPairs δ X ≤ threeMoreValue d ∧ (shortPairs δ X = threeMoreValue d →
      Recovered δ (20000*(d*Real.sqrt d)*δ) X) := by
  have hd3 : 3 ≤ d := by omega
  have hd1 : 1 ≤ d := by omega
  obtain ⟨t1,t2,t3,t4,t5⟩ := tolerance_three hd h0 hδ
  obtain ⟨hδ1,hδ2,hδ3⟩ := tolerance_two hd3 h0 t1
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := small_tolerance hd3 h0 hδ1
  have counts := three_counts hd3 h0 t1 hp hX hn hP
  refine ⟨?_,fun heq => ?_⟩
  · by_contra! hx
    exact hx.ne' (counts hx.le).1
  obtain ⟨-,c1,c2⟩ := counts heq.ge
  clear counts
  obtain ⟨O,hO⟩ : ∃ O, O = X \ points p := ⟨_,rfl⟩
  have hOm : ∀ {y}, y ∈ O → y ∈ X ∧ y ∉ points p := fun h => mem_sdiff.mp (hO ▸ h)
  rw [← hO] at c1 c2
  have hsep : ∀ y ∈ O, ∀ i b, 1 ≤ dist y (p i b) := fun y hy i b =>
    hX (hOm hy).1 (hP (mem_points.mpr ⟨i,b,rfl⟩)) fun he =>
      (hOm hy).2 (mem_points.mpr ⟨i,b,he⟩)
  have hsepO : ∀ y ∈ O, ∀ z ∈ O, y ≠ z → 1 ≤ dist y z := fun y hy z hz h =>
    hX (hOm hy).1 (hOm hz).1 h
  obtain ⟨F,hF⟩ := motif_frame hd3 h0 g7 p hp
  have hη0 : 0 ≤ 3 * Real.sqrt d * δ := by positivity
  have hη : 3 * Real.sqrt d * δ ≤ 20000*(d*Real.sqrt d)*δ := by
    have : Real.sqrt d*δ ≤ d*(Real.sqrt d*δ) := le_mul_of_one_le_left (by positivity) (g3.trans g4)
    linarith
  have hXe : points p ∪ univ.image (fun y : O => y.val) = X := by
    ext y
    simp only [mem_union, mem_image, mem_univ, true_and, Subtype.exists, exists_prop, exists_eq_right]
    constructor
    · rintro (h | h)
      · exact hP h
      · exact (hOm h).1
    · intro h
      by_cases h' : y ∈ points p
      · exact Or.inl h'
      · exact Or.inr (hO ▸ mem_sdiff.mpr ⟨h,h'⟩)
  have s1 : ∀ (k : O) (i : Fin d) (b : Bool), 1 ≤ dist k.val (p i b) :=
    fun k i b => hsep k.val k.property i b
  have s2 : ∀ k l : O, k ≠ l → 1 ≤ dist k.val l.val :=
    fun k l h => hsepO k.val k.property l.val l.property fun he => h (Subtype.ext he)
  have s3 : ∀ i b, dist (p i b) (F (vertex (i,b))) ≤ 20000*(d*Real.sqrt d)*δ :=
    fun i b => (hF i b).trans hη
  -- beside every full point there is a cap
  have hcap : ∀ y ∈ O, axesTo δ p y = univ → ∃ S : Finset (Fin d),
      dist y (F (cap S)) ≤ 20000*(d*Real.sqrt d)*δ ∧ ∀ i b, 1 ≤ dist (cap S) (vertex (i,b)) ∧
        (dist y (p i b) ^ 2 ≤ 1 + δ ↔ dist (cap S) (vertex (i,b)) = 1) := by
    intro y hy hall
    obtain ⟨W,S,_,_,_,_,h2,h3⟩ := near_cap hd3 h0 hδ1 hp hF (hsep y hy) hall
    exact ⟨S,by linarith,h3⟩
  by_cases ho : Values.OddSquare d
  · have h1 := c1 ho
    have : ∀ y : O, ∃ S : Finset (Fin d),
        dist y.val (F (cap S)) ≤ 20000*(d*Real.sqrt d)*δ ∧ ∀ i b, 1 ≤ dist (cap S) (vertex (i,b)) ∧
        (dist y.val (p i b) ^ 2 ≤ 1 + δ ↔ dist (cap S) (vertex (i,b)) = 1) :=
      fun y => hcap y y.2 (h1 y y.2).1
    choose S hS1 hS2 using this
    refine recovered_beside hd3 h0 hδ1 hp F (κ := O) (fun y => y.val) (fun y => cap (S y)) hXe
      s1 s2 hS2 ?_ s3 hS1
    intro y z hyz
    have hne : y.val ≠ z.val := fun he => hyz (Subtype.ext he)
    have hs := (h1 y y.2).2 z z.2 hne
    have hr := root_two hd
    have hM := threshold_pos hd1
    have h2 : dist (cap (S y)) (cap (S z)) = 1 ∨
        1/(2000*capRoot d^8) ≤ |dist (cap (S y)) (cap (S z))^2 - 1| := by
      by_cases h : dist (cap (S y)) (cap (S z)) = 1
      · exact Or.inl h
      · exact Or.inr (cap_exact_gap hd _ _ h)
    obtain ⟨k1,k2⟩ := exact_of_near (x' := F (cap (S y))) (y' := F (cap (S z))) h0 t2 t3 (hS1 y)
      (hS1 z) (hsepO y y.2 z z.2 hne) t5 (by rw [F.isometry.dist_eq]; exact h2)
    rw [F.isometry.dist_eq] at k1 k2
    exact ⟨k1,iff_of_true hs (k2 hs)⟩
  · have h1 := c2 ho
    -- the number of negative signs
    obtain ⟨K,hK1,hK2⟩ : ∃ K : ℕ, threshold d - 1 < K ∧ (K:ℝ) < threshold d :=
      ⟨⌊threshold d⌋₊,floor_window hd ho⟩
    have : ∀ y : O, ∃ v : Fin d → ℝ, Exact K v ∧
        (axesTo δ p y.val = univ → ∃ S, v = capVector S) ∧
        dist y.val (F (site v)) ≤ 20000*(d*Real.sqrt d)*δ ∧ ∀ i b, 1 ≤ dist (site v) (vertex (i,b)) ∧
        (dist y.val (p i b) ^ 2 ≤ 1 + δ ↔ dist (site v) (vertex (i,b)) = 1) := by
      rintro ⟨y,hy⟩
      rcases (h1 y hy).1 with hall | ⟨hc,w,hw,hwy,hall,hs⟩
      · obtain ⟨S,h2,h3⟩ := hcap y hy hall
        exact ⟨capVector S,Or.inl ⟨S,rfl⟩,fun _ => ⟨S,rfl⟩,h2,h3⟩
      · obtain ⟨e,m,K',⟨a1,a2⟩,h2,h3⟩ := near_companion hd3 h0 t1 hp hF (hsep w hw) (hsep y hy)
          (hsepO w hw y hy hwy) hall hc hs ho
        have hKK : K' = K := by
          have b1 : (K':ℝ) < K + 1 := by linarith
          have b2 : (K:ℝ) < K' + 1 := by linarith
          have b3 : K' < K + 1 := by exact_mod_cast b1
          have b4 : K < K' + 1 := by exact_mod_cast b2
          omega
        subst hKK
        refine ⟨_,Or.inr ⟨e,m,rfl⟩,fun h => ?_,h2,h3⟩
        rw [h, card_univ, Fintype.card_fin] at hc
        omega
    choose v hv1 hv2 hv3 hv4 using this
    refine recovered_beside hd3 h0 hδ1 hp F (κ := O) (fun y => y.val) (fun y => site (v y)) hXe
      s1 s2 hv4 ?_ s3 hv3
    intro y z hyz
    have hne : y.val ≠ z.val := fun he => hyz (Subtype.ext he)
    obtain ⟨k1,k2⟩ := exact_of_near (x' := F (site (v y))) (y' := F (site (v z))) h0 t2 t3 (hv3 y)
      (hv3 z) (hsepO y y.2 z z.2 hne) t5
      (by rw [F.isometry.dist_eq]; exact exact_gap hd ⟨hK1,hK2⟩ (hv1 y) (hv1 z))
    rw [F.isometry.dist_eq] at k1 k2
    refine ⟨k1,k2,fun hc => ?_⟩
    rcases (h1 y y.2).2 z z.2 hne with h | ⟨h2,h3⟩
    · exact h
    · exfalso
      obtain ⟨S,hS⟩ := hv2 y h2
      obtain ⟨T,hT⟩ := hv2 z h3
      rw [hS,hT] at hc
      exact ho (oddSquare_of_threshold hd1 ((cap_contact_iff hd1 S T).mp hc))

#print axioms complete_three

end ContactProofs.PaperA
