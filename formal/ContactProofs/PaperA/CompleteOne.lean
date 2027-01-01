/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Recovered
import ContactProofs.PaperA.FirstValue

/-! # Theorem `th:complete` for one added point -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {δ : ℝ} {p : Fin d → Bool → E d}

theorem small_tolerance (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : δ * d * d ≤ 1/1000) :
    0 < Real.sqrt d ∧ Real.sqrt d * Real.sqrt d = d ∧ 1 ≤ Real.sqrt d ∧ Real.sqrt d ≤ d ∧
    (d:ℝ) * δ ≤ 1/3000 ∧ δ ≤ 1/9000 ∧ δ ≤ 1/(2*d) ∧ Real.sqrt d * δ ≤ 1/3000 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]; linarith
  have h2 : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt (by linarith)
  have h3 : (d:ℝ) * δ ≤ 1/3000 := by nlinarith [mul_nonneg h0 (show (0:ℝ) ≤ d by linarith)]
  have h4 : Real.sqrt d ≤ d := by nlinarith
  refine ⟨by linarith,h2,h1,h4,h3,by nlinarith,?_,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith
  · exact (mul_le_mul_of_nonneg_right h4 h0).trans h3

/-- The scaled coordinates of an added point in the frame of the cross-polytope. -/
theorem framed (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : δ * d * d ≤ 1/1000) {F : E d ≃ᵢ E d}
    (hF : ∀ i b, dist (p i b) (F (vertex (i,b))) ≤ 3 * Real.sqrt d * δ) {w : E d}
    (h1 : ∀ i b, 1 ≤ dist w (p i b)) (hc : ∃ i b, dist w (p i b) ^ 2 ≤ 1 + δ) :
    ∃ W : Fin d → ℝ, F (site W) = w ∧ Beside W (((∑ i, W i ^ 2) - 1)/2) (16*(Real.sqrt d*δ))
      (fun i b => dist w (p i b) ^ 2 ≤ 1 + δ) := by
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := small_tolerance hd h0 hδ
  obtain ⟨W,hW⟩ := site_surjective (F.symm w)
  have hW' : F (site W) = w := by rw [hW]; exact F.apply_symm_apply w
  have hdist : ∀ i b, dist (site W) (F.symm (p i b)) = dist w (p i b) := fun i b => by
    rw [hW]; exact F.symm.isometry.dist_eq _ _
  have h := beside (δ := δ) (η := 3 * Real.sqrt d * δ) h0 (by linarith) (by positivity)
    (by linarith) (p := fun i b => F.symm (p i b)) (fun i b => by
      rw [← F.isometry.dist_eq, F.apply_symm_apply]; exact hF i b) W
    (fun i b => by rw [hdist]; exact h1 i b) (by simpa only [hdist] using hc)
  simp only [hdist] at h
  have hle : 5*(3 * Real.sqrt d * δ) + δ ≤ 16*(Real.sqrt d*δ) := by
    have : δ ≤ Real.sqrt d * δ := le_mul_of_one_le_left h0 g3
    linarith
  exact ⟨W,hW',h.eq,fun i => (h.le i).trans (by linarith),fun i b hs => by linarith [h.ge i b hs]⟩

/-- Axes with an end short to `w`. -/
def axesTo (δ : ℝ) (p : Fin d → Bool → E d) (w : E d) : Finset (Fin d) :=
  univ.filter fun i => ∃ b, dist w (p i b) ^ 2 ≤ 1 + δ

theorem one_end_only (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : δ * d * d ≤ 1/1000) (hp : Motif δ p) {w : E d}
    (h1 : ∀ i b, 1 ≤ dist w (p i b)) (i : Fin d) {b c : Bool} (hb : dist w (p i b) ^ 2 ≤ 1 + δ)
    (hc : dist w (p i c) ^ 2 ≤ 1 + δ) : b = c := by
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := small_tolerance hd h0 hδ
  obtain ⟨F,hF⟩ := motif_frame hd h0 g7 p hp
  obtain ⟨W,_,hW⟩ := framed hd h0 hδ hF h1 ⟨i,b,hb⟩
  have key : ¬ (dist w (p i true) ^ 2 ≤ 1 + δ ∧ dist w (p i false) ^ 2 ≤ 1 + δ) := fun h =>
    hW.one_end g1 g2 (by positivity) (by
      have : Real.sqrt d * (16*(Real.sqrt d*δ)) = 16*(d*δ) := by rw [← g2]; ring_nf; rw [Real.sqrt_sq g1.le]
      linarith) g3 i h.1 h.2
  cases b <;> cases c
  · rfl
  · exact absurd ⟨hc,hb⟩ key
  · exact absurd ⟨hb,hc⟩ key
  · rfl

theorem shortTo_points (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : δ * d * d ≤ 1/1000) (hp : Motif δ p)
    {w : E d} (h1 : ∀ i b, 1 ≤ dist w (p i b)) :
    (shortTo δ (points p) w).card = (axesTo δ p w).card := by
  symm
  have hch : ∀ i ∈ axesTo δ p w, ∃ b, dist w (p i b) ^ 2 ≤ 1 + δ := fun i hi => (mem_filter.mp hi).2
  choose! b hb using hch
  refine card_bij (fun i _ => p i (b i)) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_points.mpr ⟨i,b i,rfl⟩,hb i hi⟩
  · intro i _ j _ he
    have := hp.injective (a₁ := (i,b i)) (a₂ := (j,b j)) he
    exact (Prod.mk.inj this).1
  · intro y hy
    obtain ⟨h2,h3⟩ := mem_filter.mp hy
    obtain ⟨i,c,rfl⟩ := mem_points.mp h2
    have hi : i ∈ axesTo δ p w := mem_filter.mpr ⟨mem_univ _,c,h3⟩
    exact ⟨i,hi,by rw [one_end_only hd h0 hδ hp h1 i (hb i hi) h3]⟩

theorem axes_le (w : E d) : (axesTo δ p w).card ≤ d := by
  simpa using card_le_univ (axesTo δ p w)

theorem points_card (hp : Motif δ p) : (points p).card = 2*d := by
  unfold points
  rw [card_image_of_injective _ hp.injective]
  simp [mul_comm]

/-- A point short to every axis is near a cap, with the same incidences. -/
theorem near_cap (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : δ * d * d ≤ 1/1000) (hp : Motif δ p)
    {F : E d ≃ᵢ E d} (hF : ∀ i b, dist (p i b) (F (vertex (i,b))) ≤ 3 * Real.sqrt d * δ) {w : E d}
    (h1 : ∀ i b, 1 ≤ dist w (p i b)) (hall : axesTo δ p w = univ) :
    ∃ (W : Fin d → ℝ) (S : Finset (Fin d)), F (site W) = w ∧
      (∀ i b, dist w (p i b) ^ 2 ≤ 1 + δ ↔ (b = false ↔ i ∈ S)) ∧
      |((∑ i, W i ^ 2) - 1)/2 - capUnit d| ≤ 48*(Real.sqrt d*δ) ∧
      (∀ i, |W i - capVector S i| ≤ 64*(Real.sqrt d*δ)) ∧ dist w (F (cap S)) ≤ 51*(d*δ) ∧
      ∀ i b, 1 ≤ dist (cap S) (vertex (i,b)) ∧
        (dist w (p i b) ^ 2 ≤ 1 + δ ↔ dist (cap S) (vertex (i,b)) = 1) := by
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := small_tolerance hd h0 hδ
  have hch : ∀ i, ∃ b, dist w (p i b) ^ 2 ≤ 1 + δ := fun i => by
    have : i ∈ axesTo δ p w := by rw [hall]; exact mem_univ i
    exact (mem_filter.mp this).2
  choose σ hσ using hch
  have i0 : Fin d := ⟨0,by omega⟩
  obtain ⟨W,hWw,hW⟩ := framed hd h0 hδ hF h1 ⟨i0,σ i0,hσ i0⟩
  let S := univ.filter fun i => σ i = false
  have hS : ∀ i b, dist w (p i b) ^ 2 ≤ 1 + δ ↔ (b = false ↔ i ∈ S) := by
    intro i b
    have : i ∈ S ↔ σ i = false := by simp [S]
    rw [this]
    constructor
    · intro h
      rw [one_end_only hd h0 hδ hp h1 i h (hσ i)]
    · intro h
      have : b = σ i := by
        cases b <;> cases hh : σ i <;> simp_all
      rw [this]; exact hσ i
  have hβa : 16*(Real.sqrt d*δ) ≤ ((∑ i, W i ^ 2) - 1)/2 := by
    have h2 := hW.low g1 g2 (by positivity) (by
      have : Real.sqrt d * (16*(Real.sqrt d*δ)) = 16*(d*δ) := by rw [← g2]; ring_nf; rw [Real.sqrt_sq g1.le]
      linarith) g3
    by_contra! hx
    have h3 : 2*Real.sqrt d*(((∑ i, W i ^ 2) - 1)/2) ≤ 2*Real.sqrt d*(16*(Real.sqrt d*δ)) := by
      gcongr
    have h4 : 2*Real.sqrt d*(16*(Real.sqrt d*δ)) = 32*(d*δ) := by
      rw [← g2]; ring_nf; rw [Real.sqrt_sq g1.le]
    linarith
  obtain ⟨h2,h3⟩ := hW.cap_near hd (by positivity) hβa σ hσ
  have h4 : ∀ i, |W i - capVector S i| ≤ 64*(Real.sqrt d*δ) := by
    intro i
    have h5 := h3 i
    have : |W i - capVector S i| = |sgn (σ i) * W i - capUnit d| := by
      unfold capVector
      cases hh : σ i
      · rw [if_pos (by simp [S, hh]), sgn_false, ← abs_neg]; congr 1; ring
      · rw [if_neg (by simp [S, hh]), sgn_true]; congr 1; ring
    rw [this]
    linarith
  refine ⟨W,S,hWw,hS,by linarith,h4,?_,?_⟩
  · rw [← hWw, F.isometry.dist_eq]
    have h5 : dist (site W) (cap S) ^ 2 ≤ (51*(d*δ))^2 := by
      unfold cap
      rw [site_dist_sq]
      have h6 : ∑ i, (W i - capVector S i)^2 ≤ d*(64*(Real.sqrt d*δ))^2 := by
        calc _ ≤ ∑ _i : Fin d, (64*(Real.sqrt d*δ))^2 := sum_le_sum fun i _ => by
              rw [← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (h4 i) 2
          _ = _ := by simp
      have h7 : d*(64*(Real.sqrt d*δ))^2 = 4096*(d*δ)^2 := by
        linear_combination 4096*d*δ^2*g2
      nlinarith [sq_nonneg (d*δ)]
    exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp h5
  · intro i b
    have hd1 : 1 ≤ d := by omega
    have hu := unit_pos hd1
    have h5 := cap_axis hd1 S i
    rw [sep_sq, contact_sq, hS]
    cases b
    · rw [vertex_false, h5.2]
      by_cases hi : i ∈ S
      · rw [if_pos hi]; exact ⟨le_refl _,by simp [hi]⟩
      · rw [if_neg hi]
        exact ⟨by linarith,iff_of_false (by simp [hi]) fun he => by linarith⟩
    · rw [vertex_true, h5.1]
      by_cases hi : i ∈ S
      · rw [if_pos hi]
        exact ⟨by linarith,iff_of_false (by simp [hi]) fun he => by linarith⟩
      · rw [if_neg hi]; exact ⟨le_refl _,by simp [hi]⟩

/-- Theorem `th:complete` for one added point. -/
theorem complete_one (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : δ * d * d ≤ 1/1000) (hp : Motif δ p)
    {X : Finset (E d)} (hX : Separated X) (hn : X.card = 2*d+1) (hP : points p ⊆ X) :
    shortPairs δ X ≤ 2*d^2 - d ∧ (shortPairs δ X = 2*d^2 - d → Recovered δ (51*d*δ) X) := by
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := small_tolerance hd h0 hδ
  have hdiff : (X \ points p).card = 1 := by
    rw [card_sdiff_of_subset hP, hn, points_card hp]; omega
  obtain ⟨w,hw⟩ := card_eq_one.mp hdiff
  have hwm : w ∈ X \ points p := by rw [hw]; exact mem_singleton_self w
  obtain ⟨hwX,hwP⟩ := mem_sdiff.mp hwm
  have hXe : X = insert w (points p) := by
    rw [← sdiff_union_of_subset hP, hw]; rfl
  have h1 : ∀ i b, 1 ≤ dist w (p i b) := fun i b =>
    hX hwX (hP (mem_points.mpr ⟨i,b,rfl⟩)) fun he => hwP (mem_points.mpr ⟨i,b,he⟩)
  have hcount : shortPairs δ X = shortPairs δ (points p) + (axesTo δ p w).card := by
    rw [hXe, shortPairs_insert _ hwP, shortTo_points hd h0 hδ hp h1]
  have hmot := shortPairs_motif hd h0 hδ hp
  have hle := axes_le (δ := δ) (p := p) w
  have hsq : 2*d*(d-1) + d = 2*d^2 - d := by
    obtain ⟨a,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
    have : 2*(a+1)^2 = 2*(a+1)*a + (a+1) + (a+1) := by ring
    simp only [Nat.add_sub_cancel]
    omega
  refine ⟨by omega,fun heq => ?_⟩
  have hall : axesTo δ p w = univ := by
    rw [← card_eq_iff_eq_univ, Fintype.card_fin]
    omega
  obtain ⟨F,hF⟩ := motif_frame hd h0 g7 p hp
  obtain ⟨W,S,hW,_,_,_,h2,h3⟩ := near_cap hd h0 hδ hp hF h1 hall
  refine recovered_beside hd h0 hδ hp F (κ := Unit) (fun _ => w) (fun _ => cap S) ?_
    (fun _ => h1) (fun k l h => absurd rfl h) (fun _ => h3) (fun k l h => absurd rfl h)
    (fun i b => (hF i b).trans ?_) fun _ => by linarith
  · rw [hXe]; ext y; simp [or_comm]
  · have : Real.sqrt d * δ ≤ d*δ := by gcongr
    have : 0 ≤ d*δ := by positivity
    linarith

#print axioms complete_one

end ContactProofs.PaperA
