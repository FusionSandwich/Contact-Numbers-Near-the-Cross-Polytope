/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ShortTrim
import ContactProofs.PaperA.CompleteOne

/-! # Reconstruction with no prescribed graph, `2d+1` points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Tol

section general
variable {ι : Type*} [Fintype ι] {d : ℕ} {δ : ℝ} {p : ι → E d} {Y Z : Finset ι}

theorem Weak.below (h : Weak δ p Y) (h0 : 0 ≤ δ) (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    Below (exc p) Y (1 + (2*(Fintype.card ι)^2*δ + Fintype.card ι*δ)) := by
  intro u hu
  have h1 := h u hu
  have h2 := (abs_le.mp (form_close h0 (far_close h0 hp) u)).2
  linarith

theorem below_far (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) {c : ℝ} (h : Below (exc p) Y c) :
    Below (far δ p) Y c := by
  intro u hu
  have h1 := h (fun i => |u i|) fun i hi => by simp [hu i hi]
  rw [nsq_abs] at h1
  exact ((form_le_abs (far_nonneg hp) u).trans (form_mono (far_le hp) fun i => abs_nonneg _)).trans h1

theorem below_mono {A : ι → ι → ℝ} {a b : ℝ} (hab : a ≤ b) (h : Below A Y a) : Below A Y b :=
  fun u hu => (h u hu).trans (mul_le_mul_of_nonneg_right hab (nsq_nonneg u))

theorem rich_mono {A : ι → ι → ℝ} {q : ℕ} {a b : ℝ} (hab : a ≤ b) (h : Rich A Y q b) : Rich A Y q a := by
  obtain ⟨W,h1,h2⟩ := h
  exact ⟨W,h1,fun u hu => ⟨(h2 u hu).1,
    (mul_le_mul_of_nonneg_right hab (nsq_nonneg u)).trans (h2 u hu).2⟩⟩

/-- All points with few missing neighbours are absorbed. -/
theorem absorb_all {o : E d} {τ β : ℝ} (h : Spherical p Y o τ) (hτ : 0 ≤ τ) (h0 : 0 ≤ δ)
    (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (h1 : 2*Fintype.card ι*τ + Fintype.card ι*δ ≤ β) (h2 : 2*τ ≤ β) (h3 : 2*δ ≤ β) (h4 : β ≤ 1/4)
    (hZ : ∀ z ∈ Z, z ∉ Y → (nb δ p Y z).card < Y.card - d) :
    Spherical p Z o (3 * Real.sqrt β) := by
  intro z hz
  have hβ : 0 ≤ β := by linarith
  have hnδ : 0 ≤ (Fintype.card ι : ℝ)*δ := by positivity
  by_cases hzY : z ∈ Y
  · refine (h z hzY).trans ?_
    have h5 : β ≤ Real.sqrt β := Real.le_sqrt_of_sq_le (by nlinarith)
    linarith [Real.sqrt_nonneg β]
  · refine absorb h (h.below hτ) hp (rich_mono (by linarith) (h.rich hτ h0 hp)) h0 h2
      (by linarith) h3 h4 hzY ?_
    convert hZ z hz hzY using 2
    ext j
    simp only [nb, mem_filter]
    constructor
    · rintro ⟨a,b⟩
      exact ⟨a,fun he => hzY (he ▸ a),b⟩
    · rintro ⟨a,_,b⟩
      exact ⟨a,b⟩

/-- A nearly spherical set has at most `2d` points. -/
theorem spherical_card {o : E d} {τ : ℝ} (h : Spherical p Y o τ) (hτ : 0 ≤ τ) (h0 : 0 ≤ δ)
    (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hs : (Fintype.card ι:ℝ)*(4*Fintype.card ι*τ + Fintype.card ι*δ) < 1) : Y.card ≤ 2*d := by
  by_contra! hx
  have hr := h.rich (δ := δ) hτ h0 hp
  have hr' : Rich (far δ p) Y (Y.card - d) (1 - (2*Fintype.card ι*τ + Fintype.card ι*δ)) :=
    rich_mono (by linarith) hr
  have ht := Rich.trace_bound (far_nonneg hp) far_diag hr' (below_far hp (h.below hτ))
  set n := (Fintype.card ι : ℝ)
  have hn : (Y.card:ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ Y)
  have e1 : ((Y.card - d : ℕ):ℝ) = Y.card - d := by
    rw [Nat.cast_sub (by omega)]
  rw [e1] at ht
  have e2 : (2*d+1:ℝ) ≤ Y.card := by exact_mod_cast hx
  have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have a0 : 0 ≤ n*τ := by positivity
  have b0 : 0 ≤ n*δ := by positivity
  have c1 : ((Y.card:ℝ) - d) * (2*n*τ+n*δ) ≤ n*(2*n*τ+n*δ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have c2 : (Y.card - (Y.card - d:ℝ)) * (2*n*τ) ≤ n*(2*n*τ) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

/-- Any cover of the missing pairs of a nearly spherical set is large. -/
theorem spherical_pairs {o : E d} {τ : ℝ} (h : Spherical p Y o τ) (hτ : 0 ≤ τ) (h0 : 0 ≤ δ)
    (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hs : 2*Fintype.card ι*τ + Fintype.card ι*δ < 1) : 2*(Y.card - d) ≤ e2 δ p Y := by
  obtain ⟨W,hW,hWu⟩ := h.rich (δ := δ) hτ h0 hp
  obtain ⟨D,hD⟩ := exists_orientation (missing δ p Y)
  let C := univ.filter fun i => 0 < outdeg D i
  have hcov : ∀ i j, (missing δ p Y).Adj i j → i ∈ C ∨ j ∈ C := by
    intro i j hij
    by_cases h1 : D i j
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,h1⟩⟩⟩)
    · have h2 : D j i := by
        by_contra hc
        exact h1 ((hD.2 i j hij).mpr hc)
      exact Or.inr (mem_filter.mpr ⟨mem_univ _,card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h2⟩⟩⟩)
  have hC : Y.card - d ≤ C.card := by
    by_contra! hx
    obtain ⟨u,huW,hu0,huC⟩ := exists_vanish W C (hx.trans_le hW)
    obtain ⟨huY,huq⟩ := hWu u huW
    have hz : qform (far δ p) u = 0 := by
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      by_cases hi : i ∈ Y
      · by_cases hj : j ∈ Y
        · by_cases ha : (missing δ p Y).Adj i j
          · rcases hcov i j ha with hc | hc
            · rw [huC i hc]; ring
            · rw [huC j hc]; ring
          · rw [far_zero hi hj ha, zero_mul]
        · rw [huY j hj]; ring
      · rw [huY i hi]; ring
    rw [hz] at huq
    have := nsq_pos hu0
    nlinarith
  have hsum : 2 * C.card ≤ e2 δ p Y := by
    have h1 : C.card ≤ ∑ i, outdeg D i := by
      rw [card_filter]
      exact sum_le_sum fun i _ => by split <;> omega
    have h2 : ∑ i, outdeg D i = ∑ i, (univ.filter fun j => D j i).card := by
      simp only [outdeg, card_filter]
      exact sum_comm
    have h3 : ∀ i ∈ Y, outdeg D i + (univ.filter fun j => D j i).card ≤ (nb δ p Y i).card := by
      intro i hi
      rw [← degree_missing hi, ← SimpleGraph.card_neighborFinset_eq_degree, outdeg, ← card_union_of_disjoint]
      · refine card_le_card fun j hj => ?_
        rw [SimpleGraph.mem_neighborFinset]
        rcases mem_union.mp hj with h | h
        · exact hD.1 i j (mem_filter.mp h).2
        · exact (hD.1 j i (mem_filter.mp h).2).symm
      · rw [disjoint_left]
        intro j h4 h5
        have h6 := (mem_filter.mp h4).2
        exact (hD.2 i j (hD.1 i j h6)).mp h6 (mem_filter.mp h5).2
    have h4 : ∀ i ∉ Y, outdeg D i + (univ.filter fun j => D j i).card = 0 := by
      intro i hi
      rw [Nat.add_eq_zero_iff]
      constructor <;> try unfold outdeg
      all_goals rw [card_eq_zero, filter_eq_empty_iff]; intro j _ hj
      · exact hi (hD.1 i j hj).2.1
      · exact hi (hD.1 j i hj).2.2.1
    have h5 : ∑ i, (outdeg D i + (univ.filter fun j => D j i).card) ≤ e2 δ p Y := by
      rw [← sum_subset (subset_univ Y) fun i _ hi => h4 i hi]
      exact sum_le_sum h3
    rw [sum_add_distrib, ← h2] at h5
    omega
  omega

end general

section sets
variable {d : ℕ} {δ : ℝ} {X : Finset (E d)}

theorem sep_val (hX : Separated X) : ∀ i j : X, i ≠ j → 1 ≤ dist i.val j.val :=
  fun i j h => hX i.2 j.2 fun he => h (Subtype.ext he)

theorem missing_count (δ : ℝ) (X : Finset (E d)) :
    e2 δ (Subtype.val : X → E d) univ + 2*shortPairs δ X ≤ X.card*X.card - X.card := by
  have h1 : e2 δ (Subtype.val : X → E d) univ ≤
      (X.offDiag.filter fun a => ¬ dist a.1 a.2 ^ 2 ≤ 1 + δ).card := by
    have h2 : e2 δ (Subtype.val : X → E d) univ =
        ((univ : Finset (X × X)).filter fun a => a.1 ≠ a.2 ∧ 1 + δ < dist a.1.val a.2.val ^ 2).card := by
      rw [card_filter, ← univ_product_univ, sum_product]
      unfold e2 nb
      refine sum_congr rfl fun i _ => ?_
      simp only [card_filter]
      exact sum_congr rfl fun j _ => by congr
    rw [h2]
    refine card_le_card_of_injOn (fun a => (a.1.val,a.2.val)) ?_ ?_
    · intro a ha
      obtain ⟨_,h3,h4⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨a.1.2,a.2.2,fun he => h3 (Subtype.ext he)⟩,not_le.mpr h4⟩
    · rintro ⟨a,b⟩ _ ⟨a',b'⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
  have h2 := card_filter_add_card_filter_not (s := X.offDiag) (fun a => dist a.1 a.2 ^ 2 ≤ 1 + δ)
  rw [offDiag_card] at h2
  unfold shortPairs
  omega

theorem shortPairs_mono {δ' : ℝ} (h : δ ≤ δ') : shortPairs δ X ≤ shortPairs δ' X := by
  unfold shortPairs
  refine Nat.div_le_div_right (card_le_card fun a ha => ?_)
  obtain ⟨h1,h2⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨h1,h2.trans (by linarith)⟩

/-- If the count does not grow with the tolerance, the short pairs are the same. -/
theorem same_pairs {δ' : ℝ} (h : δ ≤ δ') (hc : shortPairs δ' X ≤ shortPairs δ X) {x y : E d}
    (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y) (hs : dist x y ^ 2 ≤ 1 + δ') : dist x y ^ 2 ≤ 1 + δ := by
  by_contra hf
  let A := X.offDiag.filter fun a => dist a.1 a.2 ^ 2 ≤ 1 + δ
  let B := X.offDiag.filter fun a => dist a.1 a.2 ^ 2 ≤ 1 + δ'
  have h1 : A ∪ {(x,y),(y,x)} ⊆ B := by
    refine union_subset (fun a ha => ?_) (fun a ha => ?_)
    · obtain ⟨h1,h2⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨h1,h2.trans (by linarith)⟩
    · rcases mem_insert.mp ha with rfl | ha
      · exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hx,hy,hne⟩,hs⟩
      · rw [mem_singleton.mp ha]
        exact mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hx,hne.symm⟩,by simpa [dist_comm] using hs⟩
  have h2 : Disjoint A {(x,y),(y,x)} := by
    rw [disjoint_left]
    intro a ha hb
    have h3 := (mem_filter.mp ha).2
    rcases mem_insert.mp hb with rfl | hb
    · exact hf h3
    · rw [mem_singleton.mp hb] at h3
      exact hf (by simpa [dist_comm] using h3)
  have h3 := card_le_card h1
  rw [card_union_of_disjoint h2, card_pair (by simp [hne])] at h3
  have : A.card/2 + 1 ≤ B.card/2 := by omega
  have h4 : shortPairs δ' X = B.card/2 := rfl
  have h5 : shortPairs δ X = A.card/2 := rfl
  omega

theorem motif_down {δ' : ℝ} (h : δ ≤ δ') (hX : Separated X) (hc : shortPairs δ' X ≤ shortPairs δ X)
    {q : Fin d → Bool → E d} (hq : Motif δ' q) (hsub : points q ⊆ X) : Motif δ q := by
  refine ⟨hq.1,fun i j s t hij => ⟨(hq.2 i j s t hij).1,?_⟩⟩
  refine same_pairs h hc (hsub (mem_points.mpr ⟨i,s,rfl⟩)) (hsub (mem_points.mpr ⟨j,t,rfl⟩)) ?_
    (hq.2 i j s t hij).2
  intro he
  have := (hq.2 i j s t hij).1
  rw [he, dist_self] at this
  linarith

/-- The motif from a nearly spherical set of `2d` points. -/
theorem motif_of_spherical (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hX : Separated X) {Y : Finset X} {o : E d} {τ γ : ℝ}
    (hY : Y.card = 2*d) (h : Spherical (Subtype.val : X → E d) Y o τ) (hτ : 0 ≤ τ)
    (h1 : 2*X.card*τ + X.card*δ ≤ γ) (hγ : 80*(d^2*γ) ≤ 1) (hδγ : δ ≤ 5*(d*γ)) :
    ∃ q : Fin d → Bool → E d, Motif (5*(d*γ)) q ∧ points q ⊆ X := by
  have hn : Fintype.card X = X.card := Fintype.card_coe X
  have h2 : (0:ℝ) ≤ X.card*δ := by positivity
  have h3 : (0:ℝ) ≤ 2*X.card*τ := by positivity
  have hb := h.below hτ
  have hr := h.rich hτ h0 (sep_val hX)
  rw [hn] at hb hr
  have hY' : Y.card - d = d := by omega
  rw [hY'] at hr
  obtain ⟨q,hq1,hq2⟩ := motif_of_form hd h0 (sep_val hX) hY (γ := γ) (by linarith) hγ hδγ
    (below_mono (by linarith) hb) (rich_mono (by linarith) hr)
  refine ⟨q,hq1,fun x hx => ?_⟩
  obtain ⟨i,b,rfl⟩ := mem_points.mp hx
  obtain ⟨k,_,hk⟩ := hq2 i b
  rw [hk]; exact k.2

end sets

section one
variable {d : ℕ} {δ : ℝ} {X : Finset (E d)}

/-- Some `2d` points form a motif, `n = 2d+1`. -/
theorem find_one (hd : 6 ≤ d) (h0 : 0 < δ) (hδ : (2*d+1)^7*δ ≤ 1/10^4) (hX : Separated X)
    (hn : X.card = 2*d+1) (hc : 2*d^2-d ≤ shortPairs δ X) :
    ∃ q : Fin d → Bool → E d, Motif (5*(d*(7*(2*d+1)^3*δ))) q ∧ points q ⊆ X := by
  obtain ⟨p,hpv⟩ : ∃ p : X → E d, p = Subtype.val := ⟨_,rfl⟩
  have hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j) := by rw [hpv]; exact sep_val hX
  have hcard : Fintype.card X = 2*d+1 := by rw [Fintype.card_coe, hn]
  have hcR : ((Fintype.card X : ℕ):ℝ) = 2*d+1 := by rw [hcard]; push_cast; ring
  have hXR : (X.card:ℝ) = 2*d+1 := by rw [hn]; push_cast; ring
  set N : ℝ := 2*d+1 with hN
  have hdR : (6:ℝ) ≤ d := by exact_mod_cast hd
  have hN13 : 13 ≤ N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have pw : ∀ k, k ≤ 7 → N^k*δ ≤ 1/10^4 := fun k hk =>
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hN1 hk) h0.le).trans hδ
  have hNδ : N*δ < 1 := by have := pw 1 (by norm_num); rw [pow_one] at this; linarith
  have hnδ : (Fintype.card X:ℝ)*δ < 1 := by rw [hcR]; exact hNδ
  have hn2 : 2 < Fintype.card X := by omega
  have he : e2 δ p univ ≤ 4*d := by
    have h1 := missing_count δ X
    rw [hn] at h1
    have h2 : (2*d+1)*(2*d+1) - (2*d+1) = 4*d^2 + 2*d := by
      have : (2*d+1)*(2*d+1) = 4*d^2+2*d + (2*d+1) := by ring
      omega
    rw [h2] at h1
    have h3 : d ≤ 2*d^2 := by nlinarith
    rw [← hpv] at h1
    omega
  let τ := 2*N^2*δ + N*δ
  have hτ0 : 0 ≤ τ := by positivity
  have hτ : ∀ Y : Finset X, d + 2 ≤ Y.card → Weak δ p Y → ∃ o, Spherical p Y o τ := by
    intro Y hY hw
    have h1 := hw.below h0.le hp
    rw [hcR] at h1
    exact spherical_of_below hp hY h1
  -- a weak set with 2d points suffices
  have hfin : ∀ Y : Finset X, Y.card = 2*d → Weak δ p Y →
      ∃ q : Fin d → Bool → E d, Motif (5*(d*(7*N^3*δ))) q ∧ points q ⊆ X := by
    intro Y hY hw
    obtain ⟨o,ho⟩ := hτ Y (by omega) hw
    have hN3 : 0 ≤ N^3*δ := by positivity
    refine motif_of_spherical (by omega) h0.le hX hY (hpv ▸ ho) hτ0 ?_ ?_ ?_
    · rw [hXR]
      have h1 : N*δ ≤ N^3*δ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg N]) h0.le
      have h2 : N^2*δ ≤ N^3*δ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg N]) h0.le
      simp only [τ]; nlinarith
    · have h1 := pw 5 (by norm_num)
      have h2 : (d:ℝ)^2 ≤ N^2/4 := by rw [hN]; nlinarith
      have h3 : (d:ℝ)^2*(N^3*δ) ≤ N^2/4*(N^3*δ) := mul_le_mul_of_nonneg_right h2 hN3
      nlinarith
    · have h1 : 1*δ ≤ N^3*δ := mul_le_mul_of_nonneg_right (one_le_pow₀ hN1) h0.le
      have h3 : 1*(N^3*δ) ≤ d*(N^3*δ) := mul_le_mul_of_nonneg_right (by linarith) hN3
      linarith
  obtain ⟨Y,_,hYc,hYw⟩ := trim h0 hp hn2 hnδ (s := 2*d-2) (by omega) 3 univ
    (by rw [card_univ]; omega) (by omega)
  by_cases hz : ∃ z, 4 ≤ (nb δ p univ z).card
  · obtain ⟨z,hz⟩ := hz
    have h1 : e2 δ p (univ.erase z) + 2*(nb δ p univ z).card = e2 δ p univ := by
      convert e2_erase (δ := δ) (p := p) (mem_univ z)
    have h2 : (univ.erase z).card = 2*d := by rw [card_erase_of_mem (mem_univ z), card_univ]; omega
    refine hfin _ h2 ?_
    by_contra hs
    have := strong_edges h0 hp hn2 hnδ hs
    omega
  · push Not at hz
    exfalso
    obtain ⟨o,ho⟩ := hτ Y (by omega) hYw
    let β := 7*N^3*δ
    have hβ0 : 0 ≤ β := by positivity
    have h1 : N*δ ≤ N^3*δ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg N]) h0.le
    have h2 : N^2*δ ≤ N^3*δ := mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg N]) h0.le
    have h3 : 1*δ ≤ N^3*δ := mul_le_mul_of_nonneg_right (one_le_pow₀ hN1) h0.le
    have h4 := pw 3 (by norm_num)
    have hall : Spherical p univ o (3*Real.sqrt β) := by
      refine absorb_all ho hτ0 h0.le hp ?_ ?_ ?_ ?_ fun z _ _ => ?_
      · rw [hcR]; simp only [τ, β]; nlinarith
      · simp only [τ, β]; linarith
      · simp only [β]; linarith
      · simp only [β]; linarith
      · have h5 : nb δ p Y z ⊆ nb δ p univ z := fun j hj =>
          mem_nb.mpr ⟨mem_univ _,(mem_nb.mp hj).2⟩
        have := card_le_card h5
        have := hz z
        omega
    set s := Real.sqrt β
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    have hss : s^2 = β := Real.sq_sqrt hβ0
    have hs : N^2*s ≤ 27/1000 := by
      refine (pow_le_pow_iff_left₀ (by positivity) (by norm_num) two_ne_zero).mp ?_
      have : (N^2*s)^2 = 7*(N^7*δ) := by rw [mul_pow, hss]; simp only [β]; ring
      rw [this]; norm_num at hδ ⊢; linarith
    have h5 := pw 2 (by norm_num)
    have := spherical_card (δ := δ) hall (by positivity) h0.le hp (by rw [hcR]; nlinarith)
    rw [card_univ] at this
    omega

/-- Theorem `th:robust` (1). -/
theorem robust_one (hd : 6 ≤ d) (h0 : 0 ≤ δ) (hδ : δ ≤ 1/(10^4*(2*d+1)^7)) (hX : Separated X)
    (hn : X.card = 2*d+1) (hc : 2*d^2-d ≤ shortPairs δ X) :
    shortPairs δ X = 2*d^2-d ∧ Recovered δ (51*d*δ) X ∧
      ∃ q : Fin d → Bool → E d, Motif δ q ∧ points q ⊆ X := by
  have hdR : (6:ℝ) ≤ d := by exact_mod_cast hd
  set D : ℝ := 1/(10^4*(2*d+1)^7) with hD
  have hD0 : 0 < D := by positivity
  have hDe : (2*(d:ℝ)+1)^7*D = 1/10^4 := by rw [hD]; field_simp
  obtain ⟨q,hq,hsub⟩ := find_one hd hD0 hDe.le hX hn (hc.trans (shortPairs_mono hδ))
  set N : ℝ := 2*d+1 with hN
  have hN1 : 1 ≤ N := by linarith
  set δ' := 5*((d:ℝ)*(7*N^3*D)) with hδ'
  have hN3 : D ≤ N^3*D := le_mul_of_one_le_left hD0.le (one_le_pow₀ hN1)
  have hDδ : D ≤ δ' := by
    have h3 : 1*(N^3*D) ≤ d*(N^3*D) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    rw [hδ']; nlinarith
  have hsmall : δ' * d * d ≤ 1/1000 := by
    have h1 : (d:ℝ)^3 ≤ N^3/8 := by
      have : (d:ℝ) ≤ N/2 := by rw [hN]; linarith
      calc (d:ℝ)^3 ≤ (N/2)^3 := pow_le_pow_left₀ (by linarith) this 3
        _ = _ := by ring
    have h2 : δ'*d*d = 35*(d:ℝ)^3*(N^3*D) := by rw [hδ']; ring
    rw [h2]
    have h3 : (d:ℝ)^3*(N^3*D) ≤ N^3/8*(N^3*D) := mul_le_mul_of_nonneg_right h1 (by positivity)
    have h4 : 13*(N^6*D) ≤ N*(N^6*D) := mul_le_mul_of_nonneg_right (by rw [hN]; linarith) (by positivity)
    have h5 : N*(N^6*D) = 1/10^4 := by rw [← hDe]; ring
    nlinarith
  have h1 := (complete_one (by omega) (hD0.le.trans hDδ) hsmall hq hX hn hsub).1
  have hle := hδ.trans hDδ
  have hq' := motif_down hle hX (h1.trans hc) hq hsub
  have hsmall' : δ*d*d ≤ 1/1000 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle (by linarith)) (by linarith)).trans hsmall
  obtain ⟨h2,h3⟩ := complete_one (by omega) h0 hsmall' hq' hX hn hsub
  exact ⟨le_antisymm h2 hc,h3 (le_antisymm h2 hc),q,hq',hsub⟩

end one

#print axioms robust_one

end ContactProofs.PaperA.Tol
