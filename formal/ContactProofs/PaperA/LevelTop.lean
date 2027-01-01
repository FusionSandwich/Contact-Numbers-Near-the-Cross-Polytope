/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelFloor

/-! # Reduced matrices with twice as many vertices as their level

No reduced matrix at level `r ≥ 28` with `2r` vertices has at most `5r-6` edges. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ}

/-! ### Rows -/

/-- Neighbors with squared weights of sum above one give a negative star. -/
theorem Level.star (h : Level r T) (h1 : ∀ i, T i i = 1) (i : ι) (S : Finset ι)
    (hS : S ⊆ nb T i) (hc : 1 < ∑ j ∈ S, T i j ^ 2) :
    ∃ K ⊆ insert i S, K.Nonempty ∧ r ≤ (bd T K).card := by
  have hi : i ∉ S := fun hm => (mem_nb.mp (hS hm)).1 rfl
  let z : ι → ℝ := fun j => if j = i then 1 else if j ∈ S then -T i j else 0
  refine h.boundary (z := z) (fun j hj => ?_) ?_
  · simp only [mem_insert,not_or] at hj
    simp [z,hj.1,hj.2]
  · have hz0 (j : ι) : 0 ≤ z j := by
      simp only [z]
      split
      · exact zero_le_one
      · split
        · rename_i h2 h3
          have := h.off i j (Ne.symm h2); linarith
        · exact le_rfl
    have hv (j : ι) (hj : j ∈ S) : (T *ᵥ z) j ≤ 0 := by
      have hji : j ≠ i := fun he => hi (he ▸ hj)
      have e : (T *ᵥ z) j = T j j * z j + ∑ k ∈ univ.erase j, T j k * z k :=
        (add_sum_erase univ (fun k => T j k * z k) (mem_univ j)).symm
      have e2 : ∑ k ∈ univ.erase j, T j k * z k ≤ T j i * z i := by
        rw [← add_sum_erase _ _ (mem_erase.mpr ⟨hji.symm,mem_univ i⟩)]
        refine add_le_of_nonpos_right (sum_nonpos fun k hk => ?_)
        exact mul_nonpos_of_nonpos_of_nonneg
          (h.off _ _ (mem_erase.mp (mem_erase.mp hk).2).1.symm) (hz0 k)
      have e3 : z j = -T i j := by simp [z,hji,hj]
      have e4 : z i = 1 := by simp [z]
      rw [e,h1,e3]
      rw [e4,h.symm j i] at e2
      linarith
    have hvi : (T *ᵥ z) i = 1 - ∑ j ∈ S, T i j ^ 2 := by
      have e : (T *ᵥ z) i = T i i * z i + ∑ k ∈ univ.erase i, T i k * z k :=
        (add_sum_erase univ (fun k => T i k * z k) (mem_univ i)).symm
      have e2 : ∑ k ∈ univ.erase i, T i k * z k = -∑ j ∈ S, T i j ^ 2 := by
        rw [← sum_neg_distrib,← sum_subset (s₁ := S) (fun j hj =>
          mem_erase.mpr ⟨fun he => hi (by rw [← he]; exact hj),mem_univ _⟩)]
        · refine sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := fun he => hi (he ▸ hj)
          simp only [z,hji,hj,if_true,if_false]
          ring
        · intro j hj hjS
          have hji : j ≠ i := (mem_erase.mp hj).1
          simp [z,hji,hjS]
      rw [e,e2,h1]
      simp only [z,if_true]
      ring
    have e : pair T z z = z i * (T *ᵥ z) i + ∑ k ∈ univ.erase i, z k * (T *ᵥ z) k :=
      (add_sum_erase univ (fun k => z k * (T *ᵥ z) k) (mem_univ i)).symm
    have e2 : ∑ k ∈ univ.erase i, z k * (T *ᵥ z) k ≤ 0 := by
      refine sum_nonpos fun k hk => ?_
      by_cases hkS : k ∈ S
      · exact mul_nonpos_of_nonneg_of_nonpos (hz0 k) (hv k hkS)
      · have : z k = 0 := by simp [z,(mem_erase.mp hk).1,hkS]
        rw [this,zero_mul]
    have e3 : z i = 1 := by simp [z]
    rw [e,e3,hvi]
    linarith

/-- The degree sum of a set, with inner edges counted once, plus the bound `h`. -/
def outdeg (T : Matrix ι ι ℝ) (A : Finset ι) : ℕ :=
  ∑ i ∈ A, ((nb T i).filter fun j => j ∉ A).card

theorem outdeg_add (A : Finset ι) :
    outdeg T A + ∑ i ∈ A, ((nb T i).filter fun j => j ∈ A).card = ∑ i ∈ A, deg T i := by
  rw [outdeg,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm]
  exact card_filter_add_card_filter_not (s := nb T i) (p := fun j => j ∈ A)

/-- If every set of `q ≤ 5` vertices has at most `5q+h` outgoing edges, the five largest squared
weights in a row have sum at most one. -/
theorem Level.control (h : Level r T) (h1 : ∀ i, T i i = 1) (hr : 26 ≤ r) {e : ℕ} (he : e ≤ 4)
    (hout : ∀ A : Finset ι, A.card ≤ 5 → outdeg T A ≤ 5*A.card + e) {i : ι}
    (hi : deg T i + e ≤ 10) (S : Finset ι) (hS : S ⊆ nb T i) (hS5 : S.card ≤ 5) :
    ∑ j ∈ S, T i j ^ 2 ≤ 1 := by
  by_contra! hc
  obtain ⟨K,hK,⟨k,hk⟩,hb⟩ := h.star h1 i S hS hc
  let A := K.erase i
  have hAS : A ⊆ S := fun j hj => by
    obtain ⟨h1,h2⟩ := mem_erase.mp hj
    exact (mem_insert.mp (hK h2)).resolve_left h1
  have hAi : i ∉ A := notMem_erase _ _
  have hA5 : A.card ≤ 5 := (card_le_card hAS).trans hS5
  have hadj (j : ι) (hj : j ∈ A) : i ∈ (nb T j).filter fun k => k ∉ A := by
    have := mem_nb.mp (hS (hAS hj))
    exact mem_filter.mpr ⟨mem_nb.mpr ⟨this.1.symm,by rw [h.symm]; exact this.2⟩,hAi⟩
  have hsum : ∑ j ∈ A, (((nb T j).filter fun k => k ∉ A).erase i).card + A.card = outdeg T A := by
    rw [outdeg,card_eq_sum_ones,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [card_erase_of_mem (hadj j hj)]
    have := card_pos.mpr ⟨i,hadj j hj⟩
    omega
  have ho := hout A hA5
  have hU : (A.biUnion fun j => ((nb T j).filter fun k => k ∉ A).erase i).card ≤
      ∑ j ∈ A, (((nb T j).filter fun k => k ∉ A).erase i).card := card_biUnion_le
  by_cases hiK : i ∈ K
  · have hKA : K = insert i A := (insert_erase hiK).symm
    have hsub : bd T K ⊆ (nb T i \ A) ∪
        A.biUnion fun j => ((nb T j).filter fun k => k ∉ A).erase i := by
      intro l hl
      obtain ⟨hlK,j,hj,hT⟩ := mem_bd.mp hl
      rw [hKA,mem_insert,not_or] at hlK
      rcases mem_insert.mp (hKA ▸ hj) with rfl | hj
      · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_nb.mpr ⟨hlK.1,hT⟩,hlK.2⟩)
      · refine mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_erase.mpr ⟨hlK.1,
          mem_filter.mpr ⟨mem_nb.mpr ⟨fun he => hlK.2 (he ▸ hj),hT⟩,hlK.2⟩⟩⟩)
    have hc1 := (card_le_card hsub).trans (card_union_le _ _)
    have hc2 : (nb T i \ A).card + A.card = deg T i := by
      rw [deg_eq]; exact card_sdiff_add_card_eq_card (hAS.trans hS)
    omega
  · have hKA : K = A := (erase_eq_of_notMem hiK).symm
    have hsub : bd T K ⊆ insert i (A.biUnion fun j =>
        ((nb T j).filter fun k => k ∉ A).erase i) := by
      intro l hl
      obtain ⟨hlK,j,hj,hT⟩ := mem_bd.mp hl
      rw [hKA] at hlK hj
      by_cases hli : l = i
      · exact mem_insert.mpr (Or.inl hli)
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,mem_erase.mpr ⟨hli,
          mem_filter.mpr ⟨mem_nb.mpr ⟨fun he => hlK (he ▸ hj),hT⟩,hlK⟩⟩⟩)
    have hc1 := (card_le_card hsub).trans (card_insert_le _ _)
    have hpos : 0 < A.card := card_pos.mpr ⟨k,hKA ▸ hk⟩
    omega

/-- Some `q` entries of a finite family are at most average. -/
theorem small_part {α : Type*} (w : α → ℝ) (q : ℕ) (t : ℕ) : ∀ A : Finset α, (∀ a ∈ A, 0 ≤ w a) →
    A.card = q + t → ∃ B ⊆ A, B.card = q ∧ (A.card : ℝ) * ∑ a ∈ B, w a ≤ q * ∑ a ∈ A, w a := by
  induction t with
  | zero =>
    intro A _ hA
    exact ⟨A,Subset.rfl,hA,by rw [hA]; simp⟩
  | succ t ih =>
    intro A h0 hA
    obtain ⟨a,ha,hmax⟩ := exists_max_image A w (card_pos.mp (by omega))
    have hc : (A.erase a).card = q + t := by rw [card_erase_of_mem ha]; omega
    obtain ⟨B,hB,hBc,hle⟩ := ih (A.erase a) (fun b hb => h0 b (mem_of_mem_erase hb)) hc
    refine ⟨B,hB.trans (erase_subset _ _),hBc,?_⟩
    have hs := add_sum_erase A w ha
    have hm : ∑ b ∈ A, w b ≤ A.card * w a := by
      have := sum_le_card_nsmul A w (w a) hmax
      rwa [nsmul_eq_mul] at this
    rw [hc] at hle
    rw [hA] at hm ⊢
    push_cast at hle hm ⊢
    have hB0 : 0 ≤ ∑ b ∈ B, w b := sum_nonneg fun b hb => h0 b (mem_of_mem_erase (hB hb))
    have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
    have ht0 : (0:ℝ) ≤ t := Nat.cast_nonneg _
    rcases Nat.eq_zero_or_pos (q+t) with h00 | h00
    · have hq : q = 0 := by omega
      rw [card_eq_zero.mp (hBc.trans hq),hq]
      simp
    · have hpos : (0:ℝ) < q + t := by exact_mod_cast h00
      have h2 : ((q:ℝ)+t+1) * ∑ b ∈ A.erase a, w b ≤ (q+t) * ∑ b ∈ A, w b := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left hle (show (0:ℝ) ≤ q+t+1 by linarith)
      have h4 := mul_le_mul_of_nonneg_left h2 hq0
      refine le_of_mul_le_mul_left ?_ hpos
      linarith

/-- Rows of degree `5+s` whose five largest entries have sum at most one. -/
theorem row_bounds {α : Type*} (w : α → ℝ) (A : Finset α) (h0 : ∀ a ∈ A, 0 ≤ w a) (s : ℕ)
    (hA : A.card ≤ 5 + s) (hc : ∀ B ⊆ A, B.card ≤ 5 → ∑ a ∈ B, w a ≤ 1) :
    (∑ a ∈ A, w a ≤ 1 + s/5) ∧ (s = 0 → ∑ a ∈ A, w a ≤ 1) ∧
    (4 + s : ℝ) * (∑ a ∈ A, w a - 1) ≤ s * ((∑ a ∈ A, w a)^2 - ∑ a ∈ A, w a ^ 2) := by
  have hH0 : 0 ≤ ∑ a ∈ A, w a := sum_nonneg h0
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hq2 : ∑ a ∈ A, w a ^ 2 ≤ (∑ a ∈ A, w a)^2 := sum_sq_le_sq_sum_of_nonneg h0
  by_cases h1 : ∑ a ∈ A, w a ≤ 1
  · refine ⟨by have : (0:ℝ) ≤ s/5 := by positivity
               linarith,fun _ => h1,?_⟩
    have a1 : (4 + s : ℝ) * (∑ a ∈ A, w a - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    exact a1.trans (mul_nonneg hs0 (by linarith))
  push Not at h1
  have hA5 : 5 < A.card := by
    by_contra! h5
    have := hc A Subset.rfl h5
    linarith
  -- take exactly the excess over five
  obtain ⟨t,ht⟩ : ∃ t, A.card = 5 + t := ⟨A.card - 5,by omega⟩
  have hts : t ≤ s := by omega
  have ht0 : 0 < t := by omega
  have htr : (1:ℝ) ≤ t := by exact_mod_cast ht0
  have htsr : (t:ℝ) ≤ s := by exact_mod_cast hts
  obtain ⟨B,hB,hBc,hle⟩ := small_part w t 5 A h0 (by omega)
  have hrest := hc (A \ B) sdiff_subset (by rw [card_sdiff_of_subset hB]; omega)
  have hsp := sum_sdiff (f := w) hB
  rw [ht] at hle
  push_cast at hle
  obtain ⟨a,ha,hmax⟩ := exists_max_image A w (card_pos.mp (by omega))
  have hAe : (A.erase a).card = t + 4 := by rw [card_erase_of_mem ha]; omega
  obtain ⟨C,hC,hCc,hle2⟩ := small_part w t 4 (A.erase a)
    (fun b hb => h0 b (mem_of_mem_erase hb)) hAe
  have hCA : C ⊆ A := hC.trans (erase_subset _ _)
  have hrest2 := hc (A \ C) sdiff_subset (by rw [card_sdiff_of_subset hCA]; omega)
  have hsp2 := sum_sdiff (f := w) hCA
  have hse := add_sum_erase A w ha
  rw [hAe] at hle2
  push_cast at hle2
  have hw0 := h0 a ha
  have hsq : ∑ b ∈ A, w b ^ 2 ≤ w a * ∑ b ∈ A, w b := by
    rw [mul_sum]
    refine sum_le_sum fun b hb => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hmax b hb) (h0 b hb)
  generalize ∑ b ∈ A, w b = H at *
  generalize ∑ b ∈ A, w b ^ 2 = Q at *
  generalize ∑ b ∈ A.erase a, w b = R at *
  generalize w a = z at *
  have hR : 0 ≤ R := by
    by_contra! hR
    have : ∑ b ∈ C, w b ≤ 0 := by
      by_contra! h; nlinarith
    linarith
  refine ⟨?_,fun h => by omega,?_⟩
  · have : 5*(H-1) ≤ t := by nlinarith
    linarith
  · have e1 : (4+t:ℝ)*(H-1) ≤ t*R := by nlinarith
    have e2 : R ≤ H^2 - Q := by nlinarith
    have e3 : (4+t:ℝ)*(H-1)*s ≤ t*R*s := mul_le_mul_of_nonneg_right e1 hs0
    have e4 : (4+s:ℝ)*(H-1)*t ≤ (4+t:ℝ)*(H-1)*s := by nlinarith
    have e5 : (4+s:ℝ)*(H-1) ≤ s*R := by
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < t by linarith)
      nlinarith
    exact e5.trans (mul_le_mul_of_nonneg_left e2 hs0)

theorem rowq_eq (i : ι) : rowq T i = ∑ j ∈ nb T i, (T i j ^ 2)^2 := by
  rw [rowq,nb,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold sqw
  by_cases hij : i = j
  · subst j; simp
  · by_cases h0 : T i j = 0 <;> simp [hij,h0,Ne.symm hij]

/-- The contradiction from the second and fourth moments. -/
theorem Level.moments (h : Level r T) (h1 : ∀ i, T i i = 1) (hn : Fintype.card ι = 2*r+2)
    {c E : ℝ} (hc : ∀ i, c*(rowsq T i - 1) ≤ rowsq T i ^ 2 - rowq T i)
    (hE : ∑ i, (rowsq T i - 1) ≤ E)
    (hnum : ∀ l : ℝ, 1 < l → (l-1)*(l+3) ≤ E → 2*l*(l+1)^2 < (c+l+1)*(l+3)) (hc0 : 0 ≤ c) :
    False := by
  obtain ⟨l,hl,hq,hU⟩ := h.square_bound h1 (u := r+1) (by rw [hn]; omega)
  have hsum : ∑ i, (rowsq T i - 1) = (∑ i, rowsq T i) - (2*r+2) := by
    rw [sum_sub_distrib,sum_const,card_univ,hn,nsmul_eq_mul,mul_one]
    push_cast; ring
  have hcs := sum_le_sum (s := univ) fun i _ => hc i
  rw [← mul_sum] at hcs
  rw [hn] at hU
  push_cast at hq hU
  generalize ∑ i, (rowsq T i - 1) = X at *
  generalize ∑ i, rowsq T i = Y at *
  have hY : Y = X + (2*r+2) := by linarith
  subst hY
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have hX : (l-1)*(l+3) ≤ X := by
    have : ((r:ℝ)+1)*((l-1)*(l+3)) ≤ (r+1)*X := by nlinarith [sq_nonneg (l-1)]
    exact le_of_mul_le_mul_left this (by linarith)
  have h3 := hnum l hl (hX.trans hE)
  have h4 : (c+l+1)*X ≤ 2*l*(l-1)*(l+1)^2 := by nlinarith
  have h5 := mul_le_mul_of_nonneg_left hX (show 0 ≤ c+l+1 by linarith)
  have h6 : (l-1)*(2*l*(l+1)^2) < (l-1)*((c+l+1)*(l+3)) :=
    mul_lt_mul_of_pos_left h3 (by linarith)
  linarith

/-! ### After two deletions -/

/-- A level with `2r+2` vertices, bounded incidences and maximum degree at most `D ≤ 7`. -/
theorem Level.after_two (h : Level r T) (hr : 26 ≤ r) (hn : Fintype.card ι = 2*r+2) {D : ℕ}
    (hD : D = 5 ∨ D = 6 ∨ D = 7) (hdeg : ∀ i, deg T i ≤ D)
    (hex : D = 7 → ∃ y, deg T y = 7)
    (hmeet : 6 ≤ D → ∀ A : Finset ι, A.card ≤ 16 → 2*(∑ i ∈ A, deg T i) + 4*D ≤
      (∑ i ∈ A, ((nb T i).filter fun j => j ∈ A).card) + 10*A.card + 32) : False := by
  have hdiag (i : ι) : 0 < T i i := by
    by_contra! hc
    have := h.diag hc
    have := hdeg i
    omega
  obtain ⟨T',h',h1,hT⟩ := h.normalize hdiag
  have hnb (i : ι) : nb T' i = nb T i := by
    ext j; rw [mem_nb,mem_nb,hT]
  have hd' (i : ι) : deg T' i = deg T i := by rw [deg_eq,deg_eq,hnb]
  let e := if D = 5 then 0 else if D = 6 then 4 else 2
  have hout (A : Finset ι) (hA : A.card ≤ 5) : outdeg T' A ≤ 5*A.card + e := by
    have h2 : outdeg T' A = outdeg T A := by unfold outdeg; simp only [hnb]
    have h3 := outdeg_add (T := T) A
    have h5 : ∑ i ∈ A, deg T i ≤ A.card * D := by
      have := sum_le_card_nsmul A (fun i => deg T i) D fun i _ => hdeg i
      rwa [smul_eq_mul] at this
    rw [h2]
    rcases hD with rfl | rfl | rfl
    · simp only [e]; norm_num; omega
    · have h4 := hmeet (by norm_num) A (by omega)
      simp only [e]; norm_num; omega
    · have h4 := hmeet (by norm_num) A (by omega)
      simp only [e]; norm_num; omega
  have hrow (i : ι) (s : ℕ) (hs : deg T i ≤ 5 + s) : (rowsq T' i ≤ 1 + s/5) ∧
      (s = 0 → rowsq T' i ≤ 1) ∧
      (4 + s : ℝ) * (rowsq T' i - 1) ≤ s * (rowsq T' i ^ 2 - rowq T' i) := by
    rw [rowsq_eq,rowq_eq]
    refine row_bounds (fun j => T' i j ^ 2) (nb T' i) (fun _ _ => sq_nonneg _) s
      (by rw [← deg_eq,hd']; exact hs) fun B hB hB5 => ?_
    refine h'.control h1 hr (e := e) ?_ hout ?_ B hB hB5
    · rcases hD with rfl | rfl | rfl <;> simp [e]
    · rw [hd']
      have := hdeg i
      rcases hD with rfl | rfl | rfl <;> simp only [e] <;> norm_num <;> omega
  have hnon (i : ι) : 0 ≤ rowsq T' i ^ 2 - rowq T' i := by
    rw [rowsq_eq,rowq_eq]
    have := sum_sq_le_sq_sum_of_nonneg (s := nb T' i) (f := fun j => T' i j ^ 2)
      (fun _ _ => sq_nonneg _)
    linarith
  have hsmall (i : ι) (hi : deg T i ≤ 5) : rowsq T' i ≤ 1 := (hrow i 0 hi).2.1 rfl
  -- the excess is bounded by the number of rows of degree above five
  let L := univ.filter fun i => 6 ≤ deg T i
  have hsumle (b : ι → ℝ) (hb : ∀ i ∈ L, rowsq T' i - 1 ≤ b i) :
      ∑ i, (rowsq T' i - 1) ≤ ∑ i ∈ L, b i := by
    rw [← sum_sdiff (subset_univ L)]
    have a1 : ∑ i ∈ univ \ L, (rowsq T' i - 1) ≤ 0 := by
      refine sum_nonpos fun i hi => ?_
      have : ¬ 6 ≤ deg T i := fun h6 =>
        (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,h6⟩)
      have := hsmall i (by omega)
      linarith
    have a2 := sum_le_sum hb
    linarith
  rcases hD with rfl | rfl | rfl
  · -- maximum degree five
    refine h'.moments h1 hn (c := 5) (E := 0) (fun i => ?_) ?_ ?_ (by norm_num)
    · have := hsmall i (hdeg i)
      have := hnon i
      linarith
    · exact sum_nonpos fun i _ => by have := hsmall i (hdeg i); linarith
    · intro l hl hle
      nlinarith
  · -- maximum degree six
    let P : Finset ι → Prop := fun A => A ⊆ L ∧ ∀ i ∈ A, ∀ j ∈ A, j ∉ nb T i
    obtain ⟨A,hA,hmax⟩ := exists_max_image (univ.filter P) Finset.card
      ⟨∅,mem_filter.mpr ⟨mem_univ _,empty_subset _,by simp⟩⟩
    obtain ⟨hAL,hAi⟩ := (mem_filter.mp hA).2
    have h6 (i : ι) (hi : i ∈ L) : deg T i = 6 := by
      have := (mem_filter.mp hi).2
      have := hdeg i
      omega
    have hA4 : A.card ≤ 4 := by
      by_contra! hc
      obtain ⟨B,hB,hBc⟩ := exists_subset_card_eq (show 5 ≤ A.card by omega)
      have a1 := hmeet (by norm_num) B (by omega)
      have a2 : ∑ i ∈ B, deg T i = 30 := by
        rw [sum_congr rfl fun i hi => h6 i (hAL (hB hi)),sum_const,hBc]
        rfl
      have a3 : ∑ i ∈ B, ((nb T i).filter fun j => j ∈ B).card = 0 := by
        refine sum_eq_zero fun i hi => card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
        intro j hj hjB
        exact hAi i (hB hi) j (hB hjB) hj
      omega
    have hcov : L ⊆ A.biUnion fun i => insert i (nb T i) := by
      intro j hj
      by_contra hn'
      simp only [mem_biUnion,mem_insert,not_exists,not_and,not_or] at hn'
      have hjA : j ∉ A := fun hm => (hn' j hm).1 rfl
      have := hmax (insert j A) (mem_filter.mpr ⟨mem_univ _,insert_subset hj hAL,?_⟩)
      · rw [card_insert_of_notMem hjA] at this
        omega
      · intro a ha b hb
        rcases mem_insert.mp ha with ha | ha <;> rcases mem_insert.mp hb with hb | hb
        · rw [ha,hb]; exact fun h => (mem_nb.mp h).1 rfl
        · subst a
          intro hab
          refine (hn' b hb).2 (mem_nb.mpr ⟨(mem_nb.mp hab).1.symm,?_⟩)
          rw [h.symm]; exact (mem_nb.mp hab).2
        · subst b; exact (hn' a ha).2
        · exact hAi a ha b hb
    have hL28 : L.card ≤ 28 := by
      refine (card_le_card hcov).trans (card_biUnion_le.trans ?_)
      have : ∑ i ∈ A, (insert i (nb T i)).card ≤ A.card * 7 := by
        have := sum_le_card_nsmul A (fun i => (insert i (nb T i)).card) 7 fun i _ => by
          refine (card_insert_le _ _).trans ?_
          rw [← deg_eq]
          have := hdeg i
          omega
        rwa [smul_eq_mul] at this
      omega
    refine h'.moments h1 hn (c := 5) (E := 28/5) (fun i => ?_) ?_ ?_ (by norm_num)
    · have := (hrow i 1 (hdeg i)).2.2
      push_cast at this
      linarith
    · refine (hsumle (fun _ => 1/5) fun i _ => ?_).trans ?_
      · have := (hrow i 1 (hdeg i)).1
        push_cast at this
        linarith
      · rw [sum_const,nsmul_eq_mul]
        have : (L.card : ℝ) ≤ 28 := by exact_mod_cast hL28
        linarith
    · intro l hl hle
      have hl2 : l < 21/10 := by nlinarith
      nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hl2),
        mul_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hl2)) (show 0 < l by linarith)]
  · -- maximum degree seven
    obtain ⟨y,hy⟩ := hex rfl
    have hother (j : ι) (hj : j ∈ L) (hjy : j ≠ y) : j ∈ nb T y ∧ deg T j = 6 := by
      have a0 := (mem_filter.mp hj).2
      have a1 := hmeet (by norm_num) {y,j} (by rw [card_pair hjy.symm]; norm_num)
      rw [sum_pair hjy.symm,sum_pair hjy.symm,card_pair hjy.symm,hy] at a1
      have b (u v : ι) (huv : u ≠ v) : ((nb T u).filter fun k => k ∈ ({u,v} : Finset ι)).card ≤
          if v ∈ nb T u then 1 else 0 := by
        have : ((nb T u).filter fun k => k ∈ ({u,v} : Finset ι)) ⊆ (nb T u).filter fun k => k = v := by
          intro k hk
          obtain ⟨k1,k2⟩ := mem_filter.mp hk
          refine mem_filter.mpr ⟨k1,?_⟩
          rcases mem_insert.mp k2 with rfl | k2
          · exact absurd rfl (mem_nb.mp k1).1
          · exact mem_singleton.mp k2
        refine (card_le_card this).trans ?_
        split
        · refine (card_le_card (t := {v}) fun k hk => ?_).trans (by simp)
          exact mem_singleton.mpr (mem_filter.mp hk).2
        · rename_i hv
          rw [filter_eq_empty_iff.mpr (fun {k} hk he => hv (by rw [← he]; exact hk)),card_empty]
      have b1 := b y j hjy.symm
      have b2 := b j y hjy
      rw [Finset.pair_comm j y] at b2
      have hsw : y ∈ nb T j ↔ j ∈ nb T y := by
        rw [mem_nb,mem_nb,h.symm j y]
        exact and_congr_left fun _ => ne_comm
      by_cases hm : j ∈ nb T y
      · rw [if_pos hm] at b1
        rw [if_pos (hsw.mpr hm)] at b2
        exact ⟨hm,by omega⟩
      · rw [if_neg hm] at b1
        rw [if_neg (fun h => hm (hsw.mp h))] at b2
        omega
    have hLsub : L ⊆ insert y (nb T y) := fun j hj => by
      by_cases hjy : j = y
      · exact mem_insert.mpr (Or.inl hjy)
      · exact mem_insert_of_mem (hother j hj hjy).1
    refine h'.moments h1 hn (c := 3) (E := 9/5) (fun i => ?_) ?_ ?_ (by norm_num)
    · have := (hrow i 2 (hdeg i)).2.2
      push_cast at this
      linarith
    · refine (hsumle (fun i => if i = y then 2/5 else 1/5) fun i hi => ?_).trans ?_
      · by_cases hiy : i = y
        · rw [if_pos hiy]
          have := (hrow i 2 (hdeg i)).1
          push_cast at this
          linarith
        · rw [if_neg hiy]
          have := (hrow i 1 (by rw [(hother i hi hiy).2])).1
          push_cast at this
          linarith
      · refine (sum_le_sum_of_subset_of_nonneg hLsub fun i _ _ => ?_).trans ?_
        · split <;> norm_num
        · have hyn : y ∉ nb T y := fun hm => (mem_nb.mp hm).1 rfl
          rw [sum_insert hyn,if_pos rfl,sum_congr rfl fun i hi =>
            if_neg (show i ≠ y from (mem_nb.mp hi).1),sum_const,← deg_eq,hy]
          norm_num
    · intro l hl hle
      have hl2 : l < 3/2 := by nlinarith
      nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hl2),
        mul_pos (mul_pos (sub_pos.mpr hl) (sub_pos.mpr hl2)) (show 0 < l by linarith)]

theorem deg_sub_le (S : Finset ι) (i : S) : deg (sub T S) i ≤ deg T i.val := by
  rw [deg_sub,deg_eq]; exact card_filter_le _ _

theorem delete_one {ι : Type} [Fintype ι] {T : Matrix ι ι ℝ} (h : Level (r+1) T) (hr : 3 ≤ r)
    (v : ι) {M : ℕ} (hM : ∀ i, deg T i ≤ M) :
    ∃ (κ : Type) (_ : Fintype κ) (S : Matrix κ κ ℝ), Level r S ∧
      Fintype.card κ + 1 = Fintype.card ι ∧
      (∑ i, deg S i) + 2 * deg T v = (∑ i, deg T i) ∧ ∀ i, deg S i ≤ M := by
  have hc : (univ \ (univ \ {v} : Finset ι)).card = 1 := by
    rw [sdiff_sdiff_right_self,inf_eq_inter,univ_inter,card_singleton]
  refine ⟨↥(univ \ {v} : Finset ι),inferInstance,sub T (univ \ {v}),?_,?_,?_,
    fun i => (deg_sub_le _ i).trans (hM _)⟩
  · have := h.delete (univ \ {v}) (by omega)
    rwa [hc,Nat.add_sub_cancel] at this
  · rw [Fintype.card_coe,← card_univ,← card_singleton v]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  · have := deg_compl h.symm {v}
    rw [sum_singleton,sum_singleton,filter_eq_empty_iff.mpr (fun {j} hj hm =>
      (mem_nb.mp hj).1 (mem_singleton.mp hm)),card_empty] at this
    exact this

/-- No reduced matrix at level `r ≥ 28` with `2r` vertices has at most `5r-6` edges. -/
theorem Level.no_double {ι : Type} [Fintype ι] {T : Matrix ι ι ℝ} (h : Level (r+2) T)
    (hr : 26 ≤ r) (hn : Fintype.card ι = 2*(r+2)) (he : (∑ i, deg T i) + 12 ≤ 10*(r+2)) : False := by
  have n0 : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x,hx⟩ := Finite.exists_max (deg T)
  obtain ⟨κ,_,S,h',hn',he',hd'⟩ := delete_one h (by omega) x hx
  have n1 : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨y,hy⟩ := Finite.exists_max (deg S)
  obtain ⟨μ,_,R,h2,hn2,he2,hd2⟩ := delete_one h' (by omega) y hy
  have n2 : Nonempty μ := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨z,hz⟩ := Finite.exists_max (deg R)
  have a1 := hd2 z
  have a2 := hd' y
  have hm (A : Finset μ) (hA : A.card ≤ 16) : 2*(∑ i ∈ A, deg R i) + 4*deg R z ≤
      (∑ i ∈ A, ((nb R i).filter fun j => j ∈ A).card) + 10*A.card + 32 := by
    have := h2.meets A (by omega)
    omega
  have h7 : deg R z ≤ 7 := by
    have := hm {z} (by simp)
    rw [sum_singleton,sum_singleton,filter_eq_empty_iff.mpr (fun {j} hj hm =>
      (mem_nb.mp hj).1 (mem_singleton.mp hm)),card_empty,card_singleton] at this
    omega
  by_cases h5 : deg R z ≤ 5
  · exact h2.after_two hr (by omega) (Or.inl rfl) (fun i => (hz i).trans h5) (by norm_num)
      (by norm_num)
  · exact h2.after_two hr (by omega) (D := deg R z) (by omega) hz (fun h => ⟨z,h⟩) fun _ => hm

#print axioms Level.no_double
end ContactProofs.PaperA
