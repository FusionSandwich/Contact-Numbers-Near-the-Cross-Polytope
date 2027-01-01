/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelSpectrum

/-! # The excess at level five -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ}

theorem bd_pair_card (hs : ∀ i j, T i j = T j i) {u v : ι} (hT : T u v ≠ 0) (hne : u ≠ v) :
    (bd T {u,v}).card + 2 ≤ deg T u + deg T v := by
  have h1 : bd T {u,v} ⊆ (nb T u).erase v ∪ (nb T v).erase u := by
    intro j hj
    obtain ⟨hj,i,hi,hij⟩ := mem_bd.mp hj
    simp only [mem_insert,mem_singleton,not_or] at hi hj
    rcases hi with rfl | rfl
    · exact mem_union_left _ (mem_erase.mpr ⟨hj.2,mem_nb.mpr ⟨hj.1,hij⟩⟩)
    · exact mem_union_right _ (mem_erase.mpr ⟨hj.1,mem_nb.mpr ⟨hj.2,hij⟩⟩)
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have hv : v ∈ nb T u := mem_nb.mpr ⟨hne.symm,hT⟩
  have hu : u ∈ nb T v := mem_nb.mpr ⟨hne,by rwa [hs]⟩
  rw [card_erase_of_mem hv,card_erase_of_mem hu,← deg_eq,← deg_eq] at h2
  have := card_pos.mpr ⟨v,hv⟩
  have := card_pos.mpr ⟨u,hu⟩
  rw [← deg_eq] at *
  omega

/-- Two adjacent vertices with few neighbors span a semidefinite block. -/
theorem Level.pair_psd (h : Level r T) {u v : ι} (hne : u ≠ v) (hT : T u v ≠ 0)
    (hu : deg T u < r) (hv : deg T v < r) (huv : deg T u + deg T v < r + 2) :
    0 < T u u ∧ T u v ^ 2 ≤ T u u * T v v := by
  have key (s t : ℝ) : 0 ≤ s^2 * T u u + 2*s*t*T u v + t^2 * T v v := by
    by_contra! hc
    let z : ι → ℝ := Pi.single u s + Pi.single v t
    have hz : pair T z z = s^2 * T u u + 2*s*t*T u v + t^2 * T v v := by
      have e (a b : ι) (x y : ℝ) : pair T (Pi.single a x) (Pi.single b y) = x * T a b * y := by
        simp [pair]; ring
      rw [pair_add_left,pair_add_right,pair_add_right,e,e,e,e,h.symm v u]
      ring
    obtain ⟨K,hK,hK0,hb⟩ := h.boundary (K := {u,v}) (z := z) (by
      intro i hi
      simp only [mem_insert,mem_singleton,not_or] at hi
      simp [z,hi.1,hi.2]) (by rwa [hz])
    by_cases h1 : u ∈ K <;> by_cases h2 : v ∈ K
    · have : K = {u,v} := Subset.antisymm hK (by
        intro i hi
        rcases mem_insert.mp hi with rfl | hi
        · exact h1
        · rw [mem_singleton.mp hi]; exact h2)
      have := bd_pair_card h.symm hT hne
      rw [‹K = _›] at hb
      omega
    · have : K = {u} := by
        refine Subset.antisymm (fun i hi => ?_) (singleton_subset_iff.mpr h1)
        rcases mem_insert.mp (hK hi) with rfl | hh
        · exact mem_singleton_self _
        · exact absurd (mem_singleton.mp hh ▸ hi) h2
      rw [this,h.bd_single] at hb
      omega
    · have : K = {v} := by
        refine Subset.antisymm (fun i hi => ?_) (singleton_subset_iff.mpr h2)
        rcases mem_insert.mp (hK hi) with rfl | hh
        · exact absurd hi h1
        · exact hh
      rw [this,h.bd_single] at hb
      omega
    · obtain ⟨i,hi⟩ := hK0
      rcases mem_insert.mp (hK hi) with rfl | hh
      · exact h1 hi
      · exact h2 (mem_singleton.mp hh ▸ hi)
  have ha : 0 ≤ T u u := by simpa using key 1 0
  have hb : 0 ≤ T v v := by simpa using key 0 1
  have hd : T u v ^ 2 ≤ T u u * T v v := by
    rcases ha.eq_or_lt with h0 | h0
    · exfalso
      have := key (-(T v v + 1)/(2*T u v)) 1
      have e : 2*(-(T v v + 1)/(2*T u v))*1*T u v = -(T v v + 1) := by field_simp
      rw [← h0,e] at this
      linarith
    · have := key (-(T u v)) (T u u)
      have h3 : 0 ≤ T u u * (T u u * T v v - T u v^2) := by nlinarith
      have := nonneg_of_mul_nonneg_right h3 h0
      linarith
  have hpos : 0 < T u v ^ 2 := by positivity
  refine ⟨?_,hd⟩
  rcases ha.eq_or_lt with h0 | h0
  · rw [← h0,zero_mul] at hd; linarith
  · exact h0

theorem rowsq_eq (i : ι) : rowsq T i = ∑ j ∈ nb T i, T i j ^ 2 := by
  rw [rowsq,nb,sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold sqw
  by_cases hij : i = j
  · subst j; simp
  · by_cases h0 : T i j = 0 <;> simp [hij,h0,Ne.symm hij]

theorem rowsq_le_deg (h : ∀ i j, i ≠ j → T i j ^ 2 ≤ 1) (i : ι) : rowsq T i ≤ deg T i := by
  rw [rowsq_eq,deg_eq]
  calc _ ≤ ∑ _j ∈ nb T i, (1:ℝ) := sum_le_sum fun j hj => h i j (mem_nb.mp hj).1.symm
    _ = _ := by simp

/-- Normalization with all weights at most one. -/
theorem Level.normal_small (h : Level r T) (hd : ∀ i, 0 < T i i)
    (hp : ∀ i j, i ≠ j → T i j ^ 2 ≤ T i i * T j j) :
    ∃ T' : Matrix ι ι ℝ, Level r T' ∧ (∀ i, T' i i = 1) ∧
      (∑ i, rowsq T' i) ≤ ((∑ i, deg T i : ℕ) : ℝ) := by
  have hw (i : ι) : 0 < (Real.sqrt (T i i))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (hd i))
  have hsq (i : ι) : (Real.sqrt (T i i))⁻¹ ^ 2 * T i i = 1 := by
    have h1 := Real.sq_sqrt (hd i).le
    have hs := (Real.sqrt_pos.mpr (hd i)).ne'
    field_simp
    exact h1.symm
  refine ⟨_,h.scale hw,fun i => ?_,?_⟩
  · linarith [hsq i,show (Real.sqrt (T i i))⁻¹ * T i i * (Real.sqrt (T i i))⁻¹ =
      (Real.sqrt (T i i))⁻¹ ^ 2 * T i i by ring]
  · rw [Nat.cast_sum]
    refine sum_le_sum fun i _ => ?_
    have hdeg : deg (fun i j => (Real.sqrt (T i i))⁻¹ * T i j * (Real.sqrt (T j j))⁻¹ :
        Matrix ι ι ℝ) i = deg T i := by
      unfold deg
      congr 1
      ext j
      simp only [mem_filter,mem_univ,true_and,mul_ne_zero_iff]
      exact ⟨fun h => ⟨h.1,h.2.1.2⟩,fun h => ⟨h.1,⟨(hw i).ne',h.2⟩,(hw j).ne'⟩⟩
    rw [← hdeg]
    refine rowsq_le_deg (fun a b hab => ?_) i
    have h1 := mul_le_mul_of_nonneg_left (hp a b hab)
      (show 0 ≤ (Real.sqrt (T a a))⁻¹ ^ 2 * (Real.sqrt (T b b))⁻¹ ^ 2 by positivity)
    have h2 : (Real.sqrt (T a a))⁻¹ ^ 2 * (Real.sqrt (T b b))⁻¹ ^ 2 * (T a a * T b b) = 1 := by
      rw [show (Real.sqrt (T a a))⁻¹ ^ 2 * (Real.sqrt (T b b))⁻¹ ^ 2 * (T a a * T b b) =
        ((Real.sqrt (T a a))⁻¹ ^ 2 * T a a) * ((Real.sqrt (T b b))⁻¹ ^ 2 * T b b) by ring,
        hsq,hsq,one_mul]
    rw [h2] at h1
    refine le_trans (le_of_eq ?_) h1
    ring

theorem tight_five {n : ℕ} {x : ℤ} (ht : Tight 5 n x) : 10 ≤ x := by
  obtain ⟨hn,hnx,k,hk⟩ := ht.basic
  by_contra! hc
  have hx : x ≤ 8 := by omega
  obtain ⟨κ,_,T,h,hcon,hd,hcard,hexc⟩ := ht
  have hsum : ∑ i, ((deg T i : ℤ) - 3) = x - n := by
    rw [← hexc,← hcard,exc]
    simp only [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
    ring
  have hnonneg (i : κ) : 0 ≤ (deg T i : ℤ) - 3 := by have := hd i; omega
  have hnbr (v : κ) (A : Finset κ) (hA : A.card < 3) : ∃ w, w ≠ v ∧ T v w ≠ 0 ∧ w ∉ A := by
    by_contra! hc
    have h1 : nb T v ⊆ A := fun j hj => hc j (mem_nb.mp hj).1 (mem_nb.mp hj).2
    have h2 := card_le_card h1
    have h3 := hd v
    rw [deg_eq] at h3
    omega
  have hcases : n = 6 ∨ n = 7 ∨ n = 8 := by omega
  rcases hcases with rfl | rfl | rfl
  · -- six vertices: the graph is complete
    have hno (i k : κ) (hik : i ≠ k) (hi : ∀ a b : ℝ, T i i * a + T i k * b = 0 →
        T k i * a + T k k * b = 0 → a = 0 ∧ b = 0) : False := by
      have h1 := h.nonsingular_bound {i,k} (by
        intro u hu hk
        have e (j : κ) : (T *ᵥ u) j = T j i * u i + T j k * u k := by
          have : ∑ l, T j l * u l = ∑ l ∈ ({i,k} : Finset κ), T j l * u l :=
            (sum_subset (subset_univ _) fun l _ hl => by rw [hu l hl,mul_zero]).symm
          rw [mulVec,dotProduct,this,sum_pair hik]
        obtain ⟨h1,h2⟩ := hi (u i) (u k) (by rw [← e]; exact hk i (by simp))
          (by rw [← e]; exact hk k (by simp))
        funext l
        by_cases hl : l ∈ ({i,k} : Finset κ)
        · rcases mem_insert.mp hl with rfl | hl
          · exact h1
          · rw [mem_singleton.mp hl]; exact h2
        · exact hu l hl)
      rw [card_sdiff_of_subset (subset_univ _),card_pair hik,card_univ,hcard] at h1
      omega
    have hdiag (i : κ) : T i i ≠ 0 := by
      intro h0
      obtain ⟨k,hk,hT,_⟩ := hnbr i ∅ (by simp)
      refine hno i k hk.symm fun a b h1 h2 => ?_
      rw [h0,zero_mul,zero_add] at h1
      have hb := (mul_eq_zero.mp h1).resolve_left hT
      rw [hb,mul_zero,add_zero,h.symm] at h2
      exact ⟨(mul_eq_zero.mp h2).resolve_left hT,hb⟩
    have hall (i : κ) : deg T i = 5 := by
      have : nb T i = univ.erase i := by
        ext j
        rw [mem_nb,mem_erase]
        refine ⟨fun h => ⟨h.1,mem_univ _⟩,fun hj => ⟨hj.1,fun h0 => ?_⟩⟩
        refine hno i j hj.1.symm fun a b h1 h2 => ?_
        rw [h0,zero_mul,add_zero] at h1
        rw [h.symm j i,h0,zero_mul,zero_add] at h2
        exact ⟨(mul_eq_zero.mp h1).resolve_left (hdiag i),
          (mul_eq_zero.mp h2).resolve_left (hdiag j)⟩
      rw [deg_eq,this,card_erase_of_mem (mem_univ _),card_univ,hcard]
    rw [sum_congr rfl (fun i _ => by rw [hall i])] at hsum
    simp only [sum_const,card_univ,hcard] at hsum
    norm_num at hsum
    omega
  · -- seven vertices: one of degree four, the others cubic
    have hx8 : x = 8 := by push_cast at hnx; omega
    rw [hx8] at hsum
    obtain ⟨z,hz⟩ : ∃ z, deg T z ≠ 3 := by
      by_contra! hc
      rw [sum_congr rfl (fun i _ => by rw [hc i])] at hsum
      simp at hsum
    have hsplit := add_sum_erase univ (fun i => ((deg T i : ℤ) - 3)) (mem_univ z)
    rw [hsum] at hsplit
    have hrest : 0 ≤ ∑ i ∈ univ.erase z, ((deg T i : ℤ) - 3) := sum_nonneg fun i _ => hnonneg i
    have hz4 : deg T z = 4 := by have := hd z; push_cast at hsplit; omega
    have hr0 : ∑ i ∈ univ.erase z, ((deg T i : ℤ) - 3) = 0 := by
      rw [hz4] at hsplit; push_cast at hsplit; linarith
    have h3 (i : κ) (hi : i ≠ z) : deg T i = 3 := by
      have := (sum_eq_zero_iff_of_nonneg fun i _ => hnonneg i).mp hr0 i
        (mem_erase.mpr ⟨hi,mem_univ _⟩)
      omega
    have hS : (univ \ univ.erase z).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _),card_erase_of_mem (mem_univ _),card_univ,hcard]
    have h4 := h.delete (univ.erase z) (by omega)
    rw [hS] at h4
    have hne (i : ↥(univ.erase z)) : i.val ≠ z := (mem_erase.mp i.property).1
    obtain ⟨T',ht1,ht2,ht3⟩ := h4.normal_small (fun i => by
        obtain ⟨w,hw,hT,hwz⟩ := hnbr i.val {z} (by simp)
        have hwz : w ≠ z := by simpa using hwz
        exact (h.pair_psd hw.symm hT (by rw [h3 _ (hne i)]; omega) (by rw [h3 _ hwz]; omega)
          (by rw [h3 _ (hne i),h3 _ hwz]; omega)).1)
      (fun i j hij => by
        have hij' : i.val ≠ j.val := fun he => hij (Subtype.ext he)
        by_cases hT : T i.val j.val = 0
        · obtain ⟨w,hw,hT1,hwz⟩ := hnbr i.val {z} (by simp)
          have hwz : w ≠ z := by simpa using hwz
          have p1 := (h.pair_psd hw.symm hT1 (by rw [h3 _ (hne i)]; omega)
            (by rw [h3 _ hwz]; omega) (by rw [h3 _ (hne i),h3 _ hwz]; omega)).1
          obtain ⟨w,hw,hT1,hwz⟩ := hnbr j.val {z} (by simp)
          have hwz : w ≠ z := by simpa using hwz
          have p2 := (h.pair_psd hw.symm hT1 (by rw [h3 _ (hne j)]; omega)
            (by rw [h3 _ hwz]; omega) (by rw [h3 _ (hne j),h3 _ hwz]; omega)).1
          have : T i.val j.val ^ 2 ≤ T i.val i.val * T j.val j.val := by
            rw [hT]; nlinarith
          exact this
        · exact (h.pair_psd hij' hT (by rw [h3 _ (hne i)]; omega) (by rw [h3 _ (hne j)]; omega)
            (by rw [h3 _ (hne i),h3 _ (hne j)]; omega)).2)
    have hc6 : Fintype.card ↥(univ.erase z) = 6 := by
      rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ,hcard]
    have hdsum : (∑ i, deg (sub T (univ.erase z)) i : ℕ) = 14 := by
      have e1 := exc_erase h.symm z
      rw [exc_eq,hc6,hexc,hz4,hx8] at e1
      push_cast at e1
      have : ((∑ i, deg (sub T (univ.erase z)) i : ℕ) : ℤ) = 14 := by push_cast; linarith
      exact_mod_cast this
    rw [hdsum] at ht3
    obtain ⟨l,hl,h5,_⟩ := ht1.square_bound ht2 (u := 1) (by rw [hc6])
    push_cast at h5 ht3
    nlinarith
  · -- eight vertices: the graph is cubic
    have hx8 : x = 8 := by push_cast at hnx; omega
    rw [hx8] at hsum
    have h3 (i : κ) : deg T i = 3 := by
      have := (sum_eq_zero_iff_of_nonneg fun i _ => hnonneg i).mp (by rw [hsum]; norm_num) i
        (mem_univ _)
      omega
    have hp1 (i : κ) : 0 < T i i := by
      obtain ⟨w,hw,hT,_⟩ := hnbr i ∅ (by simp)
      exact (h.pair_psd hw.symm hT (by rw [h3]; omega) (by rw [h3]; omega)
        (by rw [h3,h3]; omega)).1
    obtain ⟨T',ht1,ht2,ht3⟩ := h.normal_small hp1 (fun i j hij => by
        by_cases hT : T i j = 0
        · rw [hT]; have := mul_pos (hp1 i) (hp1 j); nlinarith
        · exact (h.pair_psd hij hT (by rw [h3]; omega) (by rw [h3]; omega)
            (by rw [h3,h3]; omega)).2)
    have hdsum : (∑ i, deg T i : ℕ) = 24 := by
      rw [sum_congr rfl (fun i _ => h3 i),sum_const,card_univ,hcard]
      <;> rfl
    rw [hdsum] at ht3
    obtain ⟨l,hl,h5,_⟩ := ht1.square_bound ht2 (u := 2) (by rw [hcard])
    push_cast at h5 ht3
    nlinarith

#print axioms tight_five
end ContactProofs.PaperA
