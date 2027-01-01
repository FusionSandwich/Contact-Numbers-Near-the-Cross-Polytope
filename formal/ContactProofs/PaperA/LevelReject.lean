/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelState

/-! # The spectral test for a reduced matrix

If connected sets of at most `p+1` vertices have fewer than `r` neighbors, the `p` largest squared
weights in a row have sum at most one. With the second and fourth moments this excludes many
combinations of the number of vertices, the degrees and the level. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ}

/-- Control of `p` entries in a row when all degrees are at most `M`. -/
theorem Level.top (h : Level r T) (h1 : ∀ i, T i i = 1) {M p : ℕ} (hM : ∀ i, deg T i ≤ M)
    (hp : (p < M ∧ (M-2)*(p+1)+3 ≤ r) ∨ (p = M ∧ M*(M-1)+2 ≤ r))
    (h3 : 3 ≤ M) (i : ι) (S : Finset ι) (hS : S ⊆ nb T i) (hSp : S.card ≤ p) :
    ∑ j ∈ S, T i j ^ 2 ≤ 1 := by
  by_contra! hc
  obtain ⟨K,hK,⟨k,hk⟩,hb⟩ := h.star h1 i S hS hc
  let A := K.erase i
  have hAS : A ⊆ S := fun j hj => by
    obtain ⟨h1,h2⟩ := mem_erase.mp hj
    exact (mem_insert.mp (hK h2)).resolve_left h1
  have hAp : A.card ≤ p := (card_le_card hAS).trans hSp
  have hnj (j : ι) (hj : j ∈ A) : ((nb T j).erase i).card ≤ M-1 := by
    have := mem_nb.mp (hS (hAS hj))
    have hi : i ∈ nb T j := mem_nb.mpr ⟨this.1.symm,by rw [h.symm]; exact this.2⟩
    rw [card_erase_of_mem hi,← deg_eq]
    exact Nat.sub_le_sub_right (hM j) 1
  have hU : (A.biUnion fun j => (nb T j).erase i).card ≤ A.card*(M-1) := by
    refine card_biUnion_le.trans ((sum_le_sum hnj).trans ?_)
    rw [sum_const,smul_eq_mul]
  obtain ⟨m,rfl⟩ : ∃ m, M = m+3 := ⟨M-3,by omega⟩
  rw [show m+3-1 = m+2 by omega] at hU
  rw [show m+3-1 = m+2 by omega,show m+3-2 = m+1 by omega] at hp
  have hdi := hM i
  have hAd : A.card ≤ deg T i := by rw [deg_eq]; exact card_le_card (hAS.trans hS)
  have hbound : (bd T K).card < r := by
    by_cases hiK : i ∈ K
    · have hKA : K = insert i A := (insert_erase hiK).symm
      have hsub : bd T K ⊆ (nb T i \ A) ∪ A.biUnion fun j => (nb T j).erase i := by
        intro l hl
        obtain ⟨hlK,j,hj,hT⟩ := mem_bd.mp hl
        rw [hKA,mem_insert,not_or] at hlK
        rcases mem_insert.mp (hKA ▸ hj) with rfl | hj
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_nb.mpr ⟨hlK.1,hT⟩,hlK.2⟩)
        · exact mem_union_right _ (mem_biUnion.mpr ⟨j,hj,mem_erase.mpr ⟨hlK.1,
            mem_nb.mpr ⟨fun he => hlK.2 (he ▸ hj),hT⟩⟩⟩)
      have hc1 := (card_le_card hsub).trans (card_union_le _ _)
      have hc2 : (nb T i \ A).card + A.card = deg T i := by
        rw [deg_eq]; exact card_sdiff_add_card_eq_card (hAS.trans hS)
      rcases hp with ⟨hp1,hp2⟩ | ⟨hp1,hp2⟩ <;> nlinarith
    · have hKA : K = A := (erase_eq_of_notMem hiK).symm
      have hsub : bd T K ⊆ insert i (A.biUnion fun j => (nb T j).erase i) := by
        intro l hl
        obtain ⟨hlK,j,hj,hT⟩ := mem_bd.mp hl
        rw [hKA] at hlK hj
        by_cases hli : l = i
        · exact mem_insert.mpr (Or.inl hli)
        · exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,mem_erase.mpr ⟨hli,
            mem_nb.mpr ⟨fun he => hlK (he ▸ hj),hT⟩⟩⟩)
      have hc1 := (card_le_card hsub).trans (card_insert_le _ _)
      rcases hp with ⟨hp1,hp2⟩ | ⟨hp1,hp2⟩ <;> nlinarith
  omega

/-- Rows of degree at most `p+s` whose `p` largest entries have sum at most one. -/
theorem row_bounds' {α : Type*} (w : α → ℝ) (A : Finset α) (h0 : ∀ a ∈ A, 0 ≤ w a) {p : ℕ}
    (hp : 1 ≤ p) (s : ℕ) (hA : A.card ≤ p + s)
    (hc : ∀ B ⊆ A, B.card ≤ p → ∑ a ∈ B, w a ≤ 1) :
    (p * (∑ a ∈ A, w a - 1) ≤ s) ∧
    ((p:ℝ) - 1 + s) * (∑ a ∈ A, w a - 1) ≤ s * ((∑ a ∈ A, w a)^2 - ∑ a ∈ A, w a ^ 2) := by
  have hH0 : 0 ≤ ∑ a ∈ A, w a := sum_nonneg h0
  have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg _
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hq2 : ∑ a ∈ A, w a ^ 2 ≤ (∑ a ∈ A, w a)^2 := sum_sq_le_sq_sum_of_nonneg h0
  by_cases h1 : ∑ a ∈ A, w a ≤ 1
  · refine ⟨(mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)).trans hs0,?_⟩
    have a1 : ((p:ℝ) - 1 + s) * (∑ a ∈ A, w a - 1) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    exact a1.trans (mul_nonneg hs0 (by linarith))
  push Not at h1
  have hA5 : p < A.card := by
    by_contra! h5
    have := hc A Subset.rfl h5
    linarith
  obtain ⟨t,ht⟩ : ∃ t, A.card = p + t := ⟨A.card - p,by omega⟩
  have hts : t ≤ s := by omega
  have ht0 : 0 < t := by omega
  have htr : (1:ℝ) ≤ t := by exact_mod_cast ht0
  have htsr : (t:ℝ) ≤ s := by exact_mod_cast hts
  obtain ⟨B,hB,hBc,hle⟩ := small_part w t p A h0 (by omega)
  have hrest := hc (A \ B) sdiff_subset (by rw [card_sdiff_of_subset hB]; omega)
  have hsp := sum_sdiff (f := w) hB
  rw [ht] at hle
  push_cast at hle
  obtain ⟨a,ha,hmax⟩ := exists_max_image A w (card_pos.mp (by omega))
  have hAe : (A.erase a).card = t + (p-1) := by rw [card_erase_of_mem ha]; omega
  obtain ⟨C,hC,hCc,hle2⟩ := small_part w t (p-1) (A.erase a)
    (fun b hb => h0 b (mem_of_mem_erase hb)) hAe
  have hCA : C ⊆ A := hC.trans (erase_subset _ _)
  have hrest2 := hc (A \ C) sdiff_subset (by rw [card_sdiff_of_subset hCA]; omega)
  have hsp2 := sum_sdiff (f := w) hCA
  have hse := add_sum_erase A w ha
  rw [hAe] at hle2
  have hcast : ((p-1 : ℕ) : ℝ) = p - 1 := by push_cast [Nat.cast_sub hp]; ring
  push_cast at hle2
  rw [hcast] at hle2
  have hw0 := h0 a ha
  have hsq : ∑ b ∈ A, w b ^ 2 ≤ w a * ∑ b ∈ A, w b := by
    rw [mul_sum]
    refine sum_le_sum fun b hb => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hmax b hb) (h0 b hb)
  have hR : 0 ≤ ∑ b ∈ A.erase a, w b := sum_nonneg fun b hb => h0 b (mem_of_mem_erase hb)
  generalize ∑ b ∈ A, w b = H at *
  generalize ∑ b ∈ A, w b ^ 2 = Q at *
  generalize ∑ b ∈ A.erase a, w b = R at *
  generalize w a = z at *
  generalize (p:ℝ) = P at *
  constructor
  · have : P*(H-1) ≤ t := by nlinarith
    linarith
  · have e1 : (P-1+t:ℝ)*(H-1) ≤ t*R := by nlinarith
    have e2 : R ≤ H^2 - Q := by nlinarith
    have e3 : (P-1+t:ℝ)*(H-1)*s ≤ t*R*s := mul_le_mul_of_nonneg_right e1 hs0
    have e4 : (P-1+s:ℝ)*(H-1)*t ≤ (P-1+t:ℝ)*(H-1)*s := by
      have : 0 ≤ (P-1)*(H-1)*(s-t) := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      nlinarith
    have e5 : (P-1+s:ℝ)*(H-1) ≤ s*R := by
      refine le_of_mul_le_mul_right ?_ (show (0:ℝ) < t by linarith)
      nlinarith
    exact e5.trans (mul_le_mul_of_nonneg_left e2 hs0)

/-- The spectral test in polynomial form. -/
theorem quartic_absurd {a b u w n t t1 X E m : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hu : 0 < u)
    (hw : 0 ≤ w) (hn : 0 ≤ n) (ht : 0 < t)
    (hX : (u+1)*t^2+2*n*t+w*n ≤ u*X) (hXE : X ≤ E)
    (hfour : (a+b*(t+2))*X ≤ 2*b*((1+t)*t*(2+t)^2))
    (ht1 : 0 < t1) (hE : u*E ≤ (u+1)*t1^2+2*n*t1+w*n)
    (hm : m ≤ (a+2*b)*(u+1)+2*b*n) (hm' : m ≤ 16*b*u) (hu1 : 1 ≤ u)
    (hg : 8*b*u*t1+16*b*u*t1^2+(10*b*u-b*(u+1))*t1^3+2*b*u*t1^4 <
      (a+2*b)*w*n + ((a+2*b)*2*n+b*(w*n))*t1 + m*t1^2) : False := by
  have hbu : 0 < b*u := mul_pos hb hu
  have hle : t ≤ t1 := by
    by_contra! hlt
    have h1 : u*X ≤ u*E := mul_le_mul_of_nonneg_left hXE hu.le
    have h2 : (u+1)*t1^2 < (u+1)*t^2 := by
      have : t1^2 < t^2 := by nlinarith
      exact mul_lt_mul_of_pos_left this (by linarith)
    have h3 : 2*n*t1 ≤ 2*n*t := mul_le_mul_of_nonneg_left hlt.le (by linarith)
    linarith
  have h1 : (a+b*(t+2))*((u+1)*t^2+2*n*t+w*n) ≤ u*(2*b*((1+t)*t*(2+t)^2)) := by
    have e1 := mul_le_mul_of_nonneg_left hX (show 0 ≤ a+b*(t+2) by positivity)
    have e2 := mul_le_mul_of_nonneg_left hfour hu.le
    linarith
  have hf : (a+2*b)*w*n + ((a+2*b)*2*n+b*(w*n) - 8*b*u)*t - (16*b*u-m)*t^2
      - (10*b*u-b*(u+1))*t^3 - 2*b*u*t^4 ≤ 0 := by
    have e3 := mul_le_mul_of_nonneg_right hm (sq_nonneg t)
    linarith
  have k3 : 0 ≤ 10*b*u-b*(u+1) := by nlinarith
  have k2 : 0 ≤ 16*b*u-m := by linarith
  have c0 : 0 ≤ (a+2*b)*w*n := by positivity
  have d0 : 0 ≤ t1-t := by linarith
  have d2 : 0 ≤ t1^2-t^2 := by nlinarith
  have d3 : 0 ≤ t1^3-t^3 := by nlinarith [mul_nonneg d0 (sq_nonneg t),mul_nonneg d2 ht1.le]
  have q0 := mul_nonneg c0 d0
  have q2 := mul_nonneg (mul_nonneg k2 (mul_pos ht ht1).le) d0
  have q3 := mul_nonneg (mul_nonneg k3 (mul_pos ht ht1).le) d2
  have q4 := mul_nonneg (mul_nonneg (show 0 ≤ 2*b*u by linarith) (mul_pos ht ht1).le) d3
  have p1 := mul_le_mul_of_nonneg_left hf ht1.le
  have p2 := mul_lt_mul_of_pos_left hg ht
  linarith

/-- The spectral test. -/
theorem Level.reject (h : Level r T) {M p n : ℕ} (hM : ∀ i, deg T i ≤ M) (h4 : 4 ≤ M)
    (hp1 : 1 ≤ p) (hp : p < M) (hpr : (M-2)*(p+1)+3 ≤ r) (hn : Fintype.card ι = n)
    (hn1 : r+2 ≤ n) (hn2 : n ≤ 2*r+2) {E t1 m : ℝ} (hE : ((∑ i, (deg T i - p) : ℕ) : ℝ) ≤ p*E)
    (ht1 : 0 < t1)
    (hEt : ((n:ℝ)-r-1)*E ≤ ((n:ℝ)-r-1+1)*t1^2+2*n*t1+(2*r+2-n)*n)
    (hm : m ≤ (((M:ℝ)-1)+2*(M-p))*((n:ℝ)-r-1+1)+2*(M-p)*n) (hm' : m ≤ 16*((M:ℝ)-p)*(n-r-1))
    (hg : 8*((M:ℝ)-p)*(n-r-1)*t1+16*(M-p)*(n-r-1)*t1^2+
        (10*(M-p)*(n-r-1)-(M-p)*((n:ℝ)-r-1+1))*t1^3+2*(M-p)*(n-r-1)*t1^4 <
      (((M:ℝ)-1)+2*(M-p))*(2*r+2-n)*n +
        ((((M:ℝ)-1)+2*(M-p))*2*n+(M-p)*((2*r+2-n)*n))*t1 + m*t1^2) : False := by
  obtain ⟨u,hu⟩ : ∃ u, n = r+1+u := ⟨n-r-1,by omega⟩
  have hr : M+3 ≤ r := by
    obtain ⟨k,rfl⟩ : ∃ k, M = k+4 := ⟨M-4,by omega⟩
    rw [show k+4-2 = k+2 by omega] at hpr
    nlinarith
  have hdiag (i : ι) : 0 < T i i := by
    by_contra! hc
    have := h.diag hc
    have := hM i
    omega
  obtain ⟨T',h',h1,hT⟩ := h.normalize hdiag
  have hnb (i : ι) : nb T' i = nb T i := by
    ext j; rw [mem_nb,mem_nb,hT]
  have hd' (i : ι) : deg T' i = deg T i := by rw [deg_eq,deg_eq,hnb]
  have hM' (i : ι) : deg T' i ≤ M := by rw [hd']; exact hM i
  have hrow (i : ι) (s : ℕ) (hs : deg T i ≤ p + s) := row_bounds' (fun j => T' i j ^ 2) (nb T' i)
    (fun _ _ => sq_nonneg _) hp1 s (by rw [← deg_eq,hd']; exact hs)
    fun B hB hB5 => h'.top h1 hM' (Or.inl ⟨hp,hpr⟩) (by omega) i B hB hB5
  obtain ⟨l,hl,hq,hU⟩ := h'.square_bound h1 (u := u) (by rw [hn,hu])
  have hpr' : (0:ℝ) < p := by exact_mod_cast hp1
  have hMp : (0:ℝ) < (M:ℝ)-p := by
    have : (p:ℝ) < M := by exact_mod_cast hp
    linarith
  have hsum : ∑ i, (rowsq T' i - 1) = (∑ i, rowsq T' i) - n := by
    rw [sum_sub_distrib,sum_const,card_univ,hn,nsmul_eq_mul,mul_one]
  have hX : ∑ i, (rowsq T' i - 1) ≤ E := by
    refine le_of_mul_le_mul_left ?_ hpr'
    refine le_trans ?_ hE
    rw [mul_sum]
    push_cast
    refine sum_le_sum fun i _ => ?_
    have := (hrow i (deg T i - p) (by omega)).1
    rwa [← rowsq_eq] at this
  have hY : ((M:ℝ)-1) * ∑ i, (rowsq T' i - 1) ≤ (M-p) * ∑ i, (rowsq T' i ^ 2 - rowq T' i) := by
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := (hrow i (M-p) (by have := hM i; omega)).2
    rw [← rowsq_eq,← rowq_eq,Nat.cast_sub hp.le] at this
    have e : (p:ℝ)-1+((M:ℝ)-p) = M-1 := by ring
    rwa [e] at this
  have hur : (n:ℝ) = r+1+u := by exact_mod_cast hu
  have hu1 : (1:ℝ) ≤ u := by exact_mod_cast (show 1 ≤ u by omega)
  have hw : (n:ℝ) ≤ 2*r+2 := by exact_mod_cast hn2
  have hrow0 : (n:ℝ)-r-1 = u := by rw [hur]; ring
  rw [hrow0] at hEt hm hm' hg
  rw [hn] at hU
  rw [← hsum] at hU
  have hM1 : (0:ℝ) ≤ (M:ℝ)-1 := by
    have : (4:ℝ) ≤ M := by exact_mod_cast h4
    linarith
  have hq' : (u+1)*(l-1)^2+2*n*(l-1)+(2*r+2-n)*n ≤ u*∑ i, (rowsq T' i - 1) := by
    rw [hsum]
    have e : ((r:ℝ)+l)^2 + u*(r+l^2-n) = (u+1)*(l-1)^2+2*n*(l-1)+(2*r+2-n)*n := by rw [hur]; ring
    linarith
  refine quartic_absurd (a := (M:ℝ)-1) (b := M-p) (t := l-1) hMp hM1 (by linarith) (by linarith)
    (Nat.cast_nonneg _) (by linarith) hq' hX ?_ ht1 hEt hm hm' hu1 hg
  have e := mul_le_mul_of_nonneg_left hU hMp.le
  have e2 : (1+(l-1))*(l-1)*(2+(l-1))^2 = l*(l-1)*(l+1)^2 := by ring
  rw [e2]
  linarith

/-- All rows have norm at most one when `r > M(M-1)+1`. -/
theorem Level.reject_all (h : Level r T) {M : ℕ} (hM : ∀ i, deg T i ≤ M) (h3 : 3 ≤ M)
    (hr : M*(M-1)+2 ≤ r) (hn1 : r+2 ≤ Fintype.card ι) (hn2 : Fintype.card ι ≤ 2*r+2) : False := by
  obtain ⟨u,hu⟩ : ∃ u, Fintype.card ι = r+1+u := ⟨Fintype.card ι-r-1,by omega⟩
  have hdiag (i : ι) : 0 < T i i := by
    by_contra! hc
    have := h.diag hc
    have := hM i
    obtain ⟨k,rfl⟩ : ∃ k, M = k+3 := ⟨M-3,by omega⟩
    rw [show k+3-1 = k+2 by omega] at hr
    nlinarith
  obtain ⟨T',h',h1,hT⟩ := h.normalize hdiag
  have hnb (i : ι) : nb T' i = nb T i := by
    ext j; rw [mem_nb,mem_nb,hT]
  have hM' (i : ι) : deg T' i ≤ M := by rw [deg_eq,hnb,← deg_eq]; exact hM i
  have hrow (i : ι) : rowsq T' i ≤ 1 := by
    rw [rowsq_eq]
    exact h'.top h1 hM' (Or.inr ⟨rfl,hr⟩) h3 i _ Subset.rfl (by rw [← deg_eq]; exact hM' i)
  obtain ⟨l,hl,hq,_⟩ := h'.square_bound h1 hu
  have hsum : ∑ i, rowsq T' i ≤ Fintype.card ι := by
    refine (sum_le_sum fun i _ => hrow i).trans ?_
    simp
  have hur : (Fintype.card ι:ℝ) = r+1+u := by exact_mod_cast hu
  have hw : (Fintype.card ι:ℝ) ≤ 2*r+2 := by exact_mod_cast hn2
  rw [hur] at hsum hw
  have hu0 : (0:ℝ) ≤ u := Nat.cast_nonneg _
  have hr0 : (0:ℝ) ≤ r := Nat.cast_nonneg _
  have e1 : (u:ℝ) * ((∑ i, rowsq T' i) - r - l^2) ≤ u * u :=
    mul_le_mul_of_nonneg_left (by nlinarith) hu0
  have e2 : (u:ℝ) * u ≤ (r+1)*(r+1) := mul_self_le_mul_self hu0 (by linarith)
  have e3 : ((r:ℝ)+1)*(r+1) < (r+l)^2 := by nlinarith
  linarith

#print axioms Level.reject
#print axioms Level.reject_all
end ContactProofs.PaperA
