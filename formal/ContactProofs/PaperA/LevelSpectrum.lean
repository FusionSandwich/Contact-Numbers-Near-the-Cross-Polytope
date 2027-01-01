/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelCount
import ContactProofs.PaperA.ManyTrace
import ContactProofs.PaperA.RayleighBound

/-! # Spectral inequalities for normalized reduced matrices -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ}

/-- Rescaling the vertices. -/
theorem Level.scale (h : Level r T) {w : ι → ℝ} (hw : ∀ i, 0 < w i) :
    Level r (fun i j => w i * T i j * w j : Matrix ι ι ℝ) := by
  let T' : Matrix ι ι ℝ := fun i j => w i * T i j * w j
  have hm (y : ι → ℝ) (i : ι) : (T' *ᵥ y) i = w i * (T *ᵥ (fun j => w j * y j)) i := by
    simp only [T',mulVec,dotProduct,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hp (x y : ι → ℝ) : pair T' x y = pair T (fun j => w j * x j) (fun j => w j * y j) := by
    simp only [pair,dotProduct,hm]
    exact sum_congr rfl fun j _ => by ring
  refine ⟨fun i j => ?_,fun i j hij => ?_,?_,?_,?_,?_⟩
  · simp only [h.symm i j]; ring
  · exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hw i).le (h.off i j hij)) (hw j).le
  · obtain ⟨l,hl,hq⟩ := h.one
    refine ⟨fun i => l i * w i,fun i => mul_pos (hl i) (hw i),fun u hu => ?_⟩
    change 0 ≤ pair T' u u
    rw [hp]
    refine hq _ ?_
    rw [← hu]
    exact sum_congr rfl fun j _ => by ring
  · obtain ⟨z,hz,hn⟩ := h.neg
    refine ⟨fun i => (w i)⁻¹ * z i,fun i => mul_nonneg (inv_nonneg.mpr (hw i).le) (hz i),?_⟩
    change pair T' _ _ < 0
    rw [hp]
    have : (fun j => w j * ((w j)⁻¹ * z j)) = z := by
      funext j; rw [← mul_assoc,mul_inv_cancel₀ (hw j).ne',one_mul]
    rwa [this]
  · refine h.null.trans ?_
    let g : LinearMap.ker T.mulVecLin →ₗ[ℝ] LinearMap.ker T'.mulVecLin :=
      { toFun := fun u => ⟨fun i => (w i)⁻¹ * u.val i,by
          rw [LinearMap.mem_ker,mulVecLin_apply]
          funext i
          rw [hm]
          have : (fun j => w j * ((w j)⁻¹ * u.val j)) = u.val := by
            funext j; rw [← mul_assoc,mul_inv_cancel₀ (hw j).ne',one_mul]
          have hk : T *ᵥ u.val = 0 := LinearMap.mem_ker.mp u.property
          rw [this,hk]
          simp⟩
        map_add' := fun u v => by
          apply Subtype.ext; funext i; exact mul_add _ _ _
        map_smul' := fun a v => by
          apply Subtype.ext; funext i; exact mul_left_comm _ _ _ }
    refine LinearMap.finrank_le_finrank_of_injective (f := g) fun u v huv => ?_
    apply Subtype.ext
    funext i
    have := congrFun (congrArg Subtype.val huv) i
    exact mul_left_cancel₀ (inv_ne_zero (hw i).ne') this
  · intro y hy hne hk
    have hfil : (univ.filter fun i => (T' *ᵥ y) i ≠ 0) =
        univ.filter fun i => (T *ᵥ (fun j => w j * y j)) i ≠ 0 := by
      ext i
      simp only [mem_filter,mem_univ,true_and,hm]
      rw [mul_ne_zero_iff]
      exact and_iff_right (hw i).ne'
    change r ≤ (univ.filter fun i => (T' *ᵥ y) i ≠ 0).card + 2
    rw [hfil]
    refine h.sphere _ (fun i => mul_nonneg (hw i).le (hy i)) ?_ ?_
    · intro he
      exact hne (funext fun i => (mul_eq_zero.mp (congrFun he i)).resolve_left (hw i).ne')
    · intro i hi
      have h1 := hk i (right_ne_zero_of_mul hi)
      change (T' *ᵥ y) i = 0 at h1
      rw [hm] at h1
      exact (mul_eq_zero.mp h1).resolve_left (hw i).ne'

/-- A reduced matrix with positive diagonal can be given diagonal one, with the same graph. -/
theorem Level.normalize (h : Level r T) (hd : ∀ i, 0 < T i i) :
    ∃ T' : Matrix ι ι ℝ, Level r T' ∧ (∀ i, T' i i = 1) ∧ ∀ i j, T' i j ≠ 0 ↔ T i j ≠ 0 := by
  have hw (i : ι) : 0 < (Real.sqrt (T i i))⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (hd i))
  refine ⟨_,h.scale hw,fun i => ?_,fun i j => ?_⟩
  · have := Real.mul_self_sqrt (hd i).le
    have hs := (Real.sqrt_pos.mpr (hd i)).ne'
    field_simp
    nlinarith
  · rw [mul_ne_zero_iff,mul_ne_zero_iff]
    exact ⟨fun h => h.1.2,fun h => ⟨⟨(hw i).ne',h⟩,(hw j).ne'⟩⟩

/-- The squared weights. -/
def sqw (T : Matrix ι ι ℝ) (i j : ι) : ℝ := if i = j then 0 else T i j ^ 2

def rowsq (T : Matrix ι ι ℝ) (i : ι) : ℝ := ∑ j, sqw T i j
def rowq (T : Matrix ι ι ℝ) (i : ι) : ℝ := ∑ j, sqw T i j ^ 2

/-- The numbers entering the spectral argument: the spectrum of `F = I-T`. -/
theorem Level.spectrum (h : Level r T) (h1 : ∀ i, T i i = 1) :
    ∃ (μ : ι → ℝ) (k : ι), 1 < μ k ∧ (∀ i, i ≠ k → μ i ≤ 1) ∧ (∀ i, -μ k ≤ μ i) ∧
      (∑ i, μ i) = 0 ∧ r ≤ (univ.filter fun i => μ i = 1).card ∧
      (∑ i, μ i ^ 2) = ∑ i, rowsq T i ∧ 0 ≤ ∑ i, μ i ^ 3 ∧
      (∑ i, (rowsq T i ^ 2 - rowq T i)) ≤ ∑ i, (1 - μ i ^ 2)^2 := by
  let F : Matrix ι ι ℝ := 1 - T
  have hF (i j : ι) : F i j = if i = j then 0 else -T i j := by
    by_cases hij : i = j
    · subst j; simp [F,h1]
    · simp [F,hij]
  have hF0 (i j : ι) : 0 ≤ F i j := by
    rw [hF]
    split
    · exact le_rfl
    · have := h.off i j ‹_›; linarith
  have hFs (i j : ι) : F i j = F j i := by
    rw [hF,hF]
    by_cases hij : i = j
    · subst j; rfl
    · rw [if_neg hij,if_neg (Ne.symm hij),h.symm]
  have hs : F.IsHermitian := isHermitian_iff_isSymm.mpr (IsSymm.ext fun i j => hFs j i)
  have hT : 1 - F = T := by simp [F]
  have hsq (i j : ι) : F i j ^ 2 = sqw T i j := by
    rw [hF,sqw]
    split <;> ring
  let e : ι → ι → ℝ := fun i => ⇑(hs.eigenvectorBasis i)
  have hev (i : ι) : T *ᵥ e i = (1 - hs.eigenvalues i) • e i := by
    rw [← hT,sub_mulVec,one_mulVec,hs.mulVec_eigenvectorBasis,sub_smul,one_smul]
  have ho (i j : ι) : e i ⬝ᵥ e j = if j = i then (1 : ℝ) else 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct] using
      (orthonormal_iff_ite.mp hs.eigenvectorBasis.orthonormal j i)
  have hp (i j : ι) : pair T (e i) (e j) = if j = i then 1 - hs.eigenvalues j else 0 := by
    rw [pair,hev,dotProduct_smul,ho,smul_eq_mul]
    split <;> simp
  have hatmost (i j : ι) (hi : 1 < hs.eigenvalues i) (hj : 1 < hs.eigenvalues j) : i = j := by
    by_contra hne
    obtain ⟨l,hl,hq⟩ := h.one
    by_cases ha : l ⬝ᵥ e i = 0
    · have := hq _ ha
      rw [hp,if_pos rfl] at this
      linarith
    · have hu := hq ((l ⬝ᵥ e j) • e i + (-(l ⬝ᵥ e i)) • e j) (by
        rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]; ring)
      rw [pair_add_left,pair_add_right,pair_add_right,pair_smul_left,pair_smul_left,
        pair_smul_left,pair_smul_left,pair_smul_right,pair_smul_right,pair_smul_right,
        pair_smul_right,hp,hp,hp,hp,if_pos rfl,if_pos rfl,if_neg hne,if_neg (Ne.symm hne)] at hu
      have ha2 : 0 < (l ⬝ᵥ e i)^2 := by positivity
      nlinarith [sq_nonneg (l ⬝ᵥ e j)]
  have hex : ∃ k, 1 < hs.eigenvalues k := by
    by_contra! hc
    obtain ⟨z,_,hz⟩ := h.neg
    have hr := real_rayleigh hs hc z
    rw [pair,← hT,sub_mulVec,one_mulVec,dotProduct_sub] at hz
    linarith
  obtain ⟨k,hk⟩ := hex
  have hmax (i : ι) : hs.eigenvalues i ≤ hs.eigenvalues k := by
    by_contra! hc
    have := hatmost i k (hk.trans hc) hk
    rw [this] at hc
    exact lt_irrefl _ hc
  refine ⟨hs.eigenvalues,k,hk,?_,negative_bound hs hF0 hmax,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_contra! hc
    exact hi (hatmost i k hc hk)
  · rw [← many_trace hs]
    simp [trace,hF]
  · rw [← multiplicity_one hs,hT]
    exact h.null
  · rw [← many_square hs]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => hsq i j
  · rw [← many_trace_cube hs]
    exact cube_nonnegative hF0
  · rw [← many_fourth hs]
    have hent (i j : ι) (hij : i ≠ j) :
        ∑ k, sqw T i k * sqw T k j ≤ ((1 - F^2 : Matrix ι ι ℝ) i j)^2 := by
      have h2 : (1 - F^2 : Matrix ι ι ℝ) i j = -∑ k, F i k * F k j := by
        rw [Matrix.sub_apply,Matrix.one_apply_ne hij,sq,Matrix.mul_apply]; ring
      rw [h2,neg_sq]
      refine le_trans (le_of_eq (sum_congr rfl fun k _ => ?_))
        (sum_sq_le_sq_sum_of_nonneg fun k _ => mul_nonneg (hF0 i k) (hF0 k j))
      rw [mul_pow,hsq,hsq]
    have hsym (i j : ι) : sqw T i j = sqw T j i := by rw [← hsq,← hsq,hFs]
    calc ∑ k, (rowsq T k ^ 2 - rowq T k)
        = ∑ k, ∑ i, ∑ j, if i = j then 0 else sqw T i k * sqw T k j := by
          refine sum_congr rfl fun k _ => ?_
          have h3 : ∑ i, ∑ j, sqw T i k * sqw T k j = rowsq T k ^ 2 := by
            rw [sq,rowsq,sum_mul_sum]
            exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsym i k]
          have h4 : ∑ i, ∑ j, (if i = j then sqw T i k * sqw T k j else 0) = rowq T k := by
            rw [rowq]
            refine sum_congr rfl fun i _ => ?_
            rw [sum_ite_eq,if_pos (mem_univ _),hsym i k,sq]
          rw [← h3,← h4,← sum_sub_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [← sum_sub_distrib]
          exact sum_congr rfl fun j _ => by split <;> simp
      _ = ∑ i, ∑ j, ∑ k, if i = j then 0 else sqw T i k * sqw T k j := by
          rw [sum_comm]
          exact sum_congr rfl fun i _ => sum_comm
      _ ≤ _ := by
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          by_cases hij : i = j
          · simp only [hij,if_true,sum_const_zero]
            exact sq_nonneg _
          · simp only [hij,if_false]
            exact hent i j hij

/-- Lower bound for the sum of the squared weights. -/
theorem Level.square_bound (h : Level r T) (h1 : ∀ i, T i i = 1) {u : ℕ}
    (hu : Fintype.card ι = r + 1 + u) :
    ∃ l : ℝ, 1 < l ∧ ((r:ℝ)+l)^2 ≤ u * ((∑ i, rowsq T i) - r - l^2) ∧
      (∑ i, (rowsq T i ^ 2 - rowq T i)) + (l+1)*((∑ i, rowsq T i) - Fintype.card ι) ≤
        2*l*(l-1)*(l+1)^2 := by
  obtain ⟨μ,k,hk,hle,hge,h0,hr,h2,h3,h4⟩ := h.spectrum h1
  refine ⟨μ k,hk,?_,?_⟩
  · obtain ⟨A,hA,hAc⟩ := exists_subset_card_eq hr
    have hkA : k ∉ A := fun hm => by
      have := (mem_filter.mp (hA hm)).2
      linarith
    let R := univ \ insert k A
    have hRc : R.card = u := by
      rw [card_sdiff_of_subset (subset_univ _),card_insert_of_notMem hkA,card_univ,hu,hAc]
      omega
    have hsplit (f : ℝ → ℝ) : ∑ i, f (μ i) = f (μ k) + r * f 1 + ∑ i ∈ R, f (μ i) := by
      have := sum_sdiff (f := fun i => f (μ i)) (subset_univ (insert k A))
      rw [← this,sum_insert hkA,sum_congr rfl (fun i hi => by rw [(mem_filter.mp (hA hi)).2] :
        ∀ i ∈ A, f (μ i) = f 1),sum_const,nsmul_eq_mul,hAc]
      ring
    have e1 := hsplit id
    have e2 := hsplit (fun x => x^2)
    simp only [id] at e1
    have hcs := sq_sum_le_card_mul_sum_sq (s := R) (f := μ)
    rw [hRc] at hcs
    have h5 : ∑ i ∈ R, μ i = -((r:ℝ)+μ k) := by linarith
    have h6 : ∑ i ∈ R, μ i ^ 2 = (∑ i, rowsq T i) - r - μ k^2 := by linarith
    rw [h5,h6,neg_sq] at hcs
    exact hcs
  · let q : ℝ → ℝ := fun x => (μ k + x)*(1-x)*(1+x)^2
    have hq : q (μ k) ≤ ∑ i, q (μ i) := by
      rw [← add_sum_erase _ _ (mem_univ k)]
      refine le_add_of_nonneg_right (sum_nonneg fun i hi => ?_)
      have a := hle i (mem_erase.mp hi).1
      have b := hge i
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sq_nonneg _)
    have he : ∑ i, q (μ i) = μ k * (Fintype.card ι : ℝ) + (1+μ k) * (∑ i, μ i) +
        (1-μ k)*(∑ i, μ i^2) - (1+μ k)*(∑ i, μ i^3) -
        ((∑ i, (1-μ i^2)^2) - Fintype.card ι + 2*∑ i, μ i^2) := by
      have hc : (Fintype.card ι : ℝ) = ∑ _i : ι, (1:ℝ) := by simp
      rw [hc]
      simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by simp only [q]; ring
    rw [he,h0,h2] at hq
    have h5 := mul_nonneg (show 0 ≤ 1+μ k by linarith) h3
    simp only [q] at hq
    nlinarith

end ContactProofs.PaperA
