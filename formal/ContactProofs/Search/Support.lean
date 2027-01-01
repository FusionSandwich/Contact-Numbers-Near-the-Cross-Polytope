/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelTools

/-! # Supports of kernel vectors

In a reduced matrix at level `r` every set of more than `n-r` indices contains two disjoint
connected sets with the same outside neighbors: the positive and the negative part of a kernel
vector of smallest support. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ}

/-- Every splitting of `P` is crossed by an edge. -/
def Tied (T : Matrix ι ι ℝ) (P : Finset ι) : Prop :=
  ∀ C ⊆ P, C.Nonempty → C ≠ P → ∃ i ∈ C, ∃ j ∈ P, j ∉ C ∧ T i j ≠ 0

/-- The positive and negative part of a kernel vector of smallest support. -/
structure Twin (r : ℕ) (T : Matrix ι ι ℝ) (P Q : Finset ι) : Prop where
  leftNe : P.Nonempty
  rightNe : Q.Nonempty
  disj : Disjoint P Q
  left : Tied T P
  right : Tied T Q
  out : ∀ x, x ∉ P → x ∉ Q → ((∃ p ∈ P, T x p ≠ 0) ↔ ∃ q ∈ Q, T x q ≠ 0)
  size : ((∃ p ∈ P, ∃ q ∈ Q, T p q ≠ 0) ∧ r + 1 ≤ (P ∪ bd T P).card ∧ r + 1 ≤ (Q ∪ bd T Q).card) ∨
    ((∀ p ∈ P, ∀ q ∈ Q, T p q = 0) ∧ r ≤ (bd T P).card + 2 ∧ r ≤ (bd T Q).card + 2)

namespace Level

/-- The form is nonnegative on the complement of a negative direction. -/
theorem perp (h : Level r T) {z w : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (hn : pair T z z < 0)
    (ho : pair T z w = 0) : 0 ≤ pair T w w := by
  obtain ⟨l,hl,hp⟩ := h.one
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp [pair] at hn
  have ha := dot_pos hl hz hz0
  have hu := hp ((l ⬝ᵥ z) • w + (-(l ⬝ᵥ w)) • z) (by
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]; ring)
  rw [pair_add_left,pair_add_right,pair_add_right,pair_smul_left,pair_smul_left,pair_smul_left,
    pair_smul_left,pair_smul_right,pair_smul_right,pair_smul_right,pair_smul_right,
    pair_comm h.symm w z,ho] at hu
  by_contra! hc
  have h1 : (l ⬝ᵥ z)*((l ⬝ᵥ z)*pair T w w) < 0 := by
    have := mul_pos ha ha
    nlinarith
  have h2 : (l ⬝ᵥ w)*((l ⬝ᵥ w)*pair T z z) ≤ 0 := by nlinarith [mul_self_nonneg (l ⬝ᵥ w)]
  linarith

theorem radical (h : Level r T) {z w : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (hn : pair T z z < 0)
    (ho : pair T z w = 0) (hw : pair T w w ≤ 0) : T *ᵥ w = 0 := by
  have key (y : ι → ℝ) : pair T y w = 0 := by
    let y' : ι → ℝ := y + (-(pair T z y)/pair T z z) • z
    have hy : pair T z y' = 0 := by
      simp only [y',pair_add_right,pair_smul_right]
      rw [div_mul_cancel₀ _ hn.ne]
      ring
    have hyw : pair T y' w = pair T y w := by
      simp only [y',pair_add_left,pair_smul_left,ho]
      ring
    have hq (t : ℝ) : 0 ≤ pair T w w + 2*t*pair T y' w + t*t*pair T y' y' := by
      have := h.perp hz hn (w := w + t • y') (by
        rw [pair_add_right,pair_smul_right,ho,hy]; ring)
      rw [pair_add_left,pair_add_right,pair_add_right,pair_smul_left,pair_smul_left,
        pair_smul_right,pair_smul_right,pair_comm h.symm w y'] at this
      linarith
    rw [← hyw]
    by_contra hb
    have ha : 0 ≤ pair T y' y' := h.perp hz hn hy
    have h1 := hq (-(pair T y' w)/(pair T y' y' + 1))
    have h2 : 0 < pair T y' y' + 1 := by linarith
    have h3 : 2*(-(pair T y' w)/(pair T y' y' + 1))*pair T y' w +
        (-(pair T y' w)/(pair T y' y' + 1))*(-(pair T y' w)/(pair T y' y' + 1))*pair T y' y' =
        -(pair T y' w)^2*(pair T y' y' + 2)/(pair T y' y' + 1)^2 := by
      field_simp
      ring
    have h4 : 0 < (pair T y' w)^2*(pair T y' y' + 2)/(pair T y' y' + 1)^2 := by positivity
    have h5 : -(pair T y' w)^2*(pair T y' y' + 2)/(pair T y' y' + 1)^2 =
        -((pair T y' w)^2*(pair T y' y' + 2)/(pair T y' y' + 1)^2) := by ring
    linarith
  funext i
  have := key (Pi.single i 1)
  simpa [pair] using this

/-- Two orthogonal nonnegative vectors of nonpositive energy span a kernel vector. -/
theorem two (h : Level r T) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (haa : pair T a a ≤ 0) (hbb : pair T b b ≤ 0) (hab : pair T a b = 0) :
    ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧ T *ᵥ (s • a + t • b) = 0 := by
  obtain ⟨z,hz,hn⟩ := h.neg
  have h1 : pair T z a ≠ 0 := fun he => absurd (h.balance hz ha hn ha0 he) (not_lt.mpr haa)
  have h2 : pair T z b ≠ 0 := fun he => absurd (h.balance hz hb hn hb0 he) (not_lt.mpr hbb)
  refine ⟨pair T z b,-(pair T z a),h2,neg_ne_zero.mpr h1,h.radical hz hn ?_ ?_⟩
  · rw [pair_add_right,pair_smul_right,pair_smul_right]; ring
  · rw [pair_add_left,pair_add_right,pair_add_right,pair_smul_left,pair_smul_left,pair_smul_left,
      pair_smul_left,pair_smul_right,pair_smul_right,pair_smul_right,pair_smul_right,
      pair_comm h.symm b a,hab]
    nlinarith [mul_self_nonneg (pair T z a),mul_self_nonneg (pair T z b)]

/-- A kernel vector inside `Z`. -/
theorem kernel_in (h : Level r T) (Z : Finset ι) (hZ : Fintype.card ι + 1 ≤ Z.card + r) :
    ∃ u : ι → ℝ, u ≠ 0 ∧ T *ᵥ u = 0 ∧ ∀ i, i ∉ Z → u i = 0 := by
  by_contra! hc
  let g : LinearMap.ker T.mulVecLin →ₗ[ℝ] (↥(univ \ Z) → ℝ) :=
    { toFun := fun u i => u.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    by_contra h0
    obtain ⟨i,hi,hi'⟩ := hc u.val (fun he => h0 (Subtype.ext he)) (by
      have := u.property
      rwa [LinearMap.mem_ker,mulVecLin_apply] at this)
    exact hi' (congrFun hu ⟨i,by simp [hi]⟩)
  have h1 := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_pi,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ] at h1
  have := h.null
  have := card_le_univ Z
  omega

/-- The restriction of a vector to a set. -/
def cut (u : ι → ℝ) (C : Finset ι) : ι → ℝ := fun i => if i ∈ C then u i else 0

theorem mulVec_cut (u : ι → ℝ) (C : Finset ι) (i : ι) :
    (T *ᵥ cut u C) i = ∑ j ∈ C, T i j * u j := by
  simp only [mulVec,dotProduct,cut,mul_ite,mul_zero]
  rw [← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

theorem pair_cut (u x : ι → ℝ) (C : Finset ι) :
    pair T (cut u C) x = ∑ i ∈ C, u i * (T *ᵥ x) i := by
  simp only [pair,dotProduct,cut,ite_mul,zero_mul]
  rw [← sum_filter]
  exact sum_congr (by ext; simp) fun _ _ => rfl

/-- One half of the theorem. The other half is this one for `-u`. -/
theorem half (h : Level r T) {u : ι → ℝ} (hu : T *ᵥ u = 0)
    (hmin : ∀ w : ι → ℝ, w ≠ 0 → T *ᵥ w = 0 → (∀ i, u i = 0 → w i = 0) → ∀ i, w i = 0 → u i = 0)
    {P Q : Finset ι} (hP : ∀ i, i ∈ P ↔ 0 < u i) (hQ : ∀ i, i ∈ Q ↔ u i < 0) (hQ0 : Q.Nonempty)
    (hP0 : P.Nonempty) :
    Tied T P ∧ (∀ x, x ∉ P → x ∉ Q → (∃ p ∈ P, T x p ≠ 0) → ∃ q ∈ Q, T x q ≠ 0) ∧
      ((∃ p ∈ P, ∃ q ∈ Q, T p q ≠ 0) → r + 1 ≤ (P ∪ bd T P).card) ∧
      ((∀ p ∈ P, ∀ q ∈ Q, T p q = 0) → r ≤ (bd T P).card + 2) := by
  have hrow (i : ι) : (T *ᵥ cut u P) i + (T *ᵥ cut u Q) i = 0 := by
    have : cut u P + cut u Q = u := by
      funext i
      simp only [Pi.add_apply,cut,hP,hQ]
      rcases lt_trichotomy (u i) 0 with h | h | h
      · rw [if_neg (by linarith),if_pos h]; ring
      · rw [h]; simp
      · rw [if_pos h,if_neg (by linarith)]; ring
    rw [← Pi.add_apply,← mulVec_add,this,hu]; rfl
  have hq (i : ι) (hi : i ∉ Q) (j : ι) (hj : j ∈ Q) : 0 ≤ T i j * u j :=
    mul_nonneg_of_nonpos_of_nonpos (h.off i j (fun e => hi (e ▸ hj))) ((hQ j).mp hj).le
  have hQpos (i : ι) (hi : i ∉ Q) : 0 ≤ (T *ᵥ cut u Q) i := by
    rw [mulVec_cut]; exact sum_nonneg (hq i hi)
  have hQstr (i : ι) (hi : i ∉ Q) (j : ι) (hj : j ∈ Q) (hT : T i j ≠ 0) :
      0 < (T *ᵥ cut u Q) i := by
    rw [mulVec_cut]
    refine sum_pos' (hq i hi) ⟨j,hj,lt_of_le_of_ne (hq i hi j hj) (Ne.symm ?_)⟩
    exact mul_ne_zero hT ((hQ j).mp hj).ne
  have hPQ (i : ι) (hi : i ∈ P) : i ∉ Q := fun hq => by
    have := (hP i).mp hi; have := (hQ i).mp hq; linarith
  have hnn (C : Finset ι) (hC : C ⊆ P) (i : ι) : 0 ≤ cut u C i := by
    unfold cut; split_ifs with hi
    · exact ((hP i).mp (hC hi)).le
    · exact le_rfl
  have hne (C : Finset ι) (hC : C ⊆ P) (h0 : C.Nonempty) : cut u C ≠ 0 := by
    obtain ⟨i,hi⟩ := h0
    intro he
    have := congrFun he i
    simp only [cut,hi,if_true,Pi.zero_apply] at this
    exact ((hP i).mp (hC hi)).ne' this
  refine ⟨?_,?_,?_,?_⟩
  · intro C hC hC0 hCP
    by_contra! hc
    have hD0 : (P \ C).Nonempty := by
      rw [sdiff_nonempty]; exact fun hs => hCP (hC.antisymm hs)
    have split (i : ι) : (T *ᵥ cut u P) i = (T *ᵥ cut u C) i + (T *ᵥ cut u (P \ C)) i := by
      rw [mulVec_cut,mulVec_cut,mulVec_cut,add_comm,sum_sdiff hC]
    have hCi (i : ι) (hi : i ∈ C) : (T *ᵥ cut u (P \ C)) i = 0 := by
      rw [mulVec_cut]
      refine sum_eq_zero fun j hj => ?_
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hj
      rw [hc i hi j h1 h2,zero_mul]
    have hDi (i : ι) (hi : i ∈ P \ C) : (T *ᵥ cut u C) i = 0 := by
      rw [mulVec_cut]
      refine sum_eq_zero fun j hj => ?_
      obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
      rw [h.symm,hc j hj i h1 h2,zero_mul]
    obtain ⟨s,t,hs,ht,hst⟩ := h.two (hnn C hC) (hnn _ sdiff_subset) (hne C hC hC0)
      (hne _ sdiff_subset hD0) (by
        rw [pair_cut]
        refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos ((hP i).mp (hC hi)).le ?_
        have h1 := hrow i; rw [split,hCi i hi] at h1
        have := hQpos i (hPQ i (hC hi)); linarith) (by
        rw [pair_cut]
        refine sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos
          ((hP i).mp (sdiff_subset hi)).le ?_
        have h1 := hrow i; rw [split,hDi i hi] at h1
        have := hQpos i (hPQ i (sdiff_subset hi)); linarith) (by
        rw [pair_cut]; exact sum_eq_zero fun i hi => by rw [hCi i hi,mul_zero])
    obtain ⟨c,hcC⟩ := hC0
    obtain ⟨q,hqQ⟩ := hQ0
    have hzero := hmin _ (fun he => by
      have := congrFun he c
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,cut,hcC,mem_sdiff,not_true,and_false,
        if_true,if_false,mul_zero,add_zero,Pi.zero_apply] at this
      exact mul_ne_zero hs ((hP c).mp (hC hcC)).ne' this) hst (fun i hi => by
      have : i ∉ P := fun hp => ((hP i).mp hp).ne' hi
      have hc' : i ∉ C := fun hm => this (hC hm)
      simp [cut,this,hc']) q (by
      have : q ∉ P := fun hp => hPQ q hp hqQ
      have hc' : q ∉ C := fun hm => this (hC hm)
      simp [cut,this,hc'])
    exact ((hQ q).mp hqQ).ne hzero
  · intro x hxP hxQ ⟨p,hp,hT⟩
    by_contra! hc
    have h0 : (T *ᵥ cut u Q) x = 0 := by
      rw [mulVec_cut]; exact sum_eq_zero fun j hj => by rw [hc j hj,zero_mul]
    have h1 := hrow x
    rw [h0,add_zero,mulVec_cut] at h1
    have hs (j : ι) (hj : j ∈ P) : T x j * u j ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (h.off x j (fun e => hxP (e ▸ hj))) ((hP j).mp hj).le
    have := (sum_eq_zero_iff_of_nonpos hs).mp h1 p hp
    exact mul_ne_zero hT ((hP p).mp hp).ne' this
  · rintro ⟨p,hp,q,hq',hT⟩
    have hneg : pair T (cut u P) (cut u P) < 0 := by
      rw [pair_cut]
      have hle (i : ι) (hi : i ∈ P) : u i * (T *ᵥ cut u P) i ≤ 0 := by
        have h1 := hrow i
        have h2 := hQpos i (hPQ i hi)
        exact mul_nonpos_of_nonneg_of_nonpos ((hP i).mp hi).le (by linarith)
      refine sum_neg' hle ⟨p,hp,?_⟩
      have h1 := hrow p
      have h2 := hQstr p (hPQ p hp) q hq' hT
      exact mul_neg_of_pos_of_neg ((hP p).mp hp) (by linarith)
    obtain ⟨K,hK,hK0,hb⟩ := h.boundary (K := P) (fun i hi => by simp [cut,hi]) hneg
    have hd : Disjoint K (bd T K) := disjoint_left.mpr fun i hi hi' => (mem_bd.mp hi').1 hi
    have hsub : K ∪ bd T K ⊆ P ∪ bd T P := by
      intro i hi
      rcases mem_union.mp hi with hi | hi
      · exact mem_union_left _ (hK hi)
      · obtain ⟨-,k,hk,hT⟩ := mem_bd.mp hi
        by_cases hiP : i ∈ P
        · exact mem_union_left _ hiP
        · exact mem_union_right _ (mem_bd.mpr ⟨hiP,k,hK hk,hT⟩)
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hd] at h1
    have := hK0.card_pos
    omega
  · intro hno
    have hz (i : ι) (hi : i ∈ P) : (T *ᵥ cut u P) i = 0 := by
      have h1 := hrow i
      have h2 : (T *ᵥ cut u Q) i = 0 := by
        rw [mulVec_cut]
        exact sum_eq_zero fun j hj => by rw [hno i hi j hj,zero_mul]
      rwa [h2,add_zero] at h1
    refine (h.sphere (cut u P) (hnn P Subset.rfl) (hne P Subset.rfl hP0) (fun i hi => ?_)).trans
      (Nat.add_le_add_right (card_le_card fun i hi => ?_) 2)
    · by_cases hm : i ∈ P
      · exact hz i hm
      · exact absurd (by simp [cut,hm]) hi
    · have hi := (mem_filter.mp hi).2
      have hm : i ∉ P := fun hm => hi (hz i hm)
      rw [mulVec_cut] at hi
      obtain ⟨j,hj,hT⟩ := exists_ne_zero_of_sum_ne_zero hi
      refine mem_bd.mpr ⟨hm,j,hj,?_⟩
      rw [h.symm]
      exact left_ne_zero_of_mul hT

/-- Every set of more than `n-r` indices contains the two parts of a kernel vector. -/
theorem twins (h : Level r T) (Z : Finset ι) (hZ : Fintype.card ι + 1 ≤ Z.card + r) :
    ∃ P ⊆ Z, ∃ Q ⊆ Z, Twin r T P Q := by
  let good : ℕ → Prop := fun k => ∃ u : ι → ℝ, u ≠ 0 ∧ T *ᵥ u = 0 ∧ (∀ i, i ∉ Z → u i = 0) ∧
    (univ.filter fun i => u i ≠ 0).card = k
  have hex : ∃ k, good k := by
    obtain ⟨u,h1,h2,h3⟩ := h.kernel_in Z hZ
    exact ⟨_,u,h1,h2,h3,rfl⟩
  obtain ⟨u,hu0,hu,huZ,hcard⟩ := Nat.find_spec hex
  have hmin : ∀ w : ι → ℝ, w ≠ 0 → T *ᵥ w = 0 → (∀ i, u i = 0 → w i = 0) →
      ∀ i, w i = 0 → u i = 0 := by
    intro w hw0 hw hs i hi
    by_contra hui
    have hlt : (univ.filter fun i => w i ≠ 0).card < Nat.find hex := by
      rw [← hcard]
      refine card_lt_card ⟨fun j hj => ?_,fun hsub => ?_⟩
      · simp only [mem_filter,mem_univ,true_and] at hj ⊢
        exact fun h0 => hj (hs j h0)
      · have := hsub (mem_filter.mpr ⟨mem_univ i,hui⟩)
        simp [hi] at this
    exact Nat.find_min hex hlt ⟨w,hw0,hw,fun i hi => hs i (huZ i hi),rfl⟩
  let P := univ.filter fun i => 0 < u i
  let Q := univ.filter fun i => u i < 0
  have hP (i : ι) : i ∈ P ↔ 0 < u i := by simp [P]
  have hQ (i : ι) : i ∈ Q ↔ u i < 0 := by simp [Q]
  have sign (w : ι → ℝ) (hw0 : w ≠ 0) (hw : T *ᵥ w = 0) : ∃ i, w i < 0 := by
    by_contra! hc
    obtain ⟨z,hz,hn⟩ := h.neg
    have h1 : pair T z w = 0 := by simp [pair,hw]
    have h2 : pair T w w = 0 := by simp [pair,hw]
    exact absurd (h.balance hz hc hn hw0 h1) (by rw [h2]; exact lt_irrefl _)
  have hQ0 : Q.Nonempty := by
    obtain ⟨i,hi⟩ := sign u hu0 hu
    exact ⟨i,(hQ i).mpr hi⟩
  have hun : T *ᵥ (-u) = 0 := by rw [mulVec_neg,hu,neg_zero]
  have hP0 : P.Nonempty := by
    obtain ⟨i,hi⟩ := sign (-u) (neg_ne_zero.mpr hu0) hun
    exact ⟨i,(hP i).mpr (by simpa using hi)⟩
  obtain ⟨a1,a2,a3,a4⟩ := h.half hu hmin hP hQ hQ0 hP0
  obtain ⟨b1,b2,b3,b4⟩ := h.half hun (fun w h1 h2 h3 i hi => by
      simpa using hmin w h1 h2 (fun j hj => h3 j (by simp [hj])) i hi)
    (P := Q) (Q := P) (fun i => by rw [hQ]; simp) (fun i => by rw [hP]; simp) hP0 hQ0
  refine ⟨P,fun i hi => ?_,Q,fun i hi => ?_,hP0,hQ0,?_,a1,b1,fun x h1 h2 => ⟨a2 x h1 h2,b2 x h2 h1⟩,?_⟩
  · by_contra hn; exact ((hP i).mp hi).ne' (huZ i hn)
  · by_contra hn; exact ((hQ i).mp hi).ne (huZ i hn)
  · exact disjoint_left.mpr fun i h1 h2 => by
      have := (hP i).mp h1; have := (hQ i).mp h2; linarith
  · by_cases he : ∃ p ∈ P, ∃ q ∈ Q, T p q ≠ 0
    · refine Or.inl ⟨he,a3 he,b3 ?_⟩
      obtain ⟨p,hp,q,hq,hT⟩ := he
      exact ⟨q,hq,p,hp,by rwa [h.symm]⟩
    · push Not at he
      exact Or.inr ⟨he,a4 he,b4 fun q hq p hp => by rw [h.symm]; exact he p hp q hq⟩

end Level
end ContactProofs.PaperA
