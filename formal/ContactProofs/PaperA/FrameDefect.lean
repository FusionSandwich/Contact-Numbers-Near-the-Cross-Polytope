/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FrameBasis

/-! # The covariance of the misses

With the weights `1/g^2` the covariance matrix of the vectors `v` is an orthogonal projection.
If there are almost as many outside points as the dimension permits, this determines the
covariances of the misses up to a matrix of rank one. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {ι ω : Type*} [Fintype ι] [Fintype ω]

namespace Frame
/-- The weights, their sum, the indicators of the misses and their moments. -/
def wt (g : ω → ℝ) (x : ω) : ℝ := (g x ^ 2)⁻¹
def total (g : ω → ℝ) : ℝ := ∑ x, wt g x
def hit (b : ι → E d) (v : ω → E d) (x : ω) (i : ι) : ℝ := if ⟪v x,b i⟫ = 1 then 0 else 1
def mass (b : ι → E d) (v : ω → E d) (g : ω → ℝ) (i : ι) : ℝ := ∑ x, wt g x * hit b v x i
def joint (b : ι → E d) (v : ω → E d) (g : ω → ℝ) (i j : ι) : ℝ :=
  ∑ x, wt g x * (hit b v x i * hit b v x j)

/-- The weighted center and the covariance operator. -/
def middle (v : ω → E d) (g : ω → ℝ) : E d := (total g)⁻¹ • ∑ x, wt g x • v x
def cov (v : ω → E d) (g : ω → ℝ) : E d →ₗ[ℝ] E d :=
  ∑ x, wt g x • (innerₛₗ ℝ (v x - middle v g)).smulRight (v x)

theorem cov_apply (v : ω → E d) (g : ω → ℝ) (u : E d) :
    cov v g u = ∑ x, (wt g x * ⟪v x - middle v g,u⟫) • v x := by
  simp [cov,LinearMap.sum_apply,smul_smul,inner_sub_left]

variable {b : ι → E d} {v : ω → E d} {g : ω → ℝ} {A : Finset (Finset ι)} {y : ι → ℝ}
  {r : Finset ι → ι} (F : Frame b v g A y)
include F

omit [Fintype ω] in
theorem wt_pos (x : ω) : 0 < wt g x := inv_pos.mpr (pow_pos (F.gpos x) 2)
omit [Fintype ω] in
theorem wt_mul (x : ω) : wt g x * g x ^ 2 = 1 := inv_mul_cancel₀ (pow_pos (F.gpos x) 2).ne'
theorem total_pos [Nonempty ω] : 0 < total g := sum_pos (fun x _ => F.wt_pos x) univ_nonempty

omit [Fintype ω] in
theorem prod (x p : ω) : ⟪v x,v p⟫ = g x + g p + if x = p then g p ^ 2 else 0 := by
  split_ifs with h
  · subst h; rw [F.norm]; ring
  · rw [F.touch x p h]; ring

omit [Fintype ω] in
theorem combine (s : Finset ω) (z : ω → ℝ) (hz : ∑ x ∈ s, z x = 0) {p : ω} (hp : p ∈ s) :
    ⟪∑ x ∈ s, z x • v x,v p⟫ = ∑ x ∈ s, z x * g x + z p * g p ^ 2 := by
  rw [sum_inner]
  simp only [real_inner_smul_left,F.prod,mul_add,sum_add_distrib,← sum_mul,hz,zero_mul,add_zero,
    mul_ite,mul_zero]
  rw [sum_ite_eq' s p,if_pos hp]

omit [Fintype ω] in
theorem independent : AffineIndependent ℝ v := by
  rw [affineIndependent_iff]
  intro s z hz h0 p hp
  have h (q) (hq : q ∈ s) : z q = -(∑ x ∈ s, z x * g x) * wt g q := by
    have := F.combine s z hz hq
    rw [h0,inner_zero_left] at this
    linear_combination -z q * F.wt_mul q - wt g q * this
  have hs : (∑ x ∈ s, z x * g x) * ∑ q ∈ s, wt g q = 0 := by
    rw [mul_sum]
    have := hz
    rw [sum_congr rfl h] at this
    rw [← neg_eq_zero,← sum_neg_distrib,← this]
    exact sum_congr rfl fun q _ => by ring
  have hW : 0 < ∑ q ∈ s, wt g q := sum_pos (fun x _ => F.wt_pos x) ⟨p,hp⟩
  rw [h p hp,(mul_eq_zero.mp hs).resolve_right hW.ne',neg_zero,zero_mul]

theorem coef_zero [Nonempty ω] (u : E d) : ∑ x, wt g x * ⟪v x - middle v g,u⟫ = 0 := by
  have h : ∑ x, wt g x • (v x - middle v g) = 0 := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul]
    change _ - total g • middle v g = 0
    rw [middle,smul_smul,mul_inv_cancel₀ F.total_pos.ne',one_smul,sub_self]
  have := congrArg (fun q => ⟪q,u⟫) h
  simpa only [sum_inner,real_inner_smul_left,inner_zero_left] using this

/-- The span of the differences of the outside vectors. -/
theorem cov_mem [Nonempty ω] (u : E d) : cov v g u ∈ vectorSpan ℝ (Set.range v) := by
  obtain ⟨p⟩ := ‹Nonempty ω›
  have : Nonempty ω := ⟨p⟩
  have h : cov v g u = ∑ x, (wt g x * ⟪v x - middle v g,u⟫) • (v x - v p) := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,F.coef_zero,zero_smul,sub_zero,cov_apply]
  rw [h]
  exact Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _
    (vsub_mem_vectorSpan ℝ ⟨x,rfl⟩ ⟨p,rfl⟩)

theorem defect_orth [Nonempty ω] (u : E d) :
    u - cov v g u ∈ (vectorSpan ℝ (Set.range v))ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro q hq
  refine Submodule.span_induction (p := fun q _ => ⟪u - cov v g u,q⟫ = 0) ?_ (inner_zero_right _)
    (fun a c _ _ ha hc => by rw [inner_add_right,ha,hc,add_zero])
    (fun a c _ hc => by rw [real_inner_smul_right,hc,mul_zero]) hq
  rintro _ ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩
  have h (p : ω) : ⟪cov v g u,v p⟫ = ∑ x, wt g x * ⟪v x - middle v g,u⟫ * g x +
      ⟪v p - middle v g,u⟫ := by
    rw [cov_apply,F.combine univ _ (F.coef_zero u) (mem_univ p)]
    congr 1
    linear_combination ⟪v p - middle v g,u⟫ * F.wt_mul p
  change ⟪u - cov v g u,v p - v q⟫ = 0
  rw [inner_sub_left,inner_sub_right (cov v g u),h,h,inner_sub_right,inner_sub_left,inner_sub_left,
    real_inner_comm u (v p),real_inner_comm u (v q)]
  ring

/-- The span of the critical components. -/
def span (b : ι → E d) (A : Finset (Finset ι)) : Submodule ℝ (E d) :=
  Submodule.span ℝ (b '' {i | ∃ C ∈ A, i ∈ C})

omit F [Fintype ι] [Fintype ω] in
theorem mem_span {C : Finset ι} (hC : C ∈ A) {i : ι} (hi : i ∈ C) : b i ∈ span b A :=
  Submodule.subset_span ⟨i,⟨C,hC,hi⟩,rfl⟩

omit [Fintype ω] in
theorem diff_span (x x' : ω) : v x - v x' ∈ span b A := by
  obtain ⟨p,hp,q,hq,he⟩ := (span b A).exists_add_mem_mem_orthogonal (v x - v x')
  have h0 : q = 0 := by
    refine F.det q fun i => ?_
    by_cases hi : ∃ C ∈ A, i ∈ C
    · obtain ⟨C,hC,hi⟩ := hi
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal _ _).mp hq _ (mem_span hC hi)
    · push Not at hi
      have h1 : ⟪p,b i⟫ = 0 := by
        refine Submodule.span_induction (p := fun q _ => ⟪q,b i⟫ = 0) ?_ (inner_zero_left _)
          (fun a c _ _ ha hc => by rw [inner_add_left,ha,hc,add_zero])
          (fun a c _ hc => by rw [real_inner_smul_left,hc,mul_zero]) hp
        rintro _ ⟨j,⟨C,hC,hj⟩,rfl⟩
        exact F.orth C hC j hj i (hi C hC)
      have h2 := congrArg (fun u => ⟪u,b i⟫) he
      simp only [inner_sub_left,inner_add_left,F.rest x i hi,F.rest x' i hi,h1] at h2
      linarith
  rw [he,h0,add_zero]
  exact hp

omit [Fintype ω] in
theorem span_le : Module.finrank ℝ (span b A) + A.card ≤ (A.biUnion id).card := by
  have hex : ∀ C : Finset ι, C ∈ A → ∃ i, i ∈ C := fun C hC =>
    card_pos.mp (by have := F.two C hC; omega)
  let r : A → ι := fun C => (hex C.val C.property).choose
  have hr (C : A) : r C ∈ C.val := (hex C.val C.property).choose_spec
  have hinj : Function.Injective r := fun C D he =>
    Subtype.ext (F.same C.property D.property (hr C) ((show r C = r D from he) ▸ hr D))
  let R := (A.biUnion id) \ univ.image r
  have hsub : univ.image r ⊆ A.biUnion id := by
    intro i hi
    obtain ⟨C,_,rfl⟩ := mem_image.mp hi
    exact mem_biUnion.mpr ⟨C.val,C.property,hr C⟩
  have hR : R.card + A.card = (A.biUnion id).card := by
    have := card_sdiff_add_card_eq_card hsub
    rwa [card_image_of_injective _ hinj,card_univ,Fintype.card_coe] at this
  have hle : span b A ≤ Submodule.span ℝ (↑(R.image b) : Set (E d)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,⟨C,hC,hi⟩,rfl⟩
    have hm : ∀ j ∈ C, j ≠ r ⟨C,hC⟩ → b j ∈ Submodule.span ℝ (↑(R.image b) : Set (E d)) := by
      intro j hj hne
      refine Submodule.subset_span (mem_coe.mpr (mem_image_of_mem _ (mem_sdiff.mpr
        ⟨mem_biUnion.mpr ⟨C,hC,hj⟩,fun hh => ?_⟩)))
      obtain ⟨D,_,he⟩ := mem_image.mp hh
      have : D = ⟨C,hC⟩ := Subtype.ext (F.same D.property hC (hr D) (he ▸ hj))
      exact hne (by rw [← he,this])
    by_cases h : i = r ⟨C,hC⟩
    · have hz := F.zero C hC
      rw [← add_sum_erase C _ hi] at hz
      have hp := F.pos C hC i hi
      have he : b i = (-(y i)⁻¹) • ∑ j ∈ C.erase i, y j • b j := by
        rw [neg_smul,← smul_neg,← eq_neg_of_add_eq_zero_left hz,smul_smul,
          inv_mul_cancel₀ hp.ne',one_smul]
      change b i ∈ _
      rw [he]
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_)
      exact hm j (mem_of_mem_erase hj) (fun e => (mem_erase.mp hj).1 (e.trans h.symm))
    · exact hm i hi h
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_span_finset_le_card (R := ℝ) (R.image b)
  have h3 := card_image_le (s := R) (f := b)
  change Module.finrank ℝ (Submodule.span ℝ (↑(R.image b) : Set (E d))) ≤ _ at h2
  omega

theorem dims [Nonempty ω] : Fintype.card ω + A.card ≤ (A.biUnion id).card + 1 ∧
    Module.finrank ℝ ((vectorSpan ℝ (Set.range v))ᗮ ⊓ span b A : Submodule ℝ (E d)) +
      Fintype.card ω + A.card ≤ (A.biUnion id).card + 1 := by
  have hle : vectorSpan ℝ (Set.range v) ≤ span b A := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩
    exact F.diff_span p q
  have h1 := Submodule.finrank_add_inf_finrank_orthogonal hle
  have hc := Fintype.card_pos (α := ω)
  have h2 := F.independent.finrank_vectorSpan (n := Fintype.card ω - 1) (by omega)
  have h3 := F.span_le
  omega

omit [Fintype ω] in
theorem scaled {C : Finset ι} (hC : C ∈ A) {i : ι} (hi : i ∈ C) (x : ω) :
    y i * ⟪v x,b i⟫ = y i - hit b v x i := by
  unfold hit
  split_ifs with h
  · rw [h]; ring
  · linear_combination -F.value hC hi h

theorem scaled_mid [Nonempty ω] {C : Finset ι} (hC : C ∈ A) {i : ι} (hi : i ∈ C) (x : ω) :
    y i * ⟪v x - middle v g,b i⟫ = mass b v g i / total g - hit b v x i := by
  have h : y i * ⟪middle v g,b i⟫ = y i - mass b v g i / total g := by
    rw [middle,real_inner_smul_left,sum_inner]
    simp only [real_inner_smul_left]
    have : y i * ∑ x, wt g x * ⟪v x,b i⟫ = y i * total g - mass b v g i := by
      rw [mul_sum,mass,total,mul_sum,← sum_sub_distrib]
      exact sum_congr rfl fun x _ => by linear_combination wt g x * F.scaled hC hi x
    have hp := F.total_pos.ne'
    field_simp
    linarith
  rw [inner_sub_left,mul_sub,F.scaled hC hi,h]
  ring

theorem defect_inner [Nonempty ω] {C D : Finset ι} (hC : C ∈ A) (hD : D ∈ A) {i j : ι}
    (hi : i ∈ C) (hj : j ∈ D) :
    y i * y j * ⟪b i - cov v g (b i),b j - cov v g (b j)⟫ =
      y i * y j * ⟪b i,b j⟫ - joint b v g i j + mass b v g i * mass b v g j / total g := by
  have h0 : ⟪cov v g (b i),b j - cov v g (b j)⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (F.defect_orth (b j)) _ (F.cov_mem (b i))
  have h1 : y i * y j * ⟪b i,cov v g (b j)⟫ =
      joint b v g i j - mass b v g i * mass b v g j / total g := by
    rw [cov_apply,inner_sum]
    simp only [real_inner_smul_right]
    have : y i * y j * ∑ x, wt g x * ⟪v x - middle v g,b j⟫ * ⟪b i,v x⟫ =
        ∑ x, (wt g x * (hit b v x i * hit b v x j) + y i * (mass b v g j / total g) * wt g x
          - y i * (wt g x * hit b v x j) - (mass b v g j / total g) * (wt g x * hit b v x i)) := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [real_inner_comm (v x) (b i)]
      linear_combination wt g x * y i * ⟪v x,b i⟫ * F.scaled_mid hD hj x +
        wt g x * (mass b v g j / total g - hit b v x j) * F.scaled hC hi x
    rw [this]
    simp only [sum_sub_distrib,sum_add_distrib,← mul_sum]
    change joint b v g i j + y i * (mass b v g j / total g) * total g - y i * mass b v g j -
      mass b v g j / total g * mass b v g i = _
    have hp := F.total_pos.ne'
    field_simp
    ring
  rw [inner_sub_left,h0,sub_zero,inner_sub_right]
  linear_combination -h1

/-- The covariances of the misses up to a matrix of rank one. -/
theorem rank_one [Nonempty ω] (hm : (A.biUnion id).card ≤ Fintype.card ω + A.card) :
    ∃ η : ι → ℝ, (∀ C ∈ A, ∑ i ∈ C, η i = 0) ∧
      (∀ C ∈ A, ∀ D ∈ A, ∀ i ∈ C, ∀ j ∈ D, y i * y j * ⟪b i,b j⟫ =
        joint b v g i j - mass b v g i * mass b v g j / total g + η i * η j) ∧
      ((A.biUnion id).card < Fintype.card ω + A.card → ∀ i, η i = 0) := by
  let M : Submodule ℝ (E d) := (vectorSpan ℝ (Set.range v))ᗮ ⊓ span b A
  have hf : Module.finrank ℝ M + Fintype.card ω + A.card ≤ (A.biUnion id).card + 1 := F.dims.2
  have hle : span b A ≥ vectorSpan ℝ (Set.range v) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_,⟨p,rfl⟩,_,⟨q,rfl⟩,rfl⟩
    exact F.diff_span p q
  have he (C) (hC : C ∈ A) (i) (hi : i ∈ C) : b i - cov v g (b i) ∈ M :=
    ⟨F.defect_orth _,Submodule.sub_mem _ (mem_span hC hi) (hle (F.cov_mem _))⟩
  have h1 : Module.finrank ℝ M ≤ 1 := by omega
  obtain ⟨n,hn⟩ := finrank_le_one_iff.mp h1
  have hc : ∀ i, ∃ c : ℝ, (∃ C ∈ A, i ∈ C) → c • (n : E d) = b i - cov v g (b i) := by
    intro i
    by_cases h : ∃ C ∈ A, i ∈ C
    · obtain ⟨C,hC,hi⟩ := h
      obtain ⟨c,hc⟩ := hn ⟨_,he C hC i hi⟩
      exact ⟨c,fun _ => congrArg Subtype.val hc⟩
    · exact ⟨0,fun hh => absurd hh h⟩
  choose c hc using hc
  refine ⟨fun i => y i * c i * ‖(n : E d)‖,fun C hC => ?_,fun C hC D hD i hi j hj => ?_,
    fun hlt i => ?_⟩
  · have h : (∑ i ∈ C, y i * c i) • (n : E d) = 0 := by
      rw [sum_smul]
      have h2 : ∀ i ∈ C, (y i * c i) • (n : E d) = y i • b i - cov v g (y i • b i) := by
        intro i hi
        rw [mul_smul,hc i ⟨C,hC,hi⟩,smul_sub,map_smul]
      rw [sum_congr rfl h2,sum_sub_distrib,← map_sum,F.zero C hC,map_zero,sub_zero]
    rw [← sum_mul]
    rcases smul_eq_zero.mp h with h | h
    · rw [h,zero_mul]
    · rw [h,norm_zero,mul_zero]
  · have h := F.defect_inner hC hD hi hj
    rw [← hc i ⟨C,hC,hi⟩,← hc j ⟨D,hD,hj⟩,real_inner_smul_left,real_inner_smul_right,
      real_inner_self_eq_norm_sq] at h
    linear_combination -h
  · have h0 : Module.finrank ℝ M = 0 := by omega
    have : (n : E d) = 0 := by
      have := Submodule.finrank_eq_zero.mp h0
      exact (Submodule.mem_bot ℝ).mp (this ▸ n.property)
    simp only [this,norm_zero,mul_zero]

end Frame
#print axioms Frame.rank_one
end ContactProofs.PaperA
