/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ShortStrong

/-! # Lemmas `lm:sphere` and `lm:absorb` -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.Tol

variable {ι : Type*} [Fintype ι] {d : ℕ} {δ : ℝ} {p : ι → E d} {Y : Finset ι}

/-- The points of `Y` are almost on the sphere of squared radius one half about `o`. -/
def Spherical (p : ι → E d) (Y : Finset ι) (o : E d) (τ : ℝ) : Prop :=
  ∀ i ∈ Y, |‖p i - o‖^2 - 1/2| ≤ τ

/-- A nonnegative top eigenvector on `Y`, normalized to have sum one. -/
theorem top_vector {A : ι → ι → ℝ} (hA : ∀ i j, 0 ≤ A i j) (hs : ∀ i j, A i j = A j i)
    (hY : Y.Nonempty) :
    ∃ (y : ι → ℝ) (μ : ℝ), (∀ i, 0 ≤ y i) ∧ (∀ i ∉ Y, y i = 0) ∧ ∑ i, y i = 1 ∧
      (∀ i ∈ Y, ∑ j, A i j * y j = μ * y i) ∧ Below A Y μ ∧ qform A y = μ * nsq y := by
  let S : Set (ι → ℝ) := {u | nsq u = 1 ∧ ∀ i ∉ Y, u i = 0}
  have cn : Continuous (nsq : (ι → ℝ) → ℝ) := by unfold nsq; fun_prop
  have cf : Continuous (qform A) := by unfold qform; fun_prop
  have hS : IsCompact S := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h1 : IsClosed {u : ι → ℝ | nsq u = 1} := isClosed_eq cn continuous_const
      have h2 : IsClosed {u : ι → ℝ | ∀ i ∉ Y, u i = 0} := by
        simp only [Set.setOf_forall]
        exact isClosed_iInter fun i => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply i) continuous_const
      exact h1.inter h2
    · refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := 1)).subset ?_
      rintro u ⟨hu,_⟩
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      have h1 : u i ^ 2 ≤ nsq u := single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [hu] at h1
      rw [Real.norm_eq_abs]
      exact abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  obtain ⟨i0,hi0⟩ := hY
  have hne : S.Nonempty := ⟨Pi.single i0 1,by
    constructor
    · simp [nsq, Pi.single_apply]
    · intro i hi
      have hne : i ≠ i0 := fun he => hi (he ▸ hi0)
      simp [Pi.single_apply, hne]⟩
  obtain ⟨u,⟨hu1,huY⟩,hmax⟩ := hS.exists_isMaxOn hne cf.continuousOn
  let μ := qform A u
  have hbelow : Below A Y μ := by
    intro x hx
    by_cases h0 : x = 0
    · subst h0; simp [qform, nsq]
    have h1 := nsq_pos h0
    have h2 : (Real.sqrt (nsq x))⁻¹ • x ∈ S := by
      refine ⟨?_,fun i hi => by simp [hx i hi]⟩
      rw [nsq_smul, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']
    have h3 : qform A ((Real.sqrt (nsq x))⁻¹ • x) ≤ μ := hmax h2
    rw [form_smul, inv_pow, Real.sq_sqrt h1.le, inv_mul_le_iff₀ h1] at h3
    linarith
  let v : ι → ℝ := fun i => |u i|
  have hvY : ∀ i ∉ Y, v i = 0 := fun i hi => by simp [v, huY i hi]
  have hv1 : nsq v = 1 := by rw [nsq_abs, hu1]
  have hvμ : qform A v = μ := by
    refine le_antisymm ?_ (form_le_abs hA u)
    have := hbelow v hvY
    rwa [hv1, mul_one] at this
  -- stationarity
  have hstat : ∀ i ∈ Y, ∑ j, A i j * v j = μ * v i := by
    intro i hi
    let e : ι → ℝ := Pi.single i 1
    have key : ∀ t : ℝ, 2*t*(∑ j, A i j * v j - μ * v i) + t^2*(A i i - μ) ≤ 0 := by
      intro t
      have h1 := hbelow (fun k => v k + t * e k) fun k hk => by
        have : k ≠ i := fun he => hk (he ▸ hi)
        simp [hvY k hk, e, Pi.single_apply, this]
      have h2 : nsq (fun k => v k + t * e k) = 1 + 2*t*v i + t^2 := by
        rw [← hv1]
        have : ∀ k, (v k + t * e k)^2 = v k ^2 + if k = i then 2*t*v i + t^2 else 0 := fun k => by
          by_cases hk : k = i
          · subst hk; simp [e]; ring
          · simp [e, Pi.single_apply, hk]
        simp only [nsq, this, sum_add_distrib, Fintype.sum_ite_eq']
        ring
      have h3 : qform A (fun k => v k + t * e k) = μ + 2*t*(∑ j, A i j * v j) + t^2 * A i i := by
        rw [← hvμ]
        have h4 : ∀ a b, A a b * ((v a + t * e a) * (v b + t * e b)) =
            A a b * (v a * v b) + (if a = i then t * (A i b * v b) else 0) +
            (if b = i then t * (A i a * v a) else 0) +
            (if a = i then (if b = i then t^2 * A i i else 0) else 0) := by
          intro a b
          by_cases ha : a = i <;> by_cases hb : b = i <;>
            simp only [ha, hb, e, Pi.single_apply, if_true, if_false] <;> try ring
          rw [hs a i]; ring
        simp only [qform, h4, sum_add_distrib, Fintype.sum_ite_eq']
        have h5 : ∑ x : ι, ∑ y : ι, (if x = i then t * (A i y * v y) else 0) =
            t * ∑ j, A i j * v j := by
          rw [sum_comm]
          simp only [Fintype.sum_ite_eq', ← mul_sum]
        have h6 : ∑ x : ι, ∑ y : ι, (if x = i then (if y = i then t^2 * A i i else 0) else 0) =
            t^2 * A i i := by
          rw [sum_comm]
          simp only [Fintype.sum_ite_eq']
        rw [h5, h6, ← mul_sum]; ring
      rw [h2, h3] at h1
      linarith
    set g := ∑ j, A i j * v j - μ * v i
    set c := A i i - μ
    have hg : g = 0 := by
      by_contra hg
      have h1 := key (g / (1 + |c|))
      have h2 : 0 < 1 + |c| := by positivity
      have h3 : 2*(g/(1+|c|))*g + (g/(1+|c|))^2*c = (g/(1+|c|))^2 * (2*(1+|c|) + c) := by
        field_simp
      rw [h3] at h1
      have h4 : 0 < 2*(1+|c|) + c := by linarith [neg_abs_le c, abs_nonneg c]
      have h5 : 0 < (g/(1+|c|))^2 := by positivity
      nlinarith
    linarith
  have hv0 : ∀ i, 0 ≤ v i := fun i => abs_nonneg _
  have hsum : 0 < ∑ i, v i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => hv0 i) fun he => ?_
    have : v = 0 := by
      ext i
      exact (sum_eq_zero_iff_of_nonneg fun i _ => hv0 i).mp he.symm i (mem_univ i)
    rw [this] at hv1
    simp [nsq] at hv1
  let a := (∑ i, v i)⁻¹
  refine ⟨a • v,μ,?_,?_,?_,?_,hbelow,?_⟩
  · exact fun i => mul_nonneg (inv_nonneg.mpr hsum.le) (hv0 i)
  · exact fun i hi => by simp [hvY i hi]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hsum.ne'
  · intro i hi
    have := hstat i hi
    simp only [Pi.smul_apply, smul_eq_mul]
    have h1 : ∑ j, A i j * (a * v j) = a * ∑ j, A i j * v j := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    rw [h1, this]; ring
  · rw [form_smul, nsq_smul, hvμ, hv1]; ring

/-- Squared distance to a weighted mean. -/
theorem dist_mean (p : ι → E d) {y : ι → ℝ} (h1 : ∑ i, y i = 1) (x : E d) :
    ‖x - ∑ i, y i • p i‖^2 = ∑ i, y i * ‖x - p i‖^2 - ∑ i, y i * ‖p i - ∑ j, y j • p j‖^2 := by
  set o := ∑ i, y i • p i
  have h2 : ∑ i, y i * ‖x - p i‖^2 =
      ∑ i, (y i * ‖x - o‖^2 - 2 * ⟪x - o, y i • (p i - o)⟫ + y i * ‖p i - o‖^2) := by
    refine sum_congr rfl fun i _ => ?_
    have : x - p i = (x - o) - (p i - o) := by abel
    rw [this, norm_sub_sq_real, real_inner_smul_right]; ring
  have h3 : ∑ i, y i • (p i - o) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, h1, one_smul]
    exact sub_self _
  rw [h2, sum_add_distrib, sum_sub_distrib, ← sum_mul, h1, ← mul_sum, ← inner_sum, h3,
    inner_zero_right]
  ring

/-- The mean squared distance to the mean, in terms of the form. -/
theorem mean_radius (p : ι → E d) {y : ι → ℝ} (h1 : ∑ i, y i = 1) :
    ∑ i, y i * ‖p i - ∑ j, y j • p j‖^2 = (1 + qform (exc p) y - nsq y)/2 := by
  set o := ∑ i, y i • p i
  have h2 := form_excess p o y
  have h3 : ∑ i, y i • (p i - o) = 0 := by
    simp only [smul_sub, sum_sub_distrib, ← sum_smul, h1, one_smul]
    exact sub_self _
  have h4 : ∑ i, (‖p i - o‖^2 - 1/2) * y i = ∑ i, y i * ‖p i - o‖^2 - 1/2 := by
    simp only [sub_mul, sum_sub_distrib, ← mul_sum, h1, mul_one]
    congr 1
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [h3, h1, h4, norm_zero] at h2
  linarith

/-- Lemma `lm:sphere` (a). -/
theorem spherical_of_below (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) (hY : d + 2 ≤ Y.card)
    {ε : ℝ} (h : Below (exc p) Y (1+ε)) : ∃ o, Spherical p Y o ε := by
  have hne : Y.Nonempty := card_pos.mp (by omega)
  obtain ⟨y,μ,hy0,hyY,hy1,heig,hbel,hq⟩ := top_vector (exc_nonneg hp) exc_symm hne
  have hy : y ≠ 0 := fun he => by simp [he] at hy1
  have hμ2 : μ ≤ 1 + ε := by
    have := h y hyY
    rw [hq] at this
    exact le_of_mul_le_mul_right this (nsq_pos hy)
  have hμ1 : 1 ≤ μ := by
    let L1 : (ι → ℝ) →ₗ[ℝ] E d := Fintype.linearCombination ℝ p
    let L2 : (ι → ℝ) →ₗ[ℝ] ℝ := Fintype.linearCombination ℝ (fun _ : ι => (1:ℝ))
    obtain ⟨W,hW,hker⟩ := exists_kernel Y (L1.prod L2)
    have hfr : Module.finrank ℝ (E d × ℝ) = d + 1 := by simp [E]
    rw [hfr] at hW
    obtain ⟨x,hxW,hx0,_⟩ := exists_vanish W ∅ (by rw [card_empty]; omega)
    obtain ⟨hxY,hxL⟩ := hker x hxW
    have hx1 : ∑ i, x i • p i = 0 := by
      have := congrArg Prod.fst hxL
      simpa [L1, L2, Fintype.linearCombination_apply] using this
    have hx2 : ∑ i, x i = 0 := by
      have := congrArg Prod.snd hxL
      simpa [L1, L2, Fintype.linearCombination_apply] using this
    have e1 := form_excess p 0 x
    rw [hx2, mul_zero, zero_mul, sub_zero] at e1
    simp only [sub_zero, hx1, norm_zero] at e1
    have e2 := hbel x hxY
    have := nsq_pos hx0
    by_contra! hx
    nlinarith
  refine ⟨∑ i, y i • p i,fun i hi => ?_⟩
  have h1 : ∑ j, y j * ‖p i - p j‖^2 = μ * y i + 1 - y i := by
    rw [← heig i hi]
    have h2 : ∀ j, y j * ‖p i - p j‖^2 = exc p i j * y j + y j - if i = j then y i else 0 := by
      intro j
      unfold exc
      by_cases hij : i = j
      · subst hij; simp
      · rw [if_neg hij, if_neg hij, dist_eq_norm]; ring
    simp only [h2, sum_sub_distrib, sum_add_distrib, hy1, sum_ite_eq, mem_univ, if_true]
  rw [dist_mean p hy1, h1, mean_radius p hy1, hq]
  have h3 : μ * y i + 1 - y i - (1 + μ * nsq y - nsq y)/2 - 1/2 = (μ-1)*(y i - nsq y/2) := by ring
  rw [h3, abs_mul, abs_of_nonneg (by linarith)]
  have h4 : y i ≤ 1 := by
    rw [← hy1]; exact single_le_sum (fun j _ => hy0 j) (mem_univ i)
  have h5 : nsq y ≤ 1 := by
    have := sum_sq_le_sq_sum_of_nonneg (s := univ) fun i _ => hy0 i
    rw [hy1] at this
    simpa [nsq] using this
  have h6 := nsq_nonneg y
  have h7 : |y i - nsq y/2| ≤ 1 := abs_le.mpr ⟨by linarith [hy0 i],by linarith⟩
  nlinarith [abs_nonneg (y i - nsq y/2)]

/-- Lemma `lm:sphere` (b). -/
theorem Spherical.below {o : E d} {τ : ℝ} (h : Spherical p Y o τ) (hτ : 0 ≤ τ) :
    Below (exc p) Y (1 + 2*Fintype.card ι*τ) := by
  intro u hu
  have h1 := form_excess p o u
  have h2 : |∑ i, (‖p i - o‖^2 - 1/2) * u i| ≤ τ * ∑ i, |u i| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    by_cases hi : i ∈ Y
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)
    · rw [hu i hi]; simp
  have h3 : |(∑ i, u i) * ∑ i, (‖p i - o‖^2 - 1/2) * u i| ≤ τ * (∑ i, |u i|)^2 := by
    rw [abs_mul]
    calc _ ≤ (∑ i, |u i|) * (τ * ∑ i, |u i|) :=
          mul_le_mul (abs_sum_le_sum_abs _ _) h2 (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
      _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_left (sum_sq_le u) hτ
  have h5 := (abs_le.mp h3).1
  have h5' := (abs_le.mp h3).2
  nlinarith [sq_nonneg ‖∑ i, u i • (p i - o)‖]

theorem Spherical.rich {o : E d} {τ : ℝ} (h : Spherical p Y o τ) (hτ : 0 ≤ τ) (h0 : 0 ≤ δ)
    (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    Rich (far δ p) Y (Y.card - d) (1 - 2*Fintype.card ι*τ - Fintype.card ι*δ) := by
  let L1 : (ι → ℝ) →ₗ[ℝ] E d := Fintype.linearCombination ℝ fun i => p i - o
  obtain ⟨W,hW,hker⟩ := exists_kernel Y L1
  have hfr : Module.finrank ℝ (E d) = d := by simp [E]
  rw [hfr] at hW
  refine ⟨W,hW,fun u hu => ?_⟩
  obtain ⟨hu1,hu2⟩ := hker u hu
  refine ⟨hu1,?_⟩
  have h1 := form_excess p o u
  have h6 : ∑ i, u i • (p i - o) = 0 := by simpa [L1, Fintype.linearCombination_apply] using hu2
  rw [h6, norm_zero] at h1
  have h2 : |∑ i, (‖p i - o‖^2 - 1/2) * u i| ≤ τ * ∑ i, |u i| := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    by_cases hi : i ∈ Y
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h i hi) (abs_nonneg _)
    · rw [hu1 i hi]; simp
  have h3 : |(∑ i, u i) * ∑ i, (‖p i - o‖^2 - 1/2) * u i| ≤ τ * (∑ i, |u i|)^2 := by
    rw [abs_mul]
    calc _ ≤ (∑ i, |u i|) * (τ * ∑ i, |u i|) :=
          mul_le_mul (abs_sum_le_sum_abs _ _) h2 (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
      _ = _ := by ring
  have h4 := mul_le_mul_of_nonneg_left (sum_sq_le u) hτ
  have h5 := (abs_le.mp h3).1
  have h7 := (abs_le.mp (form_close h0 (far_close h0 hp) u)).2
  nlinarith

/-- Lemma `lm:absorb`. -/
theorem absorb {o : E d} {τ α β : ℝ} {q : ℕ} (h : Spherical p Y o τ) (hY : Below (exc p) Y (1+α))
    (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) (hr : Rich (far δ p) Y q (1-β)) (h0 : 0 ≤ δ)
    (h1 : 2*τ ≤ β) (h2 : α ≤ β) (h3 : 2*δ ≤ β) (h4 : β ≤ 1/4) {z : ι} (hz : z ∉ Y)
    (hd : (Y.filter fun i => 1 + δ < dist (p z) (p i) ^ 2).card < q) :
    |‖p z - o‖^2 - 1/2| ≤ 3 * Real.sqrt β := by
  obtain ⟨W,hW,hWu⟩ := hr
  obtain ⟨u,huW,hu0,huC⟩ := exists_vanish W _ (hd.trans_le hW)
  obtain ⟨huY,huq⟩ := hWu u huW
  have hβ : 0 ≤ β := by linarith
  have hfar := far_nonneg (δ := δ) hp
  let v : ι → ℝ := fun i => |u i|
  have hs : 0 < ∑ i, v i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => abs_nonneg _) fun he => hu0 ?_
    ext i
    exact abs_eq_zero.mp ((sum_eq_zero_iff_of_nonneg fun i _ => abs_nonneg _).mp he.symm i (mem_univ i))
  let c := (∑ i, v i)⁻¹
  have hc : 0 < c := inv_pos.mpr hs
  let a : ι → ℝ := c • v
  have ha0 : ∀ i, 0 ≤ a i := fun i => mul_nonneg hc.le (abs_nonneg _)
  have ha1 : ∑ i, a i = 1 := by
    simp only [a, Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ hs.ne'
  have haY : ∀ i ∉ Y, a i = 0 := fun i hi => by simp [a, v, huY i hi]
  have haq : (1-β) * nsq a ≤ qform (exc p) a := by
    have e1 : (1-β) * nsq v ≤ qform (far δ p) v := by
      rw [nsq_abs]; exact huq.trans (form_le_abs hfar u)
    have e2 : (1-β) * nsq a ≤ qform (far δ p) a := by
      simp only [a]
      rw [nsq_smul, form_smul]
      have := mul_le_mul_of_nonneg_left e1 (sq_nonneg c)
      linarith
    exact e2.trans (form_mono (far_le hp) ha0)
  have haa := hY a haY
  have hn1 : nsq a ≤ 1 := by
    have := sum_sq_le_sq_sum_of_nonneg (s := univ) fun i _ => ha0 i
    rw [ha1] at this
    simpa [nsq] using this
  have hn0 := nsq_nonneg a
  -- the centre moves little
  set m := ∑ i, a i • p i with hm
  have hmo : ‖m - o‖^2 ≤ β := by
    have e1 := form_excess p o a
    have e2 : ∑ i, a i • (p i - o) = m - o := by
      simp only [smul_sub, sum_sub_distrib, ← sum_smul, ha1, one_smul, hm]
    have e3 : |∑ i, (‖p i - o‖^2 - 1/2) * a i| ≤ τ := by
      calc _ ≤ ∑ i, τ * a i := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
            by_cases hi : i ∈ Y
            · rw [abs_mul, abs_of_nonneg (ha0 i)]
              exact mul_le_mul_of_nonneg_right (h i hi) (ha0 i)
            · rw [haY i hi]; simp
        _ = τ := by rw [← mul_sum, ha1, mul_one]
    rw [e2, ha1, mul_one] at e1
    have := (abs_le.mp e3).2
    nlinarith
  -- the distance from z to the new centre
  have hzm : |‖p z - m‖^2 - 1/2| ≤ β := by
    have e1 := dist_mean p ha1 (p z)
    have e2 := mean_radius p ha1
    rw [← hm] at e1 e2
    have e3 : ∀ i, a i * 1 ≤ a i * ‖p z - p i‖^2 ∧ a i * ‖p z - p i‖^2 ≤ a i * (1+δ) := by
      intro i
      by_cases hi : a i = 0
      · simp [hi]
      have hiY : i ∈ Y := by by_contra hx; exact hi (haY i hx)
      have hne : z ≠ i := fun he => hz (he ▸ hiY)
      have e4 : dist (p z) (p i) ^ 2 ≤ 1 + δ := by
        by_contra hx
        have : u i = 0 := huC i (mem_filter.mpr ⟨hiY,not_le.mp hx⟩)
        exact hi (by simp [a, v, this])
      have e5 := one_le_pow₀ (hp z i hne) (n := 2)
      rw [dist_eq_norm] at e4 e5
      exact ⟨mul_le_mul_of_nonneg_left e5 (ha0 i),mul_le_mul_of_nonneg_left e4 (ha0 i)⟩
    have e6 : 1 ≤ ∑ i, a i * ‖p z - p i‖^2 := by
      calc (1:ℝ) = ∑ i, a i * 1 := by rw [← sum_mul, ha1, mul_one]
        _ ≤ _ := sum_le_sum fun i _ => (e3 i).1
    have e7 : ∑ i, a i * ‖p z - p i‖^2 ≤ 1 + δ := by
      calc _ ≤ ∑ i, a i * (1+δ) := sum_le_sum fun i _ => (e3 i).2
        _ = _ := by rw [← sum_mul, ha1, one_mul]
    rw [abs_le]
    constructor <;> nlinarith
  -- combine
  set s := Real.sqrt β
  have hss : s * s = β := Real.mul_self_sqrt hβ
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1/2 := by nlinarith
  have f1 : ‖m - o‖ ≤ s := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) hs0 two_ne_zero).mp ?_
    rw [sq s, hss]; exact hmo
  obtain ⟨f2,f3⟩ := abs_le.mp hzm
  have f4 : ‖p z - m‖ ≤ 7/8 := by nlinarith [norm_nonneg (p z - m)]
  have f5 : ‖p z - o‖^2 = ‖p z - m‖^2 + 2 * ⟪p z - m, m - o⟫ + ‖m - o‖^2 := by
    have : p z - o = (p z - m) + (m - o) := by abel
    rw [this, norm_add_sq_real]
  have f6 := abs_real_inner_le_norm (p z - m) (m - o)
  have f7 : ‖p z - m‖ * ‖m - o‖ ≤ 7/8 * s := mul_le_mul f4 f1 (norm_nonneg _) (by norm_num)
  obtain ⟨f8,f9⟩ := abs_le.mp (f6.trans f7)
  rw [f5, abs_le]
  constructor <;> nlinarith [sq_nonneg ‖m - o‖]

#print axioms spherical_of_below
#print axioms absorb

end ContactProofs.PaperA.Tol
