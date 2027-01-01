/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Rates

/-! # Theorem `th:rates`: which displacement exponents work -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n f : ℕ}

theorem works_one_of_rigid (hmax : IsMaxContacts d (n+1) f)
    (hr : ∀ X : Finset (E d), X.card = n+1 → Separated X → contacts X = f → Rigid X) :
    Works 1 d (n+1) f := by
  obtain ⟨δ₀,h0,C,h⟩ := stable_of_rigid hmax hr
  refine ⟨δ₀,h0,C,fun δ h1 h2 X hn hX hf => ?_⟩
  rw [Real.rpow_one]
  exact h δ h1.le h2 X hn hX hf

theorem works_half_of_second (hmax : IsMaxContacts d (n+1) f)
    (hr : ∀ X : Finset (E d), X.card = n+1 → Separated X → contacts X = f → SecondRigid X) :
    Works (1/2) d (n+1) f := by
  rw [works_iff]
  obtain ⟨δ₀,h0,C,h⟩ := stability_general (d := d) (n := n) (f := f) (ψ := Real.sqrt)
    (fun _ _ => Real.sqrt_nonneg _)
    (fun p hp => hmax.2 ⟨univ.image p,image_cardL hp,(image_packing hp).2,hp.contacts⟩)
    (fun F hF δ hδ p hp q hq hg hs hqf hfar => root_limit F hF hδ hp
      ((second_iff hs.injective).mp (hr _ (image_cardL hs) (image_packing hs).2 (hs.contacts.trans hqf)))
      hq hg hs hfar)
  refine ⟨δ₀,h0,C,fun δ h1 h2 p hp hf => ?_⟩
  rw [← Real.sqrt_eq_rpow]
  exact h δ h1 h2 p hp hf

theorem exists_bound {ι : Type*} (T : Finset ι) (g : ι → ℝ) : ∃ K > 0, ∀ a ∈ T, g a ≤ K := by
  refine ⟨1 + ∑ a ∈ T, |g a|,by positivity,fun a ha => ?_⟩
  have := single_le_sum (f := fun a => |g a|) (fun _ _ => abs_nonneg _) ha
  linarith [le_abs_self (g a)]

theorem contact_norm {p : Fin n → E d} (hp : SepL p) {a : Fin n × Fin n} (ha : a ∈ pairsL 0 p) :
    dist (p a.1) (p a.2) = 1 :=
  (hp.contact (mem_pairsL.mp ha).1.ne).mp (mem_pairsL.mp ha).2

/-- A nontrivial first-order motion at an isolated maximizer excludes exponents above `1/2`. -/
theorem slow_of_motion_near {p u : Fin (n+1) → E d} (hp : SepL p) (hf : (pairsL 0 p).card = f)
    (hi : IsolatedL f p) (hu : ¬ TrivialL p u)
    (h1 : ∀ i j, dist (p i) (p j) = 1 → ⟪p i - p j, u i - u j⟫ = 0) {α : ℝ} (hα : 1/2 < α) :
    ¬ NearL α f p := by
  obtain ⟨K,hK,hKb⟩ := exists_bound (pairsL 0 p) fun a => ‖u a.1 - u a.2‖^2
  have hd : HasDerivAt (fun t : ℝ => p + t • u) u 0 := by
    have := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add p
    simpa using this
  refine path_slow_near hp hf hi hu (r := fun t => p + t • u) (by simp) hd (k := 2) (by norm_num) hK
    (fun a ha => Eventually.of_forall fun t => ?_) (by push_cast; linarith)
  have h2 := contact_norm hp ha
  have h3 : dist ((p + t • u) a.1) ((p + t • u) a.2) ^ 2 = 1 + t^2 * ‖u a.1 - u a.2‖^2 := by
    have e : (p + t • u) a.1 - (p + t • u) a.2 = (p a.1 - p a.2) + t • (u a.1 - u a.2) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_sub]; abel
    rw [dist_eq_norm, e, norm_add_sq_real, inner_smul_right, h1 _ _ h2, ← dist_eq_norm, h2,
      norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  rw [h3]
  have h4 := hKb a ha
  have h5 := sq_nonneg t
  exact ⟨by nlinarith [sq_nonneg ‖u a.1 - u a.2‖],by nlinarith⟩

theorem slow_of_motion {p u : Fin (n+1) → E d} (hp : SepL p) (hf : (pairsL 0 p).card = f)
    (hi : IsolatedL f p) (hu : ¬ TrivialL p u)
    (h1 : ∀ i j, dist (p i) (p j) = 1 → ⟪p i - p j, u i - u j⟫ = 0) {α : ℝ} (hα : 1/2 < α) :
    ¬ WorksL α d (n+1) f :=
  fun h => slow_of_motion_near hp hf hi hu h1 hα (h.near p)

/-- A nontrivial second-order motion at an isolated maximizer excludes exponents above `1/3`. -/
theorem slow_of_flex {p u w : Fin (n+1) → E d} (hp : SepL p) (hf : (pairsL 0 p).card = f)
    (hi : IsolatedL f p) (hu : ¬ TrivialL p u)
    (h1 : ∀ i j, dist (p i) (p j) = 1 → ⟪p i - p j, u i - u j⟫ = 0)
    (h2 : ∀ i j, dist (p i) (p j) = 1 → ‖u i - u j‖^2 + 2 * ⟪p i - p j, w i - w j⟫ = 0)
    {α : ℝ} (hα : 1/3 < α) : ¬ WorksL α d (n+1) f := by
  obtain ⟨K,hK,hKb⟩ := exists_bound (pairsL 0 p) fun a =>
    2 * |⟪u a.1 - u a.2, w a.1 - w a.2⟫| + ‖w a.1 - w a.2‖^2
  let r : ℝ → Fin (n+1) → E d := fun t => (1 + K*t^3) • (p + t • u + t^2 • w)
  have hd : HasDerivAt r u 0 := by
    have e1 : HasDerivAt (fun t : ℝ => p + t • u + t^2 • w) (u + (2*(0:ℝ)) • w) 0 := by
      have a1 := ((hasDerivAt_id (0:ℝ)).smul_const u).const_add p
      have a2 := (hasDerivAt_pow 2 (0:ℝ)).smul_const w
      exact ((a1.add a2).congr_deriv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => rfl)
    have e2 : HasDerivAt (fun t : ℝ => 1 + K*t^3) 0 0 := by
      have := ((hasDerivAt_pow 3 (0:ℝ)).const_mul K).const_add 1
      simpa using this
    exact ((e2.smul e1).congr_deriv (by simp)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ => rfl)
  refine path_slow hp hf hi hu (r := r) (by simp [r]) hd (k := 3) (by norm_num) (K := 8*K)
    (by positivity) (fun a ha => ?_) (by push_cast; linarith)
  have h3 := contact_norm hp ha
  have h4 := hKb a ha
  set A := ⟪u a.1 - u a.2, w a.1 - w a.2⟫
  set B := ‖w a.1 - w a.2‖^2
  have hB : 0 ≤ B := sq_nonneg _
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < min 1 (1/(2*K+1)) := by
    have : Set.Ioo (0:ℝ) (min 1 (1/(2*K+1))) ∈ 𝓝[>] (0:ℝ) :=
      Ioo_mem_nhdsGT (lt_min one_pos (by positivity))
    exact this
  filter_upwards [hev] with t ⟨ht0,ht1⟩
  have ht2 : t < 1 := ht1.trans_le (min_le_left _ _)
  have ht3 : t * (2*K+1) < 1 := by
    have := ht1.trans_le (min_le_right _ _)
    rwa [lt_div_iff₀ (by positivity)] at this
  have h5 : dist (r t a.1) (r t a.2) ^ 2 = (1+K*t^3)^2 * (1 + t^3*(2*A + t*B)) := by
    have e : r t a.1 - r t a.2 = (1+K*t^3) • ((p a.1 - p a.2) + t • (u a.1 - u a.2) +
        t^2 • (w a.1 - w a.2)) := by
      simp only [r, Pi.add_apply, Pi.smul_apply, smul_sub, smul_add]; abel
    have e2 : ‖(p a.1 - p a.2) + t • (u a.1 - u a.2) + t^2 • (w a.1 - w a.2)‖^2 =
        1 + t^2 * (‖u a.1 - u a.2‖^2 + 2 * ⟪p a.1 - p a.2, w a.1 - w a.2⟫) + t^3*(2*A + t*B) := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, inner_smul_right, inner_smul_right,
        inner_smul_right, inner_smul_left, h1 _ _ h3, ← dist_eq_norm (p a.1), h3,
        norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      simp only [conj_trivial, A, B]
      ring
    rw [dist_eq_norm, e, norm_smul, mul_pow, e2, h2 _ _ h3, Real.norm_eq_abs, sq_abs]
    ring
  rw [h5]
  set s := t^3 with hs
  have hs0 : 0 < s := pow_pos ht0 3
  have hs1 : s ≤ t := by
    rw [hs]; calc t^3 ≤ t^1 := pow_le_pow_of_le_one ht0.le ht2.le (by norm_num)
      _ = t := pow_one t
  have hKs : 2*(K*s) < 1 := by nlinarith
  obtain ⟨a1,a2⟩ := abs_le.mp (le_refl |A|)
  have b1 : -K ≤ 2*A + t*B := by nlinarith [mul_nonneg ht0.le hB]
  have b2 : 2*A + t*B ≤ K := by nlinarith [mul_le_mul_of_nonneg_right ht2.le hB]
  set c := 2*A + t*B
  set x := K*s
  have hx0 : 0 < x := mul_pos hK hs0
  have c1 : -x ≤ s*c := by nlinarith
  have c2 : s*c ≤ x := by nlinarith
  constructor
  · nlinarith [mul_nonneg (sq_nonneg (1+x)) (by linarith : (0:ℝ) ≤ s*c + x), mul_pos hx0 hx0]
  · have : 8*K*s = 8*x := by ring
    rw [this]
    have e1 : (1+x)^2*(1+s*c) ≤ (1+x)^2*(1+x) := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith [mul_pos hx0 hx0, mul_pos (mul_pos hx0 hx0) hx0]

/-- A maximizer that is second-order rigid but not rigid excludes exponents above `1/2`. No
finiteness is needed. -/
theorem slow_of_second {X : Finset (E d)} (hn : X.card = n+1) (hX : Separated X)
    (hc : contacts X = f) (h2 : SecondRigid X) (h1 : ¬ Rigid X) {α : ℝ} (hα : 1/2 < α) :
    ¬ Works α d (n+1) f := by
  obtain ⟨p,hp,rfl⟩ := exists_label hn hX
  rw [works_iff]
  rw [second_iff hp.injective] at h2
  rw [rigid_iff hp.injective] at h1
  have hf := hp.contacts.symm.trans hc
  unfold RigidL at h1
  push Not at h1
  obtain ⟨u,hu,hn⟩ := h1
  exact slow_of_motion hp hf (isolated_of_second hp hf h2) (fun ⟨b,W,h3,h4⟩ =>
    let ⟨i,hi⟩ := hn b W h3; hi (h4 i)) hu hα

/-- Theorem `th:rates`. -/
def RatesTheorem : Prop := ∀ d n f : ℕ, 1 ≤ n → IsMaxContacts d n f → FinitelyMany d n f →
  (Works 1 d n f ↔
    ∀ X : Finset (E d), X.card = n → Separated X → contacts X = f → Rigid X) ∧
  (Works (1/2) d n f ↔
    ∀ X : Finset (E d), X.card = n → Separated X → contacts X = f → SecondRigid X) ∧
  ((∀ X : Finset (E d), X.card = n → Separated X → contacts X = f → SecondRigid X) →
    (∃ X : Finset (E d), X.card = n ∧ Separated X ∧ contacts X = f ∧ ¬ Rigid X) →
    ∀ α : ℝ, 1/2 < α → ¬ Works α d n f)

theorem rates_theorem : RatesTheorem := by
  intro d n f hn hmax hfin
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨⟨fun h X hc hX hf => ?_,works_one_of_rigid hmax⟩,
    ⟨fun h X hc hX hf => ?_,works_half_of_second hmax⟩,?_⟩
  · obtain ⟨p,hp,rfl⟩ := exists_label hc hX
    rw [works_iff] at h
    rw [rigid_iff hp.injective]
    intro u hu
    by_contra ht
    exact slow_of_motion hp (hp.contacts.symm.trans hf) (isolated_of_finite hfin) ht hu
      (by norm_num) h
  · obtain ⟨p,hp,rfl⟩ := exists_label hc hX
    rw [works_iff] at h
    rw [second_iff hp.injective]
    intro u w hu hw
    by_contra ht
    exact slow_of_flex hp (hp.contacts.symm.trans hf) (isolated_of_finite hfin) ht hu hw
      (by norm_num) h
  · rintro h ⟨X,hc,hX,hf,hr⟩ α hα
    exact slow_of_second hc hX hf (h X hc hX hf) hr hα

/-- The order in `δ` is sharp: a dilated maximizer has all its short pairs, and every set with a
contact in place of one of them is at least `(√(1+δ) - 1)/2` away. -/
theorem order_sharp {δ : ℝ} (h0 : 0 ≤ δ) {X : Finset (E d)} (hX : Separated X) (hf : 0 < contacts X) :
    let Y := X.image fun x => Real.sqrt (1+δ) • x
    Y.card = X.card ∧ Separated Y ∧ contacts X ≤ shortPairs δ Y ∧
      ∀ φ : E d → E d, (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → (dist x y ^ 2 ≤ 1 + δ ↔ dist (φ x) (φ y) = 1)) →
        ∃ x ∈ Y, (Real.sqrt (1+δ) - 1)/2 ≤ dist x (φ x) := by
  intro Y
  set s := Real.sqrt (1+δ) with hs
  have hss : s^2 = 1+δ := Real.sq_sqrt (by linarith)
  have hs1 : 1 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have hinj : Function.Injective fun x : E d => s • x := smul_right_injective _ (by linarith)
  have hd : ∀ x y : E d, dist (s • x) (s • y) = s * dist x y := fun x y => by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by linarith)]
  refine ⟨card_image_of_injective _ hinj,?_,?_,?_⟩
  · intro x hx y hy hxy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    change 1 ≤ dist (s • a) (s • b)
    rw [hd]
    have := hX ha hb fun h => hxy (by rw [h])
    nlinarith
  · unfold contacts shortPairs
    refine Nat.div_le_div_right ?_
    refine card_le_card_of_injOn (fun a => (s • a.1,s • a.2)) ?_ ?_
    · intro a ha
      obtain ⟨h1,h2⟩ := mem_filter.mp ha
      obtain ⟨h3,h4,h5⟩ := mem_offDiag.mp h1
      refine mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_image_of_mem _ h3,mem_image_of_mem _ h4,
        hinj.ne h5⟩,?_⟩
      have h6 : dist (s • a.1) (s • a.2) ^ 2 = 1 + δ := by rw [hd, h2, mul_one, hss]
      exact h6.le
    · rintro ⟨a,b⟩ _ ⟨a',b'⟩ _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (hinj h.1) (hinj h.2)
  · intro φ hφ
    have h1 : 0 < (X.offDiag.filter fun p => dist p.1 p.2 = 1).card := by
      unfold contacts at hf; omega
    obtain ⟨⟨a,b⟩,hab⟩ := card_pos.mp h1
    obtain ⟨h2,h3⟩ := mem_filter.mp hab
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp h2
    change dist a b = 1 at h3
    change a ∈ X at ha
    change b ∈ X at hb
    change a ≠ b at hne
    have hYa : s • a ∈ Y := mem_image_of_mem _ ha
    have hYb : s • b ∈ Y := mem_image_of_mem _ hb
    have h4 := (hφ _ hYa _ hYb (hinj.ne hne)).mp (by rw [hd, h3, mul_one, hss])
    by_contra! hx
    have h5 := hx _ hYa
    have h6 := hx _ hYb
    have h7 := dist_triangle4 (s • a) (φ (s • a)) (φ (s • b)) (s • b)
    rw [hd, h3, h4, dist_comm (φ (s • b))] at h7
    linarith

#print axioms rates_theorem
#print axioms order_sharp

end ContactProofs.PaperA
