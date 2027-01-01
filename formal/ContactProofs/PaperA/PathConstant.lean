/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Rates

/-! # Lower bounds for displacement constants

A path that keeps the contacts to order `κ t^k` and changes the distance of another pair at rate
`M` bounds the constant in the displacement estimate from below. -/

open Classical Finset Filter Topology
noncomputable section
namespace ContactProofs.PaperA

variable {d n f : ℕ}

/-- The local estimate with exponent `α` and constant `C`. -/
def NearWith (C α : ℝ) (f : ℕ) (p : Fin n → E d) : Prop :=
  ∃ δ₀ > 0, ∃ ρ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ r : Fin n → E d, SepL r → dist r p < ρ →
    f ≤ (pairsL δ r).card → ∃ q : Fin n → E d, SepL q ∧ (pairsL 0 q).card = f ∧
      pairsL δ r = pairsL 0 q ∧ ∀ i, dist (r i) (q i) ≤ C * δ ^ α

/-- The global estimate with exponent `α` and constant `C`. -/
def WorksWith (C α : ℝ) (d n f : ℕ) : Prop :=
  ∃ δ₀ > 0, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ X : Finset (E d), X.card = n → Separated X →
    f ≤ shortPairs δ X → ∃ φ : E d → E d, Set.InjOn φ X ∧ (X.image φ).card = n ∧
      Separated (X.image φ) ∧ contacts (X.image φ) = f ∧ (∀ x ∈ X, dist x (φ x) ≤ C * δ ^ α) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (dist x y ^ 2 ≤ 1 + δ ↔ dist (φ x) (φ y) = 1)

theorem WorksWith.near {C α : ℝ} (h : WorksWith C α d n f) (p : Fin n → E d) : NearWith C α f p := by
  obtain ⟨δ₀,h0,h⟩ := h
  refine ⟨δ₀,h0,1,one_pos,fun δ h1 h2 p hp _ hf => ?_⟩
  obtain ⟨φ,h3,h4,h5,h6,h7,h8⟩ := h δ h1 h2 (univ.image p) (image_cardL hp)
    (image_packing hp).2 (by rwa [shortPairs_labelled hp.injective])
  have hm : ∀ i, p i ∈ univ.image p := fun i => mem_image_of_mem _ (mem_univ i)
  have hqi : Function.Injective (φ ∘ p) := fun i j hij => hp.injective (h3 (hm i) (hm j) hij)
  have hq : SepL (φ ∘ p) := fun i j hij => h5 (mem_image_of_mem φ (hm i)) (mem_image_of_mem φ (hm j))
    (hqi.ne hij)
  have himg : (univ.image p).image φ = univ.image (φ ∘ p) := image_image
  refine ⟨φ ∘ p,hq,?_,?_,fun i => h7 _ (hm i)⟩
  · rw [← hq.contacts, ← himg, h6]
  · ext a
    rw [mem_pairsL, mem_pairsL]
    refine and_congr_right fun ha => ?_
    rw [h8 _ (hm a.1) _ (hm a.2) (hp.injective.ne ha.ne), hq.contact ha.ne]
    rfl

theorem path_constant {p : Fin (n+1) → E d} (hf : (pairsL 0 p).card = f)
    (hi : IsolatedL f p) {r : ℝ → Fin (n+1) → E d} (hr : Tendsto r (𝓝[>] 0) (𝓝 p))
    {k : ℕ} (hk : 0 < k) {K : ℝ} (hK : 0 < K)
    (hc : ∀ a ∈ pairsL 0 p, ∀ᶠ t in 𝓝[>] (0:ℝ),
      1 ≤ dist (r t a.1) (r t a.2) ^ 2 ∧ dist (r t a.1) (r t a.2) ^ 2 ≤ 1 + K * t^k)
    {a b : Fin (n+1)} {L : ℝ}
    (hL : ∀ᶠ t in 𝓝[>] (0:ℝ), L*t ≤ |dist (r t a) (r t b) - dist (p a) (p b)|)
    {C α : ℝ} (hα : k * α = 1) (h : NearWith C α f p) : L ≤ 2 * (C * K^α) := by
  obtain ⟨δ₀,hδ₀,ρ,hρ,h⟩ := h
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  let t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have htp : ∀ m, 0 < t m := fun m => by positivity
  have ht0 : Tendsto t F (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hF
  have ht : Tendsto t F (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht0,Eventually.of_forall htp⟩
  have hrc : Tendsto (fun m => r (t m)) F (𝓝 p) := hr.comp ht
  let δ : ℕ → ℝ := fun m => K * (t m)^k
  have hδp : ∀ m, 0 < δ m := fun m => mul_pos hK (pow_pos (htp m) k)
  have hδ0 : Tendsto δ F (𝓝 0) := by
    have := (ht0.pow k).const_mul K
    rwa [zero_pow hk.ne', mul_zero] at this
  have hδα : ∀ m, (δ m)^α = K^α * t m := fun m => by
    simp only [δ]
    rw [Real.mul_rpow hK.le (pow_nonneg (htp m).le k), ← Real.rpow_natCast, ← Real.rpow_mul (htp m).le,
      hα, Real.rpow_one]
  have hgood : ∀ᶠ m : ℕ in F, SepL (r (t m)) ∧ f ≤ (pairsL (δ m) (r (t m))).card := by
    have h1 : ∀ᶠ m : ℕ in F, ∀ a, a ∈ pairsL 0 p →
        1 ≤ dist (r (t m) a.1) (r (t m) a.2) ^ 2 ∧ dist (r (t m) a.1) (r (t m) a.2) ^ 2 ≤ 1 + δ m := by
      refine eventually_all.mpr fun a => ?_
      by_cases ha : a ∈ pairsL 0 p
      · exact (ht.eventually (hc a ha)).mono fun m hm _ => hm
      · exact Eventually.of_forall fun m hm => absurd hm ha
    have h2 : ∀ᶠ m : ℕ in F, ∀ a : Fin (n+1) × Fin (n+1), a.1 < a.2 → a ∉ pairsL 0 p →
        1 < dist (r (t m) a.1) (r (t m) a.2) ^ 2 := by
      refine eventually_all.mpr fun a => ?_
      by_cases hl : a.1 < a.2
      swap
      · exact Eventually.of_forall fun m hm => absurd hm hl
      by_cases ha : a ∈ pairsL 0 p
      · exact Eventually.of_forall fun m _ hm => absurd ha hm
      have h3 : 1 < dist (p a.1) (p a.2) ^ 2 := by
        by_contra! h
        exact ha (mem_pairsL.mpr ⟨hl,by linarith⟩)
      filter_upwards [((tendsto_dist F hrc a.1 a.2).pow 2).eventually_const_lt h3] with m hm _ _
      exact hm
    filter_upwards [h1,h2] with m h3 h4
    have key : ∀ i j, i < j → 1 ≤ dist (r (t m) i) (r (t m) j) := fun i j hij => by
      rw [sep_sq]
      by_cases ha : (i,j) ∈ pairsL 0 p
      · exact (h3 _ ha).1
      · exact (h4 (i,j) hij ha).le
    refine ⟨fun i j hij => ?_,?_⟩
    · rcases lt_or_gt_of_ne hij with h | h
      · exact key i j h
      · rw [dist_comm]; exact key j i h
    · rw [← hf]
      exact card_le_card fun a ha => mem_pairsL.mpr ⟨(mem_pairsL.mp ha).1,(h3 a ha).2⟩
  have hex : ∀ m, ∃ q : Fin (n+1) → E d,
      ((SepL (r (t m)) ∧ f ≤ (pairsL (δ m) (r (t m))).card) ∧ δ m ≤ δ₀) ∧ dist (r (t m)) p < ρ →
        SepL q ∧ (pairsL 0 q).card = f ∧ ∀ i, dist (r (t m) i) (q i) ≤ C * K^α * t m := by
    intro m
    by_cases hm : ((SepL (r (t m)) ∧ f ≤ (pairsL (δ m) (r (t m))).card) ∧ δ m ≤ δ₀) ∧ dist (r (t m)) p < ρ
    · obtain ⟨q,h1,h2,_,h3⟩ := h (δ m) (hδp m) hm.1.2 (r (t m)) hm.1.1.1 hm.2 hm.1.1.2
      refine ⟨q,fun _ => ⟨h1,h2,fun i => ?_⟩⟩
      have := h3 i
      rwa [hδα, ← mul_assoc] at this
    · exact ⟨p,fun h => absurd h hm⟩
  choose q hq using hex
  have hqe : ∀ᶠ m : ℕ in F, SepL (q m) ∧ (pairsL 0 (q m)).card = f ∧
      ∀ i, dist (r (t m) i) (q m i) ≤ C * K^α * t m := by
    filter_upwards [hgood,hδ0.eventually_le_const hδ₀,(tendsto_iff_dist_tendsto_zero.mp hrc).eventually_lt_const hρ]
      with m h1 h2 h3
    exact hq m ⟨⟨h1,h2⟩,h3⟩
  have hqp : Tendsto q F (𝓝 p) := by
    rw [tendsto_pi_nhds]
    intro i
    refine (tendsto_pi_nhds.mp hrc i).congr_dist ?_
    have h1 := ht0.const_mul (C*K^α)
    rw [mul_zero] at h1
    refine squeeze_zero' (Eventually.of_forall fun m => dist_nonneg) ?_ h1
    exact hqe.mono fun m hm => hm.2.2 i
  have hiso := hi F q hqp (hqe.mono fun m h => ⟨h.1,h.2.1⟩)
  obtain ⟨m,h1,⟨g,h2⟩,h3⟩ := (hqe.and (hiso.and (ht.eventually hL))).exists
  have h4 : dist (q m a) (q m b) = dist (p a) (p b) := by
    rw [h2]; exact g.dist_eq _ _
  rw [← h4] at h3
  have h5 : |dist (r (t m) a) (r (t m) b) - dist (q m a) (q m b)| ≤
      dist (r (t m) a) (q m a) + dist (r (t m) b) (q m b) := by
    rw [← Real.dist_eq]; exact dist_dist_dist_le _ _ _ _
  have h6 := h1.2.2 a
  have h7 := h1.2.2 b
  have h8 : L*t m ≤ (2*(C*K^α))*t m := by linarith
  exact le_of_mul_le_mul_right h8 (htp m)

/-- The same for a path that need not stay separated: a small dilation restores separation. -/
theorem path_constant_dilated {p : Fin (n+1) → E d} (hf : (pairsL 0 p).card = f)
    (hi : IsolatedL f p) {z : ℝ → Fin (n+1) → E d} (hz : Tendsto z (𝓝[>] 0) (𝓝 p))
    {k : ℕ} (hk : 0 < k) {κ : ℝ} (hκ : 0 < κ)
    (hc : ∀ a ∈ pairsL 0 p, ∀ᶠ t in 𝓝[>] (0:ℝ), |dist (z t a.1) (z t a.2) ^ 2 - 1| ≤ κ * t^k)
    {a b : Fin (n+1)} (hab : dist (p a) (p b) ^ 2 ≤ 3) {M : ℝ}
    (hM : ∀ᶠ t in 𝓝[>] (0:ℝ), M*t ≤ |dist (z t a) (z t b) ^ 2 - dist (p a) (p b) ^ 2|)
    (hMk : ∀ᶠ t in 𝓝[>] (0:ℝ), 16*(κ*t^k) ≤ M*t)
    {C α : ℝ} (hα : k * α = 1) (h : NearWith C α f p) : M ≤ 20 * (C * (4*κ)^α) := by
  let s : ℝ → ℝ := fun t => Real.sqrt (1 + 2*κ*t^k)
  have hpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have htk : Tendsto (fun t : ℝ => κ*t^k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have := (ht0.pow k).const_mul κ
    rwa [zero_pow hk.ne', mul_zero] at this
  have hs2 : ∀ t, 0 < t → s t^2 = 1 + 2*κ*t^k := fun t ht => Real.sq_sqrt (by positivity)
  have hs1 : Tendsto s (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ => 1 + 2*κ*t^k) (𝓝[>] (0:ℝ)) (𝓝 1) := by
      have := (htk.const_mul 2).const_add 1
      rw [mul_zero, add_zero] at this
      exact this.congr fun t => by ring
    have h2 := (Real.continuous_sqrt.tendsto 1).comp h1
    rwa [Real.sqrt_one] at h2
  have hsd : ∀ t x y, dist (s t • (x : E d)) (s t • y) ^ 2 = s t^2 * dist x y ^ 2 := fun t x y => by
    rw [dist_smul₀, mul_pow, Real.norm_eq_abs, sq_abs]
  have hr : Tendsto (fun t i => s t • z t i) (𝓝[>] 0) (𝓝 p) := by
    have := hs1.smul hz
    rwa [one_smul] at this
  have hsmall : ∀ᶠ t in 𝓝[>] (0:ℝ), κ*t^k ≤ 1/4 := htk.eventually_le_const (by norm_num)
  have key := path_constant (r := fun t i => s t • z t i) hf hi hr hk (K := 4*κ) (by positivity)
    (a := a) (b := b) (L := M/10) (fun e he => ?_) ?_ hα h
  · linarith
  · filter_upwards [hc e he,hpos,hsmall] with t h1 h2 h3
    rw [hsd, hs2 t h2]
    obtain ⟨h4,h5⟩ := abs_le.mp h1
    have h6 : 0 < κ*t^k := by positivity
    set y := κ*t^k
    rw [show 1 + 2*κ*t^k = 1 + 2*y by simp only [y]; ring, show 1 + 4*κ*t^k = 1 + 4*y by simp only [y]; ring]
    constructor <;> nlinarith
  · have hza : Tendsto (fun t => dist (z t a) (z t b)) (𝓝[>] 0) (𝓝 (dist (p a) (p b))) :=
      (tendsto_pi_nhds.mp hz a).dist (tendsto_pi_nhds.mp hz b)
    have hzl := (hza.pow 2).eventually_le_const (show dist (p a) (p b) ^ 2 < 4 by linarith)
    filter_upwards [hM,hMk,hpos,hsmall,hzl] with t h1 h2 h3 h4 h5
    have h6 : 0 < κ*t^k := by positivity
    set D := dist (p a) (p b)
    set Z := dist (z t a) (z t b) with hZ
    set R := dist (s t • z t a) (s t • z t b) with hR
    have hR2 : R^2 = Z^2 + 2*(κ*t^k)*Z^2 := by rw [hR, hsd, hs2 t h3]; ring
    have hD0 : 0 ≤ D := dist_nonneg
    have hZ0 : 0 ≤ Z := dist_nonneg
    have hR0 : 0 ≤ R := dist_nonneg
    have hZ2 : 0 ≤ Z^2 := sq_nonneg _
    have hy : 2*(κ*t^k)*Z^2 ≤ 8*(κ*t^k) := by nlinarith
    have hy0 : 0 ≤ 2*(κ*t^k)*Z^2 := by positivity
    have h7 : M*t/2 ≤ |R^2 - D^2| := by
      have h8 : |Z^2 - D^2| ≤ |R^2 - D^2| + 2*(κ*t^k)*Z^2 := by
        have : Z^2 - D^2 = (R^2 - D^2) - 2*(κ*t^k)*Z^2 := by rw [hR2]; ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_nonneg hy0]
      linarith
    have h9 : |R^2 - D^2| = |R - D| * (R + D) := by
      rw [show R^2 - D^2 = (R-D)*(R+D) by ring, abs_mul, abs_of_nonneg (add_nonneg hR0 hD0)]
    have hRb : R ≤ 3 := by nlinarith
    have hDb : D ≤ 2 := by nlinarith
    have h10 : |R - D| * (R + D) ≤ |R - D| * 5 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    linarith

#print axioms path_constant_dilated

end ContactProofs.PaperA
