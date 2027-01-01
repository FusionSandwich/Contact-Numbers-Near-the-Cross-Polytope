/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Stability

/-! # Slow sequences near a limit: the common part of Theorem `th:rates` -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n : ℕ}

/-- A trivial velocity field on a labelled set. -/
def TrivialL (p w : Fin n → E d) : Prop :=
  ∃ (b : E d) (W : E d →ₗ[ℝ] E d), (∀ x, ⟪W x, x⟫ = 0) ∧ ∀ i, w i = b + W (p i)

/-- Second-order rigidity of the contact framework of a labelled set: a first-order motion that
extends to second order is trivial. -/
def SecondRigidL (p : Fin n → E d) : Prop :=
  ∀ u w : Fin n → E d, (∀ i j, dist (p i) (p j) = 1 → ⟪p i - p j, u i - u j⟫ = 0) →
    (∀ i j, dist (p i) (p j) = 1 → ‖u i - u j‖^2 + 2 * ⟪p i - p j, w i - w j⟫ = 0) →
    TrivialL p u

theorem RigidL.second {p : Fin n → E d} (h : RigidL p) : SecondRigidL p := fun u _ hu _ => h u hu

/-- A sequence that converges to `q` but keeps a positive distance from all congruent copies of
`q` leaves in a nontrivial direction. -/
theorem slow_direction (F : Ultrafilter ℕ) {ε : ℕ → ℝ}
    {p : ℕ → Fin n → E d} {q : Fin n → E d} {c : ℕ → E d}
    (hq : Tendsto (fun (m : ℕ) i => p m i - c m) F (𝓝 q))
    (hpos : ∀ᶠ m : ℕ in F, ∃ η > 0, ∀ g : E d ≃ᵢ E d, η ≤ dist (p m) (g ∘ q))
    (hfar : ∀ᶠ m : ℕ in F, ∀ g : E d ≃ᵢ E d, ε m < dist (p m) (g ∘ q)) :
    ∃ (t : ℕ → ℝ) (w : ℕ → Fin n → E d) (z : Fin n → E d),
      Tendsto t F (𝓝 0) ∧ (∀ᶠ m : ℕ in F, 0 < t m ∧ ε m < t m) ∧ Tendsto w F (𝓝 z) ∧
      (∀ᶠ m : ℕ in F, ∀ i j, dist (p m i) (p m j) ^ 2 = ‖q i - q j‖^2 +
        t m * (2 * ⟪q i - q j, w m i - w m j⟫ + t m * ‖w m i - w m j‖^2)) ∧ ¬ TrivialL q z := by
  have hch : ∀ m : ℕ, ∃ g : E d ≃ᵢ E d,
      (∃ η > 0, ∀ h : E d ≃ᵢ E d, η ≤ dist (p m) (h ∘ q)) →
      ∀ h : E d ≃ᵢ E d, dist (p m) (g ∘ q) ≤ 2 * dist (p m) (h ∘ q) := by
    intro m
    by_cases hm : ∃ η > 0, ∀ h : E d ≃ᵢ E d, η ≤ dist (p m) (h ∘ q)
    · obtain ⟨η,h1,h2⟩ := hm
      have : Nonempty (E d ≃ᵢ E d) := ⟨IsometryEquiv.refl _⟩
      obtain ⟨g,hg⟩ := near_min (fun h : E d ≃ᵢ E d => dist (p m) (h ∘ q)) h1 h2
      exact ⟨g,fun _ => hg⟩
    · exact ⟨IsometryEquiv.refl _,fun h => absurd h hm⟩
  choose g hgm using hch
  let u : ℕ → Fin n → E d := fun m i => (g m).symm (p m i) - q i
  let t : ℕ → ℝ := fun m => ‖u m‖
  have hdist : ∀ (m : ℕ) (h : E d ≃ᵢ E d), dist (p m) ((g m) ∘ h ∘ q) = ‖(u m + q) - h ∘ q‖ := by
    intro m h
    rw [← dist_eq_norm]
    have h1 : ∀ i, dist (p m i) (((g m) ∘ h ∘ q) i) = dist ((u m + q) i) ((h ∘ q) i) := by
      intro i
      have : p m i = g m ((u m + q) i) := by simp [u]
      rw [this]
      exact (g m).isometry.dist_eq _ _
    rw [dist_pi_def, dist_pi_def]
    simp only [show ∀ i, nndist (p m i) (((g m) ∘ h ∘ q) i) = nndist ((u m + q) i) ((h ∘ q) i)
      from fun i => NNReal.eq (h1 i)]
  have ht : ∀ m : ℕ, t m = dist (p m) (g m ∘ q) := by
    intro m
    have := hdist m (IsometryEquiv.refl _)
    have h2 : (u m + q) - (IsometryEquiv.refl (E d)) ∘ q = u m := add_sub_cancel_right _ _
    rw [h2] at this
    exact this.symm
  have hall : ∀ᶠ m : ℕ in F, ε m < t m ∧ 0 < t m ∧
      ∀ h : E d ≃ᵢ E d, t m ≤ 2 * dist (p m) (h ∘ q) := by
    filter_upwards [hpos,hfar] with m hm hf
    have h1 := hf (g m)
    rw [← ht] at h1
    refine ⟨h1,?_,fun h => by rw [ht]; exact hgm m hm h⟩
    obtain ⟨η,h2,h3⟩ := hm
    rw [ht]; exact h2.trans_le (h3 _)
  have htz : Tendsto t F (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 2 * dist (fun i => p m i - c m) q) F (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.mp hq).const_mul 2
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) ?_ h1
    filter_upwards [hall] with m hm
    have h2 := hm.2.2 (IsometryEquiv.addRight (c m))
    have h3 : dist (p m) ((IsometryEquiv.addRight (c m)) ∘ q) =
        dist (fun i => p m i - c m) q := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      ext i : 1
      simp only [Pi.sub_apply, Function.comp_apply, IsometryEquiv.addRight_apply]
      abel
    rwa [h3] at h2
  let w : ℕ → Fin n → E d := fun m => (t m)⁻¹ • u m
  have hw1 : ∀ᶠ m : ℕ in F, ‖w m‖ = 1 := by
    filter_upwards [hall] with m hm
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hm.2.1]
    exact inv_mul_cancel₀ hm.2.1.ne'
  obtain ⟨z,hz1,hz⟩ := (isCompact_sphere (0 : Fin n → E d) 1).ultrafilter_le_nhds
    (F.map w) (by
      rw [le_principal_iff]
      refine Filter.mem_map.mpr ?_
      filter_upwards [hw1] with m hm
      simpa using hm)
  have hz' : Tendsto w F (𝓝 z) := hz
  have huw : ∀ᶠ m : ℕ in F, ∀ i, u m i = t m • w m i := by
    filter_upwards [hall] with m hm i
    simp only [w, Pi.smul_apply]
    rw [smul_inv_smul₀ hm.2.1.ne']
  refine ⟨t,w,z,htz,hall.mono fun m hm => ⟨hm.2.1,hm.1⟩,hz',?_,?_⟩
  · filter_upwards [huw] with m h3 i j
    have e1 : dist (p m i) (p m j) = dist ((g m).symm (p m i)) ((g m).symm (p m j)) :=
      ((g m).symm.isometry.dist_eq _ _).symm
    have e2 : (g m).symm (p m i) - (g m).symm (p m j) =
        (q i - q j) + t m • (w m i - w m j) := by
      rw [smul_sub, ← h3 i, ← h3 j]
      simp only [u]
      abel
    rw [e1, dist_eq_norm, e2, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  rintro ⟨b,W,hW,hbW⟩
  obtain ⟨G,hG0,hG⟩ := isometry_family b W hW
  have htn : Tendsto t F (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htz,hall.mono fun m hm => hm.2.1.ne'⟩
  let s : ℕ → Fin n → E d := fun m i => slope (fun r => G r (q i)) 0 (t m)
  have hsl : Tendsto s F (𝓝 z) := by
    rw [tendsto_pi_nhds]
    intro i
    rw [hbW i]
    exact (hasDerivAt_iff_tendsto_slope.mp (hG (q i))).comp htn
  have hlim : Tendsto (fun m : ℕ => 2 * ‖w m - s m‖) F (𝓝 0) := by
    have := ((hz'.sub hsl).norm).const_mul 2
    simpa using this
  have hge : ∀ᶠ m : ℕ in F, 1 ≤ 2 * ‖w m - s m‖ := by
    filter_upwards [hall,huw] with m hm hu
    have h1 := hm.2.2 ((G (t m)).trans (g m))
    have h2 := hdist m (G (t m))
    have h3 : (u m + q) - (G (t m)) ∘ q = t m • (w m - s m) := by
      ext i : 1
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Function.comp_apply, s, slope,
        vsub_eq_sub, sub_zero, smul_sub, hG0, smul_inv_smul₀ hm.2.1.ne', hu i]
      abel
    have h4 : dist (p m) (((G (t m)).trans (g m)) ∘ q) = t m * ‖w m - s m‖ := by
      change dist (p m) ((g m) ∘ (G (t m)) ∘ q) = _
      rw [h2, h3, norm_smul, Real.norm_eq_abs, abs_of_pos hm.2.1]
    rw [h4] at h1
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_left h hm.2.1]
  have := ge_of_tendsto hlim hge
  norm_num at this

/-- The limit of first-order residuals is again a first-order residual. -/
theorem residual_closed (F : Ultrafilter ℕ) (q : Fin n → E d) (T : Finset (Fin n × Fin n))
    {y : ℕ → Fin n → E d} {r : Fin n × Fin n → ℝ}
    (h : ∀ a ∈ T, Tendsto (fun m => 2 * ⟪q a.1 - q a.2, y m a.1 - y m a.2⟫) F (𝓝 (r a))) :
    ∃ w : Fin n → E d, ∀ a ∈ T, 2 * ⟪q a.1 - q a.2, w a.1 - w a.2⟫ = r a := by
  let L : (Fin n → E d) →ₗ[ℝ] (Fin n × Fin n → ℝ) :=
    { toFun := fun w a => if a ∈ T then 2 * ⟪q a.1 - q a.2, w a.1 - w a.2⟫ else 0
      map_add' := by
        intro x y
        ext a
        simp only [Pi.add_apply]
        split
        · rw [← mul_add, ← inner_add_right]; congr 2; abel
        · simp
      map_smul' := by
        intro c x
        ext a
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        split
        · rw [← smul_sub, inner_smul_right]; ring
        · simp }
  have hc : IsClosed (LinearMap.range L : Set (Fin n × Fin n → ℝ)) :=
    Submodule.closed_of_finiteDimensional _
  have hl : Tendsto (fun m => L (y m)) F (𝓝 fun a => if a ∈ T then r a else 0) := by
    rw [tendsto_pi_nhds]
    intro a
    by_cases ha : a ∈ T
    · simp only [if_pos ha]
      refine (h a ha).congr fun m => ?_
      simp [L, ha]
    · simp only [if_neg ha]
      refine tendsto_const_nhds.congr fun m => ?_
      simp [L, ha]
  obtain ⟨w,hw⟩ := hc.mem_of_tendsto hl (Eventually.of_forall fun m => ⟨y m,rfl⟩)
  refine ⟨w,fun a ha => ?_⟩
  have := congrFun hw a
  simpa [L, ha] using this

/-- A limit direction with vanishing residuals is an infinitesimal motion of second order. -/
theorem direction_flex (F : Ultrafilter ℕ) {q z : Fin n → E d} {t : ℕ → ℝ} {w : ℕ → Fin n → E d}
    (ht : Tendsto t F (𝓝 0)) (hw : Tendsto w F (𝓝 z)) (T : Finset (Fin n × Fin n))
    (h : ∀ a ∈ T, Tendsto (fun m => 2 * ⟪q a.1 - q a.2, (t m)⁻¹ • w m a.1 - (t m)⁻¹ • w m a.2⟫ +
      ‖w m a.1 - w m a.2‖^2) F (𝓝 0)) (h0 : ∀ᶠ m : ℕ in F, 0 < t m) :
    (∀ a ∈ T, ⟪q a.1 - q a.2, z a.1 - z a.2⟫ = 0) ∧
    ∃ y : Fin n → E d, ∀ a ∈ T, ‖z a.1 - z a.2‖^2 + 2 * ⟪q a.1 - q a.2, y a.1 - y a.2⟫ = 0 := by
  have hwi : ∀ i, Tendsto (fun m => w m i) F (𝓝 (z i)) := tendsto_pi_nhds.mp hw
  have hn : ∀ a : Fin n × Fin n, Tendsto (fun m => ‖w m a.1 - w m a.2‖^2) F (𝓝 (‖z a.1 - z a.2‖^2)) :=
    fun a => ((hwi a.1).sub (hwi a.2)).norm.pow 2
  have h1 : ∀ a ∈ T, Tendsto (fun m => 2 * ⟪q a.1 - q a.2, (t m)⁻¹ • w m a.1 - (t m)⁻¹ • w m a.2⟫)
      F (𝓝 (-‖z a.1 - z a.2‖^2)) := by
    intro a ha
    have := (h a ha).sub (hn a)
    simpa using this
  constructor
  · intro a ha
    have h2 := ht.mul (h1 a ha)
    rw [zero_mul] at h2
    have h3 : Tendsto (fun m => 2 * ⟪q a.1 - q a.2, w m a.1 - w m a.2⟫) F
        (𝓝 (2 * ⟪q a.1 - q a.2, z a.1 - z a.2⟫)) :=
      (tendsto_const_nhds.inner ((hwi a.1).sub (hwi a.2))).const_mul 2
    have h4 := tendsto_nhds_unique (h3.congr' (h0.mono fun m hm => by
      rw [← smul_sub, inner_smul_right]
      field_simp)) h2
    linarith
  · obtain ⟨y,hy⟩ := residual_closed F q T (y := fun m i => (t m)⁻¹ • w m i)
      (r := fun a => -‖z a.1 - z a.2‖^2) h1
    exact ⟨y,fun a ha => by rw [hy a ha]; ring⟩

theorem contact_all {q u w : Fin n → E d} (hq : SepL q)
    (h1 : ∀ a ∈ pairsL 0 q, ⟪q a.1 - q a.2, u a.1 - u a.2⟫ = 0)
    (h2 : ∀ a ∈ pairsL 0 q, ‖u a.1 - u a.2‖^2 + 2 * ⟪q a.1 - q a.2, w a.1 - w a.2⟫ = 0)
    (h : SecondRigidL q) : TrivialL q u := by
  have key : ∀ i j, dist (q i) (q j) = 1 → (i,j) ∈ pairsL 0 q ∨ (j,i) ∈ pairsL 0 q := by
    intro i j hij
    have hne : i ≠ j := by
      rintro rfl
      rw [dist_self] at hij
      norm_num at hij
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl (mem_pairsL.mpr ⟨h,(hq.contact hne).mpr hij⟩)
    · exact Or.inr (mem_pairsL.mpr ⟨h,(hq.contact hne.symm).mpr (by rw [dist_comm]; exact hij)⟩)
  have flip : ∀ (a b x y : E d), ⟪b - a, y - x⟫ = ⟪a - b, x - y⟫ := fun a b x y => by
    rw [← neg_sub a b, ← neg_sub x y, inner_neg_neg]
  refine h u w (fun i j hij => ?_) (fun i j hij => ?_)
  · rcases key i j hij with h3 | h3
    · exact h1 (i,j) h3
    · exact (flip (q i) (q j) (u i) (u j)).symm.trans (h1 (j,i) h3)
  · rcases key i j hij with h3 | h3
    · exact h2 (i,j) h3
    · have h4 : ‖u j - u i‖^2 + 2 * ⟪q j - q i, w j - w i⟫ = 0 := h2 (j,i) h3
      rwa [flip, norm_sub_rev] at h4

/-- The square-root estimate. -/
theorem root_limit (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    {δ : ℕ → ℝ} (h0 : ∀ m, 0 < δ m)
    {p : ℕ → Fin (n+1) → E d} (hp : ∀ m, SepL (p m)) {q : Fin (n+1) → E d}
    (hr : SecondRigidL q) (hq : Tendsto (fun (m : ℕ) i => p m i - p m 0) F (𝓝 q))
    (hg : ∀ᶠ m : ℕ in F, pairsL (δ m) (p m) = pairsL 0 q) (hs : SepL q)
    (hfar : ∀ᶠ m : ℕ in F, ∀ g : E d ≃ᵢ E d, (m : ℝ) * Real.sqrt (δ m) < dist (p m) (g ∘ q)) :
    False := by
  have hone : ∀ᶠ m : ℕ in F, 1 ≤ m := hF (eventually_ge_atTop 1)
  obtain ⟨t,w,z,ht,ht0,hw,he,hz⟩ := slow_direction F (c := fun m => p m 0) hq (by
    filter_upwards [hone,hfar] with m h1 h2
    exact ⟨m * Real.sqrt (δ m),mul_pos (by exact_mod_cast h1) (Real.sqrt_pos.mpr (h0 m)),
      fun g => (h2 g).le⟩) hfar
  have hinv : Tendsto (fun m : ℕ => 1 / (m : ℝ)) F (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.mono_left hF
  obtain ⟨h1,y,h2⟩ := direction_flex F ht hw (pairsL 0 q) (fun a ha => by
    have hlt := (mem_pairsL.mp ha).1
    refine squeeze_zero' (g := fun m : ℕ => 1/(m:ℝ)) (t₀ := (F : Filter ℕ)) ?_ ?_ hinv
    all_goals
      filter_upwards [hone,hg,ht0,he] with m h1 h2 h3 h4
      have h5 := h4 a.1 a.2
      have h6 : ‖q a.1 - q a.2‖ = 1 := by
        rw [← dist_eq_norm]; exact (hs.contact hlt.ne).mp (mem_pairsL.mp ha).2
      rw [h6] at h5
      have h7 : ⟪q a.1 - q a.2, (t m)⁻¹ • w m a.1 - (t m)⁻¹ • w m a.2⟫ =
          (t m)⁻¹ * ⟪q a.1 - q a.2, w m a.1 - w m a.2⟫ := by rw [← smul_sub, inner_smul_right]
      have h8 : dist (p m a.1) (p m a.2) ^ 2 = 1 + (t m)^2 *
          (2 * ((t m)⁻¹ * ⟪q a.1 - q a.2, w m a.1 - w m a.2⟫) + ‖w m a.1 - w m a.2‖^2) := by
        have := h3.1.ne'
        rw [h5]; field_simp
      rw [h7]
      set c := 2 * ((t m)⁻¹ * ⟪q a.1 - q a.2, w m a.1 - w m a.2⟫) + ‖w m a.1 - w m a.2‖^2
      have h9 := (sep_sq _ _).mp (hp m a.1 a.2 hlt.ne)
      have h10 := (mem_pairsL.mp (h2 ▸ ha)).2
      have h11 : 0 < (t m)^2 := pow_pos h3.1 2
    · by_contra! h
      nlinarith [mul_neg_of_pos_of_neg h11 h]
    · have hm : (1:ℝ) ≤ m := by exact_mod_cast h1
      rw [le_div_iff₀ (by linarith)]
      have h12 : (m * Real.sqrt (δ m))^2 < (t m)^2 :=
        pow_lt_pow_left₀ h3.2 (by positivity) two_ne_zero
      rw [mul_pow, Real.sq_sqrt (h0 m).le] at h12
      have h13 : (t m)^2 * c ≤ δ m := by linarith
      by_contra! h
      have h14 : 0 < c := by
        by_contra! hc
        nlinarith
      have h15 : (t m)^2 * c * m^2 ≤ δ m * m^2 := mul_le_mul_of_nonneg_right h13 (by positivity)
      have h16 : c * m ≤ c * m^2 := by nlinarith
      nlinarith) (ht0.mono fun m h => h.1)
  exact hz (contact_all hs h1 h2 hr)

/-- Compactness: an estimate that holds along sequences holds uniformly. -/
theorem stability_general {f : ℕ} {ψ : ℝ → ℝ} (hψ : ∀ δ, 0 < δ → 0 ≤ ψ δ)
    (hmax : ∀ p : Fin (n+1) → E d, SepL p → (pairsL 0 p).card ≤ f)
    (hlin : ∀ (F : Ultrafilter ℕ), (F : Filter ℕ) ≤ atTop → ∀ δ : ℕ → ℝ, (∀ m, 0 < δ m) →
      ∀ p : ℕ → Fin (n+1) → E d, (∀ m, SepL (p m)) → ∀ q : Fin (n+1) → E d,
      Tendsto (fun (m : ℕ) i => p m i - p m 0) F (𝓝 q) →
      (∀ᶠ m : ℕ in F, pairsL (δ m) (p m) = pairsL 0 q) → SepL q → (pairsL 0 q).card = f →
      (∀ᶠ m : ℕ in F, ∀ g : E d ≃ᵢ E d, (m : ℝ) * ψ (δ m) < dist (p m) (g ∘ q)) → False) :
    ∃ δ₀ > 0, ∃ C : ℝ, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ p : Fin (n+1) → E d, SepL p →
      f ≤ (pairsL δ p).card → ∃ q : Fin (n+1) → E d, SepL q ∧ (pairsL 0 q).card = f ∧
        pairsL δ p = pairsL 0 q ∧ ∀ i, dist (p i) (q i) ≤ C * ψ δ := by
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  have hlim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨δ₁,hδ₁,hconn⟩ : ∃ δ₁ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₁ → ∀ p : Fin (n+1) → E d, SepL p →
      ShortConn δ p → (pairsL δ p).card ≤ f := by
    by_contra! hbad
    have hb : ∀ m : ℕ, ∃ δ, 0 ≤ δ ∧ δ ≤ 1 / ((m : ℝ) + 1) ∧ ∃ p : Fin (n+1) → E d,
        SepL p ∧ ShortConn δ p ∧ f < (pairsL δ p).card := by
      intro m
      obtain ⟨δ,h1,h2,p,h3,h4,h5⟩ := hbad (1 / ((m : ℝ) + 1)) (by positivity)
      exact ⟨δ,h1,h2,p,h3,h4,h5⟩
    choose δ h1 h2 p h3 h4 h5 using hb
    have hle : ∀ m, δ m ≤ 3 := fun m => (h2 m).trans (by
      rw [div_le_iff₀ (by positivity)]
      have : (0:ℝ) ≤ m := Nat.cast_nonneg m
      linarith)
    obtain ⟨q,_,_,hqf,heq⟩ := compact_limit F hF hmax (squeeze_zero h1 h2 hlim) h3
      (fun m i => (h4 m).bounded (hle m) 0 i) (fun m => (h5 m).le)
    obtain ⟨m,hm⟩ := heq.exists
    have := h5 m
    rw [hm, hqf] at this
    omega
  by_contra! hbad
  have hb : ∀ m : ℕ, ∃ δ, 0 < δ ∧ δ ≤ min δ₁ (1 / ((m : ℝ) + 1)) ∧ ∃ p : Fin (n+1) → E d,
      SepL p ∧ f ≤ (pairsL δ p).card ∧ ∀ q : Fin (n+1) → E d, SepL q → (pairsL 0 q).card = f →
        pairsL δ p = pairsL 0 q → ∃ i, (m : ℝ) * ψ δ < dist (p i) (q i) := by
    intro m
    obtain ⟨δ,h1,h2,p,h3,h4,h5⟩ := hbad (min δ₁ (1 / ((m : ℝ) + 1)))
      (lt_min hδ₁ (by positivity)) m
    exact ⟨δ,h1,h2,p,h3,h4,h5⟩
  choose δ h1 h2 p h3 h4 h5 using hb
  have h2a : ∀ m, δ m ≤ δ₁ := fun m => (h2 m).trans (min_le_left _ _)
  have h2b : ∀ m : ℕ, δ m ≤ 1 / ((m : ℝ) + 1) := fun m => (h2 m).trans (min_le_right _ _)
  have hle : ∀ m, δ m ≤ 3 := fun m => (h2b m).trans (by
    rw [div_le_iff₀ (by positivity)]
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  have hall := fun m => merge_bound (h1 m).le (hconn (δ m) (h1 m).le (h2a m)) (p m) (h3 m)
  obtain ⟨q,hq,hqs,hqf,heq⟩ := compact_limit F hF hmax (squeeze_zero (fun m => (h1 m).le) h2b hlim) h3
    (fun m i => ((hall m).2 (h4 m)).bounded (hle m) 0 i) h4
  refine hlin F hF δ h1 p h3 q hq heq hqs hqf ?_
  filter_upwards [heq] with m hm g
  have hdg : ∀ i j, dist ((g ∘ q) i) ((g ∘ q) j) = dist (q i) (q j) :=
    fun i j => g.isometry.dist_eq _ _
  have hpg : pairsL 0 (g ∘ q) = pairsL 0 q := by
    ext a
    rw [mem_pairsL, mem_pairsL, hdg]
  obtain ⟨i,hi⟩ := h5 m (g ∘ q) (fun i j hij => by rw [hdg]; exact hqs i j hij)
    (by rw [hpg]; exact hqf) (by rw [hpg]; exact hm)
  exact hi.trans_le (dist_le_pi_dist _ _ i)

#print axioms root_limit
#print axioms stability_general

end ContactProofs.PaperA
