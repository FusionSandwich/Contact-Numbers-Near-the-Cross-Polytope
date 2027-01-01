/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.StabilityMerge

/-! # Compactness and the linear estimate

Infinitesimal rigidity of every maximizer implies linear stability from the number of short
pairs. This is Section `sec:stability` for an arbitrary dimension and an arbitrary number of
points. Limits are taken along one ultrafilter instead of successive subsequences. -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n : ℕ}

/-- Rigidity of a labelled set. -/
def RigidL (p : Fin n → E d) : Prop :=
  ∀ w : Fin n → E d, (∀ i j, dist (p i) (p j) = 1 → ⟪p i - p j, w i - w j⟫ = 0) →
    ∃ (b : E d) (W : E d →ₗ[ℝ] E d), (∀ x, ⟪W x, x⟫ = 0) ∧ ∀ i, w i = b + W (p i)

theorem rigidL_of_rigid {p : Fin n → E d} (hp : Function.Injective p)
    (h : Rigid (univ.image p)) : RigidL p := by
  intro w hw
  by_cases hn : Nonempty (Fin n)
  swap
  · exact ⟨0,0,by simp,fun i => absurd ⟨i⟩ hn⟩
  have hinv : ∀ i, w (Function.invFun p (p i)) = w i := fun i => by
    rw [Function.leftInverse_invFun hp i]
  obtain ⟨b,W,hW,he⟩ := h (fun x => w (Function.invFun p x)) (by
    intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    simp only [hinv]
    exact hw i j hxy)
  exact ⟨b,W,hW,fun i => (hinv i).symm.trans (he _ (mem_image_of_mem _ (mem_univ i)))⟩

/-- A one-parameter family of isometries with a prescribed trivial velocity. -/
theorem isometry_family_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (b : H) (A : H →L[ℝ] H) (hW : ∀ x, ⟪A x, x⟫ = 0) :
    ∃ G : ℝ → (H ≃ᵢ H), (∀ x, G 0 x = x) ∧ ∀ x, HasDerivAt (fun t => G t x) (b + A x) 0 := by
  let _ : NormedAlgebra ℚ (H →L[ℝ] H) := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  have hskew : A ∈ skewAdjoint (H →L[ℝ] H) := by
    rw [skewAdjoint.mem_iff, ContinuousLinearMap.star_eq_adjoint]
    symm
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    have h := hW (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hW, hW] at h
    rw [ContinuousLinearMap.neg_apply, inner_neg_left]
    rw [real_inner_comm x (A y)] at h
    linarith
  have hu : ∀ t : ℝ, NormedSpace.exp (t • A) ∈ unitary (H →L[ℝ] H) := fun t =>
    NormedSpace.exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.smul_mem t hskew)
  let G : ℝ → (H ≃ᵢ H) := fun t =>
    (Unitary.linearIsometryEquiv ⟨_,hu t⟩).toIsometryEquiv.trans (IsometryEquiv.addRight (t • b))
  have hG : ∀ t x, G t x = NormedSpace.exp (t • A) x + t • b := fun _ _ => rfl
  have z0 : (0:ℝ) • A = 0 := zero_smul ℝ A
  refine ⟨G,?_,?_⟩
  · intro x
    rw [hG, z0, zero_smul, NormedSpace.exp_zero, add_zero]
    rfl
  · intro x
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) A 0
    rw [z0, NormedSpace.exp_zero, one_mul] at h1
    have h2 := (ContinuousLinearMap.apply ℝ H x).hasFDerivAt.comp_hasDerivAt (0:ℝ) h1
    have h3 := (hasDerivAt_id (0:ℝ)).smul_const b
    refine ((h2.add h3).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun t => rfl)
    rw [one_smul]
    exact add_comm _ _

theorem isometry_family (b : E d) (W : E d →ₗ[ℝ] E d) (hW : ∀ x, ⟪W x, x⟫ = 0) :
    ∃ G : ℝ → (E d ≃ᵢ E d), (∀ x, G 0 x = x) ∧
      ∀ x, HasDerivAt (fun t => G t x) (b + W x) 0 :=
  isometry_family_aux b (LinearMap.toContinuousLinearMap W) hW

/-- Limits of nearly extremal sets with bounded diameter. -/
theorem compact_limit (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop) {f : ℕ}
    (hmax : ∀ p : Fin (n+1) → E d, SepL p → (pairsL 0 p).card ≤ f)
    {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    {p : ℕ → Fin (n+1) → E d} (hp : ∀ m, SepL (p m)) {R : ℝ}
    (hb : ∀ m i, dist (p m i) (p m 0) ≤ R) (hf : ∀ m, f ≤ (pairsL (δ m) (p m)).card) :
    ∃ q : Fin (n+1) → E d, Tendsto (fun (m : ℕ) i => p m i - p m 0) F (𝓝 q) ∧ SepL q ∧
      (pairsL 0 q).card = f ∧ ∀ᶠ m : ℕ in F, pairsL (δ m) (p m) = pairsL 0 q := by
  have hR : 0 ≤ R := dist_nonneg.trans (hb 0 0)
  obtain ⟨q,_,hq⟩ := (isCompact_closedBall (0 : Fin (n+1) → E d) R).ultrafilter_le_nhds
    (F.map fun m i => p m i - p m 0) (by
      rw [le_principal_iff]
      refine Filter.mem_map.mpr (Eventually.of_forall fun m => ?_)
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hR]
      intro i
      rw [← dist_eq_norm]
      exact hb m i)
  have hq' : Tendsto (fun (m : ℕ) i => p m i - p m 0) F (𝓝 q) := hq
  have hqi : ∀ i, Tendsto (fun m : ℕ => p m i - p m 0) F (𝓝 (q i)) := tendsto_pi_nhds.mp hq'
  have hdist : ∀ i j, Tendsto (fun m : ℕ => dist (p m i) (p m j)) F (𝓝 (dist (q i) (q j))) := by
    intro i j
    have := (hqi i).dist (hqi j)
    simpa only [dist_sub_right] using this
  have hs : SepL q := fun i j hij =>
    ge_of_tendsto (hdist i j) (Eventually.of_forall fun m => hp m i j hij)
  have hsub : ∀ᶠ m : ℕ in F, pairsL (δ m) (p m) ⊆ pairsL 0 q := by
    have : ∀ a : Fin (n+1) × Fin (n+1), ∀ᶠ m : ℕ in F, a ∈ pairsL (δ m) (p m) → a ∈ pairsL 0 q := by
      intro a
      by_cases ha : a ∈ pairsL 0 q
      · exact Eventually.of_forall fun _ _ => ha
      by_cases hl : a.1 < a.2
      swap
      · exact Eventually.of_forall fun m hm => absurd (mem_pairsL.mp hm).1 hl
      have h1 : 1 + 0 < dist (q a.1) (q a.2) ^ 2 := by
        by_contra! h
        exact ha (mem_pairsL.mpr ⟨hl,h⟩)
      have h2 : Tendsto (fun m : ℕ => dist (p m a.1) (p m a.2) ^ 2 - (1 + δ m)) F
          (𝓝 (dist (q a.1) (q a.2) ^ 2 - (1 + 0))) :=
        ((hdist _ _).pow 2).sub ((hδ.mono_left hF).const_add 1)
      filter_upwards [h2.eventually_const_lt (sub_pos.mpr h1)] with m hm hmem
      linarith [(mem_pairsL.mp hmem).2]
    filter_upwards [eventually_all.mpr this] with m hm a ha using hm a ha
  have hqf := hmax q hs
  have heq : ∀ᶠ m : ℕ in F, pairsL (δ m) (p m) = pairsL 0 q := by
    filter_upwards [hsub] with m hm
    exact eq_of_subset_of_card_le hm (hqf.trans (hf m))
  obtain ⟨m,hm⟩ := heq.exists
  exact ⟨q,hq',hs,le_antisymm hqf (hm ▸ hf m),heq⟩

/-- An infimum bounded away from zero is attained up to the factor two. -/
theorem near_min {ι : Type*} [Nonempty ι] (D : ι → ℝ) {ε : ℝ} (hε : 0 < ε) (h : ∀ i, ε ≤ D i) :
    ∃ i, ∀ j, D i ≤ 2 * D j := by
  have hb : BddBelow (Set.range D) := ⟨ε,by rintro _ ⟨i,rfl⟩; exact h i⟩
  have h1 : ε ≤ iInf D := le_ciInf h
  obtain ⟨i,hi⟩ := exists_lt_of_ciInf_lt (show iInf D < 2 * iInf D by linarith)
  exact ⟨i,fun j => hi.le.trans (by linarith [ciInf_le hb j])⟩

/-- The linear estimate: a sequence of short graphs converging to a rigid contact graph stays
within a bounded multiple of the tolerance. -/
theorem linear_limit (F : Ultrafilter ℕ) (hF : (F : Filter ℕ) ≤ atTop)
    {δ : ℕ → ℝ} (h0 : ∀ m, 0 < δ m)
    {p : ℕ → Fin (n+1) → E d} (hp : ∀ m, SepL (p m)) {q : Fin (n+1) → E d}
    (hr : RigidL q) (hq : Tendsto (fun (m : ℕ) i => p m i - p m 0) F (𝓝 q))
    (hg : ∀ᶠ m : ℕ in F, pairsL (δ m) (p m) = pairsL 0 q) (hs : SepL q)
    (hfar : ∀ᶠ m : ℕ in F, ∀ g : E d ≃ᵢ E d, (m : ℝ) * δ m < dist (p m) (g ∘ q)) : False := by
  have hone : ∀ᶠ m : ℕ in F, 1 ≤ m := hF (eventually_ge_atTop 1)
  have hch : ∀ m : ℕ, ∃ g : E d ≃ᵢ E d,
      (0 < (m : ℝ) * δ m ∧ ∀ h : E d ≃ᵢ E d, (m : ℝ) * δ m < dist (p m) (h ∘ q)) →
      ∀ h : E d ≃ᵢ E d, dist (p m) (g ∘ q) ≤ 2 * dist (p m) (h ∘ q) := by
    intro m
    by_cases hm : 0 < (m : ℝ) * δ m ∧ ∀ h : E d ≃ᵢ E d, (m : ℝ) * δ m < dist (p m) (h ∘ q)
    · have : Nonempty (E d ≃ᵢ E d) := ⟨IsometryEquiv.refl _⟩
      obtain ⟨g,hg⟩ := near_min (fun h : E d ≃ᵢ E d => dist (p m) (h ∘ q)) hm.1
        fun h => (hm.2 h).le
      exact ⟨g,fun _ => hg⟩
    · exact ⟨IsometryEquiv.refl _,fun h => absurd h hm⟩
  choose g hgm using hch
  let u : ℕ → Fin (n+1) → E d := fun m i => (g m).symm (p m i) - q i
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
  have hall : ∀ᶠ m : ℕ in F, (m : ℝ) * δ m < t m ∧ 0 < t m ∧ 1 ≤ m ∧
      ∀ h : E d ≃ᵢ E d, t m ≤ 2 * dist (p m) (h ∘ q) := by
    filter_upwards [hone,hfar] with m hm hf
    have hpos : 0 < (m : ℝ) * δ m := mul_pos (by exact_mod_cast hm) (h0 m)
    have h1 := hf (g m)
    rw [← ht] at h1
    refine ⟨h1,hpos.trans h1,hm,fun h => ?_⟩
    rw [ht]
    exact hgm m ⟨hpos,hf⟩ h
  have htz : Tendsto t F (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 2 * dist (fun i => p m i - p m 0) q) F (𝓝 0) := by
      have := (tendsto_iff_dist_tendsto_zero.mp hq).const_mul 2
      simpa using this
    refine squeeze_zero' (Eventually.of_forall fun m => norm_nonneg _) ?_ h1
    filter_upwards [hall] with m hm
    have h2 := hm.2.2.2 (IsometryEquiv.addRight (p m 0))
    have h3 : dist (p m) ((IsometryEquiv.addRight (p m 0)) ∘ q) =
        dist (fun i => p m i - p m 0) q := by
      rw [dist_eq_norm, dist_eq_norm]
      congr 1
      ext i : 1
      simp only [Pi.sub_apply, Function.comp_apply, IsometryEquiv.addRight_apply]
      abel
    rwa [h3] at h2
  let w : ℕ → Fin (n+1) → E d := fun m => (t m)⁻¹ • u m
  have hw1 : ∀ᶠ m : ℕ in F, ‖w m‖ = 1 := by
    filter_upwards [hall] with m hm
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hm.2.1]
    exact inv_mul_cancel₀ hm.2.1.ne'
  obtain ⟨z,hz1,hz⟩ := (isCompact_sphere (0 : Fin (n+1) → E d) 1).ultrafilter_le_nhds
    (F.map w) (by
      rw [le_principal_iff]
      refine Filter.mem_map.mpr ?_
      filter_upwards [hw1] with m hm
      simpa using hm)
  have hz' : Tendsto w F (𝓝 z) := hz
  have hzi : ∀ i, Tendsto (fun m : ℕ => w m i) F (𝓝 (z i)) := tendsto_pi_nhds.mp hz'
  have huw : ∀ᶠ m : ℕ in F, ∀ i, u m i = t m • w m i := by
    filter_upwards [hall] with m hm i
    simp only [w, Pi.smul_apply]
    rw [smul_inv_smul₀ hm.2.1.ne']
  -- the limiting direction is an infinitesimal motion
  have hmot : ∀ i j, dist (q i) (q j) = 1 → ⟪q i - q j, z i - z j⟫ = 0 := by
    intro i j hij
    have hne : i ≠ j := by
      rintro rfl
      rw [dist_self] at hij
      norm_num at hij
    have hshort : ∀ᶠ m : ℕ in F, dist (p m i) (p m j) ^ 2 ≤ 1 + δ m := by
      filter_upwards [hg] with m hm
      rcases lt_or_gt_of_ne hne with h | h
      · have : (i,j) ∈ pairsL (δ m) (p m) := by
          rw [hm]
          exact mem_pairsL.mpr ⟨h,(hs.contact hne).mpr hij⟩
        exact (mem_pairsL.mp this).2
      · have : (j,i) ∈ pairsL (δ m) (p m) := by
          rw [hm]
          exact mem_pairsL.mpr ⟨h,(hs.contact hne.symm).mpr (by rw [dist_comm]; exact hij)⟩
        rw [dist_comm]
        exact (mem_pairsL.mp this).2
    let c : ℕ → ℝ := fun m => 2 * ⟪q i - q j, w m i - w m j⟫ + t m * ‖w m i - w m j‖ ^ 2
    have hc : Tendsto c F (𝓝 (2 * ⟪q i - q j, z i - z j⟫ + 0 * ‖z i - z j‖ ^ 2)) :=
      ((tendsto_const_nhds.inner ((hzi i).sub (hzi j))).const_mul 2).add
        (htz.mul (((hzi i).sub (hzi j)).norm.pow 2))
    have hbd : ∀ᶠ m : ℕ in F, 0 ≤ c m ∧ c m ≤ 1 / (m : ℝ) := by
      filter_upwards [hshort,hall,huw] with m h1 h2 h3
      have h4 : dist (p m i) (p m j) ^ 2 = 1 + t m * c m := by
        have e1 : dist (p m i) (p m j) = dist ((g m).symm (p m i)) ((g m).symm (p m j)) :=
          ((g m).symm.isometry.dist_eq _ _).symm
        have e2 : (g m).symm (p m i) - (g m).symm (p m j) =
            (q i - q j) + t m • (w m i - w m j) := by
          rw [smul_sub, ← h3 i, ← h3 j]
          simp only [u]
          abel
        have e3 : ‖q i - q j‖ = 1 := by rw [← dist_eq_norm, hij]
        rw [e1, dist_eq_norm, e2, norm_add_sq_real, e3, inner_smul_right, norm_smul, mul_pow,
          Real.norm_eq_abs, sq_abs]
        simp only [c]
        ring
      have h5 := (sep_sq _ _).mp (hp m i j hne)
      have hm : (0:ℝ) < m := by exact_mod_cast h2.2.2.1
      constructor
      · by_contra! h
        nlinarith [mul_neg_of_pos_of_neg h2.2.1 h]
      · rw [le_div_iff₀ hm]
        by_contra! h
        have h6 : t m * c m ≤ δ m := by linarith
        have h7 : t m * (c m * m) ≤ m * δ m := by nlinarith
        nlinarith [mul_lt_mul_of_pos_left h h2.2.1]
    have hinv : Tendsto (fun m : ℕ => 1 / (m : ℝ)) F (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat.mono_left hF
    have hc0 : Tendsto c F (𝓝 0) :=
      squeeze_zero' (hbd.mono fun _ h => h.1) (hbd.mono fun _ h => h.2) hinv
    have := tendsto_nhds_unique hc hc0
    linarith
  obtain ⟨b,W,hW,hbW⟩ := hr z hmot
  obtain ⟨G,hG0,hG⟩ := isometry_family b W hW
  have htn : Tendsto t F (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨htz,hall.mono fun m hm => hm.2.1.ne'⟩
  let s : ℕ → Fin (n+1) → E d := fun m i => slope (fun r => G r (q i)) 0 (t m)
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
    have h1 := hm.2.2.2 ((G (t m)).trans (g m))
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

/-- Stability for labelled sets. -/
theorem stability_labelled {f : ℕ}
    (hmax : ∀ p : Fin (n+1) → E d, SepL p → (pairsL 0 p).card ≤ f)
    (hrig : ∀ p : Fin (n+1) → E d, SepL p → (pairsL 0 p).card = f → RigidL p) :
    ∃ δ₀ > 0, ∃ C : ℝ, ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ p : Fin (n+1) → E d, SepL p →
      f ≤ (pairsL δ p).card → ∃ q : Fin (n+1) → E d, SepL q ∧ (pairsL 0 q).card = f ∧
        pairsL δ p = pairsL 0 q ∧ ∀ i, dist (p i) (q i) ≤ C * δ := by
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  have hlim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  -- uniform bound for small tolerances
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
  have hb : ∀ m : ℕ, ∃ δ, 0 ≤ δ ∧ δ ≤ min δ₁ (1 / ((m : ℝ) + 1)) ∧ ∃ p : Fin (n+1) → E d,
      SepL p ∧ f ≤ (pairsL δ p).card ∧ ∀ q : Fin (n+1) → E d, SepL q → (pairsL 0 q).card = f →
        pairsL δ p = pairsL 0 q → ∃ i, (m : ℝ) * δ < dist (p i) (q i) := by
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
  have hall := fun m => merge_bound (h1 m) (hconn (δ m) (h1 m) (h2a m)) (p m) (h3 m)
  have hpos : ∀ m, 0 < δ m := by
    intro m
    refine lt_of_le_of_ne (h1 m) fun h => ?_
    have h6 := h5 m (p m) (h3 m)
    rw [h] at h6
    obtain ⟨i,hi⟩ := h6 (le_antisymm (hall m).1 (h4 m)) rfl
    rw [dist_self] at hi
    exact absurd hi (not_lt.mpr (mul_nonneg (Nat.cast_nonneg m) (h1 m)))
  obtain ⟨q,hq,hqs,hqf,heq⟩ := compact_limit F hF hmax (squeeze_zero h1 h2b hlim) h3
    (fun m i => ((hall m).2 (h4 m)).bounded (hle m) 0 i) h4
  refine linear_limit F hF hpos h3 (hrig q hqs hqf) hq heq hqs ?_
  filter_upwards [heq] with m hm g
  have hdg : ∀ i j, dist ((g ∘ q) i) ((g ∘ q) j) = dist (q i) (q j) :=
    fun i j => g.isometry.dist_eq _ _
  have hpg : pairsL 0 (g ∘ q) = pairsL 0 q := by
    ext a
    rw [mem_pairsL, mem_pairsL, hdg]
  obtain ⟨i,hi⟩ := h5 m (g ∘ q) (fun i j hij => by rw [hdg]; exact hqs i j hij)
    (by rw [hpg]; exact hqf) (by rw [hpg]; exact hm)
  exact hi.trans_le (dist_le_pi_dist _ _ i)

#print axioms stability_labelled

end ContactProofs.PaperA
