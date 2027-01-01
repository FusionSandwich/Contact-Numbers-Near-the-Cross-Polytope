/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.RateLimits
import ContactProofs.PaperA.RateIsometry

/-! # Theorem `th:rates` -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n f : ℕ}

/-- The displacement exponent `α` works at `n` points in dimension `d`, where `f` is the maximum
number of contacts: for small `δ`, each separated set with at least `f` short pairs is within
`C δ^α` of a set with `f` contacts, whose contacts are exactly these pairs. -/
def Works (α : ℝ) (d n f : ℕ) : Prop :=
  ∃ δ₀ > 0, ∃ C : ℝ, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ X : Finset (E d), X.card = n → Separated X →
    f ≤ shortPairs δ X → ∃ φ : E d → E d, Set.InjOn φ X ∧ (X.image φ).card = n ∧
      Separated (X.image φ) ∧ contacts (X.image φ) = f ∧ (∀ x ∈ X, dist x (φ x) ≤ C * δ ^ α) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (dist x y ^ 2 ≤ 1 + δ ↔ dist (φ x) (φ y) = 1)

/-- The same for labelled sets. -/
def WorksL (α : ℝ) (d n f : ℕ) : Prop :=
  ∃ δ₀ > 0, ∃ C : ℝ, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ p : Fin n → E d, SepL p →
    f ≤ (pairsL δ p).card → ∃ q : Fin n → E d, SepL q ∧ (pairsL 0 q).card = f ∧
      pairsL δ p = pairsL 0 q ∧ ∀ i, dist (p i) (q i) ≤ C * δ ^ α

theorem shortPairs_labelled {δ : ℝ} {p : Fin n → E d} (hp : Function.Injective p) :
    shortPairs δ (univ.image p) = (pairsL δ p).card := by
  rw [shortPairs, half_offDiag hp (fun x y => dist x y ^ 2 ≤ 1 + δ) (fun x y => by rw [dist_comm])]
  rfl

theorem image_cardL {p : Fin n → E d} (hp : SepL p) : (univ.image p).card = n := by
  rw [card_image_of_injective _ hp.injective, card_univ, Fintype.card_fin]

theorem exists_label {X : Finset (E d)} (hn : X.card = n) (hX : Separated X) :
    ∃ p : Fin n → E d, SepL p ∧ univ.image p = X := by
  let e : Fin n ≃ X := (X.equivFinOfCardEq hn).symm
  have hpi : Function.Injective fun i => (e i).val := Subtype.val_injective.comp e.injective
  refine ⟨fun i => (e i).val,fun i j hij => hX (e i).property (e j).property (hpi.ne hij),?_⟩
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i,rfl⟩
    exact (e i).property
  · intro hx
    exact ⟨e.symm ⟨x,hx⟩,by simp⟩

theorem works_iff {α : ℝ} : Works α d n f ↔ WorksL α d n f := by
  constructor
  · rintro ⟨δ₀,h0,C,h⟩
    refine ⟨δ₀,h0,C,fun δ h1 h2 p hp hf => ?_⟩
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
  · rintro ⟨δ₀,h0,C,h⟩
    refine ⟨δ₀,h0,C,fun δ h1 h2 X hn hX hf => ?_⟩
    obtain ⟨p,hp,rfl⟩ := exists_label hn hX
    have hpi := hp.injective
    rw [shortPairs_labelled hpi] at hf
    obtain ⟨q,hq,hqf,heq,hd⟩ := h δ h1 h2 p hp hf
    let φ : E d → E d := fun x => if hx : ∃ i, p i = x then q hx.choose else 0
    have hφ : ∀ i, φ (p i) = q i := fun i => by
      have hx : ∃ j, p j = p i := ⟨i,rfl⟩
      simp only [φ, dif_pos hx]
      rw [hpi hx.choose_spec]
    have hφX : (univ.image p).image φ = univ.image q := by
      rw [image_image]
      exact image_congr fun i _ => hφ i
    refine ⟨φ,?_,by rw [hφX]; exact image_cardL hq,by rw [hφX]; exact (image_packing hq).2,
      by rw [hφX]; exact hq.contacts.trans hqf,?_,?_⟩
    · intro x hx y hy hxy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      rw [hφ, hφ] at hxy
      rw [hq.injective hxy]
    · intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      rw [hφ]
      exact hd i
    · intro x hx y hy hxy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      rw [hφ, hφ]
      have hij : i ≠ j := fun he => hxy (congrArg p he)
      have key : ∀ a b : Fin n, a < b →
          (dist (p a) (p b) ^ 2 ≤ 1 + δ ↔ dist (q a) (q b) = 1) := by
        intro a b hab
        rw [← hq.contact hab.ne]
        have h1 : (a,b) ∈ pairsL δ p ↔ (a,b) ∈ pairsL 0 q := by rw [heq]
        rw [mem_pairsL, mem_pairsL] at h1
        simpa [hab] using h1
      rcases lt_or_gt_of_ne hij with h1 | h1
      · exact key i j h1
      · rw [dist_comm (p i), dist_comm (q i)]
        exact key j i h1

/-- Second-order rigidity of a set. -/
def SecondRigid (X : Finset (E d)) : Prop :=
  ∀ u w : E d → E d, Motion X u → (∀ x ∈ X, ∀ y ∈ X, dist x y = 1 →
    ‖u x - u y‖^2 + 2 * ⟪x - y, w x - w y⟫ = 0) → Trivial X u

theorem Rigid.second {X : Finset (E d)} (h : Rigid X) : SecondRigid X := fun u _ hu _ => h u hu

theorem extend_label {p : Fin n → E d} (hp : Function.Injective p) (w : Fin n → E d) :
    ∃ v : E d → E d, ∀ i, v (p i) = w i :=
  ⟨Function.extend p w 0,fun i => hp.extend_apply _ _ i⟩

theorem trivial_iff {p : Fin n → E d} {v : E d → E d} :
    Trivial (univ.image p) v ↔ TrivialL p (v ∘ p) := by
  constructor
  · rintro ⟨b,W,h1,h2⟩
    exact ⟨b,W,h1,fun i => h2 _ (mem_image_of_mem _ (mem_univ i))⟩
  · rintro ⟨b,W,h1,h2⟩
    refine ⟨b,W,h1,fun x hx => ?_⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact h2 i

theorem rigid_iff {p : Fin n → E d} (hp : Function.Injective p) :
    Rigid (univ.image p) ↔ RigidL p := by
  refine ⟨rigidL_of_rigid hp,fun h v hv => trivial_iff.mpr ?_⟩
  exact h _ fun i j hij => hv _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j)) hij

theorem second_iff {p : Fin n → E d} (hp : Function.Injective p) :
    SecondRigid (univ.image p) ↔ SecondRigidL p := by
  have hm : ∀ i, p i ∈ univ.image p := fun i => mem_image_of_mem _ (mem_univ i)
  constructor
  · intro h u w h1 h2
    obtain ⟨u',hu⟩ := extend_label hp u
    obtain ⟨w',hw⟩ := extend_label hp w
    have h3 := trivial_iff.mp (h u' w' (by
      intro x hx y hy hxy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      rw [hu, hu]; exact h1 i j hxy) (by
      intro x hx y hy hxy
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      rw [hu, hu, hw, hw]; exact h2 i j hxy))
    rwa [show u' ∘ p = u from funext hu] at h3
  · intro h u w h1 h2
    exact trivial_iff.mpr (h _ (w ∘ p) (fun i j hij => h1 _ (hm i) _ (hm j) hij)
      fun i j hij => h2 _ (hm i) _ (hm j) hij)

/-- Near `p`, every set with `f` contacts is congruent to `p`. -/
def IsolatedL (f : ℕ) (p : Fin n → E d) : Prop :=
  ∀ (F : Ultrafilter ℕ) (q : ℕ → Fin n → E d), Tendsto q F (𝓝 p) →
    (∀ᶠ m : ℕ in F, SepL (q m) ∧ (pairsL 0 (q m)).card = f) →
    ∀ᶠ m : ℕ in F, ∃ g : E d ≃ᵢ E d, q m = g ∘ p

theorem tendsto_dist (F : Ultrafilter ℕ) {q : ℕ → Fin n → E d} {p : Fin n → E d}
    (h : Tendsto q F (𝓝 p)) (i j : Fin n) :
    Tendsto (fun m => dist (q m i) (q m j)) F (𝓝 (dist (p i) (p j))) :=
  (tendsto_pi_nhds.mp h i).dist (tendsto_pi_nhds.mp h j)

theorem same_contacts (F : Ultrafilter ℕ) {q : ℕ → Fin n → E d} {p : Fin n → E d}
    (h : Tendsto q F (𝓝 p)) (hq : ∀ᶠ m : ℕ in F, (pairsL 0 (q m)).card = f)
    (hf : (pairsL 0 p).card = f) : ∀ᶠ m : ℕ in F, pairsL 0 (q m) = pairsL 0 p := by
  have h1 : ∀ᶠ m : ℕ in F, ∀ a, a ∈ pairsL 0 (q m) → a ∈ pairsL 0 p := by
    refine eventually_all.mpr fun a => ?_
    by_cases ha : a ∈ pairsL 0 p
    · exact Eventually.of_forall fun _ _ => ha
    by_cases hl : a.1 < a.2
    swap
    · exact Eventually.of_forall fun m hm => absurd (mem_pairsL.mp hm).1 hl
    have h1 : 1 + 0 < dist (p a.1) (p a.2) ^ 2 := by
      by_contra! h
      exact ha (mem_pairsL.mpr ⟨hl,h⟩)
    filter_upwards [((tendsto_dist F h a.1 a.2).pow 2).eventually_const_lt h1] with m hm hmem
    exact absurd (mem_pairsL.mp hmem).2 (not_le.mpr hm)
  filter_upwards [h1,hq] with m hm hm'
  exact eq_of_subset_of_card_le hm (by rw [hm', hf])

theorem isolated_of_second {p : Fin (n+1) → E d} (hp : SepL p) (hf : (pairsL 0 p).card = f)
    (h : SecondRigidL p) : IsolatedL f p := by
  intro F q hq hqs
  by_contra hbad
  have hbad' : ∀ᶠ m : ℕ in F, ¬ ∃ g : E d ≃ᵢ E d, q m = g ∘ p := Ultrafilter.eventually_not.mpr hbad
  have hsame := same_contacts F hq (hqs.mono fun m h => h.2) hf
  obtain ⟨t,w,z,ht,ht0,hw,he,hz⟩ := slow_direction F (ε := fun _ => 0) (c := fun _ => 0)
    (p := q) (q := p) (by simpa using hq) (by
      filter_upwards [hbad'] with m hm
      by_contra! hx
      refine hm (isometry_of_dist fun i j => ?_)
      refine eq_of_abs_sub_le_all (fun η hη => ?_)
      obtain ⟨g,hg⟩ := hx (η/2) (by positivity)
      have h1 : dist (p i) (p j) = dist (g (p i)) (g (p j)) := (g.isometry.dist_eq _ _).symm
      have h2 : dist (q m i) (g (p i)) ≤ dist (q m) (g ∘ p) := dist_le_pi_dist (q m) (g ∘ p) i
      have h3 : dist (q m j) (g (p j)) ≤ dist (q m) (g ∘ p) := dist_le_pi_dist (q m) (g ∘ p) j
      have h4 := dist_dist_dist_le (q m i) (q m j) (g (p i)) (g (p j))
      rw [h1, ← Real.dist_eq]
      linarith) (by
      filter_upwards [hbad'] with m hm g
      exact dist_pos.mpr fun h => hm ⟨g,h⟩)
  obtain ⟨h1,y,h2⟩ := direction_flex F ht hw (pairsL 0 p) (fun a ha => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hsame,hqs,ht0,he] with m h2 h2' h3 h4
    have hlt := (mem_pairsL.mp ha).1
    have h5 := h4 a.1 a.2
    have h6 : ‖p a.1 - p a.2‖ = 1 := by
      rw [← dist_eq_norm]; exact (hp.contact hlt.ne).mp (mem_pairsL.mp ha).2
    have h7 : dist (q m a.1) (q m a.2) = 1 :=
      (h2'.1.contact hlt.ne).mp (mem_pairsL.mp (h2.symm ▸ ha)).2
    rw [h6, h7] at h5
    have h8 : 2 * ⟪p a.1 - p a.2, w m a.1 - w m a.2⟫ + t m * ‖w m a.1 - w m a.2‖^2 = 0 := by
      have : t m * (2 * ⟪p a.1 - p a.2, w m a.1 - w m a.2⟫ + t m * ‖w m a.1 - w m a.2‖^2) = 0 := by
        linarith
      exact (mul_eq_zero.mp this).resolve_left h3.1.ne'
    rw [← smul_sub, inner_smul_right]
    have := h3.1.ne'
    field_simp
    linarith) (ht0.mono fun m h => h.1)
  exact hz (contact_all hp h1 h2 h)

/-- Finitely many maximizers up to congruence. -/
def FinitelyMany (d n f : ℕ) : Prop :=
  ∃ S : Finset (Finset (E d)), ∀ X : Finset (E d), X.card = n → Separated X → contacts X = f →
    ∃ Y ∈ S, Congruent Y X

theorem isolated_of_finite {p : Fin (n+1) → E d} (h : FinitelyMany d (n+1) f) : IsolatedL f p := by
  intro F q hq hqs
  obtain ⟨S,hS⟩ := h
  let D : Set (Fin (n+1) → Fin (n+1) → ℝ) :=
    ⋃ Y ∈ S, Set.range fun r : Fin (n+1) → Y => fun i j => dist (r i).val (r j).val
  have hD : D.Finite := S.finite_toSet.biUnion fun Y _ => Set.finite_range _
  have h1 : Tendsto (fun m i j => dist (q m i) (q m j)) F (𝓝 fun i j => dist (p i) (p j)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => tendsto_dist F hq i j
  have h2 : (D \ {fun i j => dist (p i) (p j)})ᶜ ∈ 𝓝 fun i j => dist (p i) (p j) :=
    (hD.subset Set.diff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [h1 h2,hqs] with m h3 h4
  have h5 : (fun i j => dist (q m i) (q m j)) ∈ D := by
    obtain ⟨Y,hY,g,hg⟩ := hS (univ.image (q m)) (image_cardL h4.1) (image_packing h4.1).2
      (h4.1.contacts.trans h4.2)
    have h6 : ∀ i, ∃ y ∈ Y, g y = q m i := fun i => by
      have : q m i ∈ Y.image g := by rw [hg]; exact mem_image_of_mem _ (mem_univ i)
      exact mem_image.mp this
    choose r hr1 hr2 using h6
    refine Set.mem_biUnion hY ⟨fun i => ⟨r i,hr1 i⟩,?_⟩
    ext i j
    rw [← hr2, ← hr2, g.isometry.dist_eq]
  have h6 : (fun i j => dist (q m i) (q m j)) = fun i j => dist (p i) (p j) := by
    by_contra hx
    exact h3 ⟨h5,hx⟩
  exact isometry_of_dist fun i j => congrFun (congrFun h6 i) j

/-- The displacement estimate with exponent `α` in a neighbourhood of one labelled set. -/
def NearL (α : ℝ) (f : ℕ) (p : Fin n → E d) : Prop :=
  ∃ δ₀ > 0, ∃ ρ > 0, ∃ C : ℝ, ∀ δ, 0 < δ → δ ≤ δ₀ → ∀ r : Fin n → E d, SepL r → dist r p < ρ →
    f ≤ (pairsL δ r).card → ∃ q : Fin n → E d, SepL q ∧ (pairsL 0 q).card = f ∧
      pairsL δ r = pairsL 0 q ∧ ∀ i, dist (r i) (q i) ≤ C * δ ^ α

theorem WorksL.near {α : ℝ} (h : WorksL α d n f) (p : Fin n → E d) : NearL α f p := by
  obtain ⟨δ₀,h0,C,h⟩ := h
  exact ⟨δ₀,h0,1,one_pos,C,fun δ h1 h2 r h3 _ => h δ h1 h2 r h3⟩

/-- A path of separated sets that leaves an isolated maximizer in a nontrivial direction, while
the contacts change by `O(t^k)`, excludes every exponent above `1/k`. -/
theorem path_slow_near {p u : Fin (n+1) → E d} (hp : SepL p) (hf : (pairsL 0 p).card = f)
    (hi : IsolatedL f p) (hu : ¬ TrivialL p u) {r : ℝ → Fin (n+1) → E d} (hr0 : r 0 = p)
    (hr : HasDerivAt r u 0) {k : ℕ} (hk : 0 < k) {K : ℝ} (hK : 0 < K)
    (hc : ∀ a ∈ pairsL 0 p, ∀ᶠ t in 𝓝[>] (0:ℝ),
      1 ≤ dist (r t a.1) (r t a.2) ^ 2 ∧ dist (r t a.1) (r t a.2) ^ 2 ≤ 1 + K * t^k)
    {α : ℝ} (hα : 1 < k * α) : ¬ NearL α f p := by
  rintro ⟨δ₀,hδ₀,ρ,hρ,C,h⟩
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  let t : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have htp : ∀ m, 0 < t m := fun m => by positivity
  have ht0 : Tendsto t F (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hF
  have ht : Tendsto t F (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ht0,Eventually.of_forall htp⟩
  have hrc : Tendsto (fun m => r (t m)) F (𝓝 p) := by
    have := hr.continuousAt.tendsto
    rw [hr0] at this
    exact this.comp ht0
  let δ : ℕ → ℝ := fun m => K * (t m)^k
  have hδp : ∀ m, 0 < δ m := fun m => mul_pos hK (pow_pos (htp m) k)
  have hδ0 : Tendsto δ F (𝓝 0) := by
    have := (ht0.pow k).const_mul K
    rwa [zero_pow hk.ne', mul_zero] at this
  -- the path is separated and has enough short pairs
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
        SepL q ∧ (pairsL 0 q).card = f ∧ ∀ i, dist (r (t m) i) (q i) ≤ C * (δ m)^α := by
    intro m
    by_cases hm : ((SepL (r (t m)) ∧ f ≤ (pairsL (δ m) (r (t m))).card) ∧ δ m ≤ δ₀) ∧ dist (r (t m)) p < ρ
    · obtain ⟨q,h1,h2,_,h3⟩ := h (δ m) (hδp m) hm.1.2 (r (t m)) hm.1.1.1 hm.2 hm.1.1.2
      exact ⟨q,fun _ => ⟨h1,h2,h3⟩⟩
    · exact ⟨p,fun h => absurd h hm⟩
  choose q hq using hex
  have hqe : ∀ᶠ m : ℕ in F, SepL (q m) ∧ (pairsL 0 (q m)).card = f ∧
      ∀ i, dist (r (t m) i) (q m i) ≤ C * (δ m)^α := by
    filter_upwards [hgood,hδ0.eventually_le_const hδ₀,(tendsto_iff_dist_tendsto_zero.mp hrc).eventually_lt_const hρ]
      with m h1 h2 h3
    exact hq m ⟨⟨h1,h2⟩,h3⟩
  -- the error is small compared with t
  have hsmall : Tendsto (fun m => (t m)⁻¹ * (C * (δ m)^α)) F (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ => s ^ (k*α-1)) (𝓝 0) (𝓝 0) := by
      have h2 := (Real.continuousAt_rpow_const (0:ℝ) (k*α-1) (Or.inr (by linarith))).tendsto
      rwa [Real.zero_rpow (by linarith)] at h2
    have h2 := (h1.comp ht0).const_mul (C * K^α)
    rw [mul_zero] at h2
    refine h2.congr fun m => ?_
    have h3 := htp m
    simp only [Function.comp_apply, δ]
    rw [Real.mul_rpow hK.le (pow_nonneg h3.le k), ← Real.rpow_natCast, ← Real.rpow_mul h3.le,
      Real.rpow_sub_one h3.ne']
    ring
  have hdiff : ∀ i, Tendsto (fun m => (t m)⁻¹ • (q m i - r (t m) i)) F (𝓝 0) := by
    intro i
    refine squeeze_zero_norm' ?_ hsmall
    filter_upwards [hqe] with m hm
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (htp m), ← dist_eq_norm, dist_comm]
    exact mul_le_mul_of_nonneg_left (hm.2.2 i) (inv_nonneg.mpr (htp m).le)
  have hqp : Tendsto q F (𝓝 p) := by
    rw [tendsto_pi_nhds]
    intro i
    have h1 := (ht0.smul (hdiff i)).add (tendsto_pi_nhds.mp hrc i)
    rw [zero_smul, zero_add] at h1
    refine h1.congr fun m => ?_
    rw [smul_inv_smul₀ (htp m).ne']; abel
  have hiso := hi F q hqp (hqe.mono fun m h => ⟨h.1,h.2.1⟩)
  have hg : ∀ m, ∃ g : E d ≃ᵢ E d, (∃ g : E d ≃ᵢ E d, q m = g ∘ p) → q m = g ∘ p := by
    intro m
    by_cases hm : ∃ g : E d ≃ᵢ E d, q m = g ∘ p
    · obtain ⟨g,hg⟩ := hm
      exact ⟨g,fun _ => hg⟩
    · exact ⟨IsometryEquiv.refl _,fun h => absurd h hm⟩
  choose g hg using hg
  refine hu (trivial_of_isometries F (Eventually.of_forall htp) ht0 g fun i => ?_)
  have h1 : Tendsto (fun m => (t m)⁻¹ • (r (t m) i - p i)) F (𝓝 (u i)) := by
    have h2 := hasDerivAt_iff_tendsto_slope.mp ((hasDerivAt_pi.mp hr) i)
    have h3 := h2.comp (tendsto_nhdsWithin_iff.mpr ⟨ht0,Eventually.of_forall fun m => (htp m).ne'⟩)
    refine h3.congr fun m => ?_
    simp only [Function.comp_apply, slope, vsub_eq_sub, sub_zero, hr0]
  have h2 := h1.add (hdiff i)
  rw [add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hiso] with m hm
  have h3 : g m (p i) = q m i := (congrFun (hg m hm) i).symm
  rw [h3, ← smul_add]
  congr 1; abel

theorem path_slow {p u : Fin (n+1) → E d} (hp : SepL p) (hf : (pairsL 0 p).card = f)
    (hi : IsolatedL f p) (hu : ¬ TrivialL p u) {r : ℝ → Fin (n+1) → E d} (hr0 : r 0 = p)
    (hr : HasDerivAt r u 0) {k : ℕ} (hk : 0 < k) {K : ℝ} (hK : 0 < K)
    (hc : ∀ a ∈ pairsL 0 p, ∀ᶠ t in 𝓝[>] (0:ℝ),
      1 ≤ dist (r t a.1) (r t a.2) ^ 2 ∧ dist (r t a.1) (r t a.2) ^ 2 ≤ 1 + K * t^k)
    {α : ℝ} (hα : 1 < k * α) : ¬ WorksL α d (n+1) f :=
  fun h => path_slow_near hp hf hi hu hr0 hr hk hK hc hα (h.near p)

#print axioms works_iff
#print axioms isolated_of_second
#print axioms isolated_of_finite
#print axioms path_slow

end ContactProofs.PaperA
