/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Fragment
import ContactProofs.PaperA.ShortSplit

/-! # A large weak set, from the number of missing pairs alone -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Tol

variable {ι : Type*} [Fintype ι] {d : ℕ} {δ : ℝ} {p : ι → E d} {Y S T U V : Finset ι}

/-- The form exceeds the identity on a nonnegative vector supported on `U`. -/
def Large (δ : ℝ) (p : ι → E d) (U : Finset ι) : Prop :=
  ∃ u : ι → ℝ, (∀ i, 0 ≤ u i) ∧ (∀ i ∉ U, u i = 0) ∧
    (1 + 2*(Fintype.card ι)^2*δ) * nsq u < qform (far δ p) u

/-- The connected component of `Y` on which the form is large. -/
def HeavyIn (δ : ℝ) (p : ι → E d) (Y U : Finset ι) : Prop :=
  U ⊆ Y ∧ Frag.Linked (missing δ p univ) U ∧ Large δ p U ∧
    ∀ x ∈ U, ∀ y ∈ Y, (missing δ p univ).Adj x y → y ∈ U

theorem Large.ne {u : ι → ℝ} (h : (1 + 2*(Fintype.card ι)^2*δ) * nsq u < qform (far δ p) u) :
    u ≠ 0 := by
  rintro rfl
  simp [qform, nsq] at h

theorem heavy_axioms (h0 : 0 < δ) (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hn : 2 < Fintype.card ι) : Frag.Heavy (missing δ p univ) (HeavyIn δ p) where
  sub h := h.1
  linked h := h.2.1
  closed h hx hy ha := h.2.2.2 _ hx _ hy ha
  mono := by
    rintro S T U V ⟨_,hl,⟨u,hu0,huU,hu⟩,_⟩ ⟨_,_,⟨v,hv0,hvV,hv⟩,hc⟩ hUT
    by_contra hnot
    have hdis : ∀ x ∈ U, x ∉ V := by
      by_contra! hx
      obtain ⟨x,h1,h2,y,_,hy,ha⟩ := hl.2 V hx hnot
      exact h2 (hc y hy x (hUT h1) ha.symm)
    have h1 := second_small h0 hp hn hv0 hu0 (Large.ne hv) (Large.ne hu) (fun i => by
      by_cases hi : i ∈ U
      · rw [hvV i (hdis i hi), zero_mul]
      · rw [huU i hi, mul_zero]) (fun i j hi hj => by
      have a1 : i ∈ V := by by_contra hx; exact hi (hvV i hx)
      have a2 : j ∈ U := by by_contra hx; exact hj (huU j hx)
      exact far_zero (mem_univ i) (mem_univ j) fun ha => hdis j a2 (hc i a1 j (hUT a2) ha)) hv
    have h2 := nsq_nonneg u
    have h3 : (0:ℝ) ≤ Fintype.card ι * δ * nsq u := by positivity
    have h4 : (0:ℝ) ≤ (Fintype.card ι)^2 * δ * nsq u := by positivity
    nlinarith

theorem exists_heavy (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) (h : ¬ Weak δ p Y) :
    ∃ U, HeavyIn δ p Y U := by
  have hfar := far_nonneg (δ := δ) hp
  let c := 1 + 2*(Fintype.card ι:ℝ)^2*δ
  -- a smallest large set is linked
  have hY : Y ∈ Y.powerset.filter (Large δ p) := by
    unfold Weak Below at h
    push Not at h
    obtain ⟨u,hu,hbig⟩ := h
    refine mem_filter.mpr ⟨mem_powerset_self _,fun i => |u i|,fun i => abs_nonneg _,
      fun i hi => by simp [hu i hi],?_⟩
    rw [nsq_abs]
    exact hbig.trans_le (form_le_abs hfar u)
  obtain ⟨U,hU,hmin⟩ := exists_min_image _ card ⟨Y,hY⟩
  obtain ⟨hUY,u,hu0,huU,hu⟩ := mem_filter.mp hU
  replace hUY := mem_powerset.mp hUY
  have hlink : Frag.Linked (missing δ p univ) U := by
    constructor
    · by_contra hx
      rw [not_nonempty_iff_eq_empty] at hx
      exact Large.ne hu (funext fun i => huU i (by simp [hx]))
    intro R ⟨y0,hy0,hyR⟩ hUR
    obtain ⟨z0,hz0,hzR⟩ := not_subset.mp hUR
    by_contra! hx
    have hs := form_cut (A := far δ p) (fun i => i ∈ R) u fun i j hi hj hiR hjR => by
      have a1 : i ∈ U := by by_contra hx; exact hi (huU i hx)
      have a2 : j ∈ U := by by_contra hx; exact hj (huU j hx)
      have := far_zero (δ := δ) (p := p) (mem_univ i) (mem_univ j) fun ha =>
        hx j a2 hjR i a1 hiR ha.symm
      exact ⟨this,by rw [far_symm]; exact this⟩
    have ht := nsq_cut (fun i => i ∈ R) u
    have key : ∀ (P : ι → Prop) (z : ι), z ∈ U → ¬ P z →
        qform (far δ p) (cut P u) ≤ c * nsq (cut P u) := by
      intro P z hz hzP
      by_contra! hbig
      have h2 : U.filter P ∈ Y.powerset.filter (Large δ p) := by
        refine mem_filter.mpr ⟨mem_powerset.mpr ((filter_subset _ _).trans hUY),cut P u,?_,?_,hbig⟩
        · intro i; unfold cut; split
          · exact hu0 i
          · exact le_rfl
        · intro i hi
          unfold cut
          by_cases hP : P i
          · rw [if_pos hP]
            exact huU i fun hiU => hi (mem_filter.mpr ⟨hiU,hP⟩)
          · rw [if_neg hP]
      have h3 := hmin _ h2
      have h4 : (U.filter P).card < U.card := card_lt_card
        ⟨filter_subset _ _,fun h => hzP (mem_filter.mp (h hz)).2⟩
      omega
    have h1 := key (fun i => i ∈ R) z0 hz0 hzR
    have h2 := key (fun i => ¬ i ∈ R) y0 hy0 (not_not.mpr hyR)
    have h3 : c * nsq u < qform (far δ p) u := hu
    rw [ht, hs] at h3
    linarith
  -- a largest linked large set is closed
  have hU' : U ∈ Y.powerset.filter fun U => Frag.Linked (missing δ p univ) U ∧ Large δ p U :=
    mem_filter.mpr ⟨mem_powerset.mpr hUY,hlink,u,hu0,huU,hu⟩
  obtain ⟨V,hV,hmax⟩ := exists_max_image _ card ⟨U,hU'⟩
  obtain ⟨hVY,hVl,v,hv0,hvV,hv⟩ := mem_filter.mp hV
  replace hVY := mem_powerset.mp hVY
  refine ⟨V,hVY,hVl,⟨v,hv0,hvV,hv⟩,fun x hx y hy ha => ?_⟩
  by_contra hyV
  have h1 : insert y V ∈ Y.powerset.filter fun U => Frag.Linked (missing δ p univ) U ∧ Large δ p U := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy hVY),⟨⟨y,mem_insert_self _ _⟩,?_⟩,
      v,hv0,fun i hi => hvV i fun h => hi (mem_insert_of_mem h),hv⟩
    intro R ⟨a,ha1,ha2⟩ hR
    by_cases hVR : ∃ z ∈ V, z ∈ R
    · by_cases hsub : V ⊆ R
      · refine ⟨y,mem_insert_self _ _,fun hyR => hR (insert_subset hyR hsub),
          x,mem_insert_of_mem hx,hsub hx,ha.symm⟩
      · obtain ⟨b,hb1,hb2,e,he1,he2,he3⟩ := hVl.2 R hVR hsub
        exact ⟨b,mem_insert_of_mem hb1,hb2,e,mem_insert_of_mem he1,he2,he3⟩
    · push Not at hVR
      have hyR : y ∈ R := by
        rcases mem_insert.mp ha1 with rfl | h
        · exact ha2
        · exact absurd ha2 (hVR a h)
      exact ⟨x,mem_insert_of_mem hx,hVR x hx,y,mem_insert_self _ _,hyR,ha⟩
  have h2 := hmax _ h1
  rw [card_insert_of_notMem hyV] at h2
  omega

theorem twice_eq : Frag.twice (missing δ p univ) univ = e2 δ p univ := by
  unfold Frag.twice e2
  refine sum_congr rfl fun i _ => ?_
  congr 1
  ext j
  simp [Frag.mem_nbs, mem_nb, missing]

/-- With `e` missing pairs, some weak set omits at most `e/5+6` points. -/
theorem weak_large (h0 : 0 < δ) (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j))
    (hn : 2 < Fintype.card ι) :
    ∃ Y, Weak δ p Y ∧ 10*Fintype.card ι ≤ 10*Y.card + e2 δ p univ + 60 := by
  obtain ⟨Y,h1,h2⟩ := Frag.fragment (heavy_axioms h0 hp hn)
  rw [twice_eq] at h2
  refine ⟨Y,?_,h2⟩
  by_contra hx
  obtain ⟨U,hU⟩ := exists_heavy hp hx
  exact h1 U hU

#print axioms weak_large

end ContactProofs.PaperA.Tol
