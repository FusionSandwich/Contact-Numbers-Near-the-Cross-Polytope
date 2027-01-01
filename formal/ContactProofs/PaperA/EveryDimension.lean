/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Remaining
import ContactProofs.PaperA.AllDimensions

/-! # Recovery in every dimension

A set whose number of short pairs reaches the maximum has the contact graph of a maximizer. This
holds in every dimension with an explicit tolerance, and the set is close to such a maximizer. -/

open Classical Finset Filter Topology
noncomputable section
namespace ContactProofs.PaperA
open Tol

variable {d n f : ℕ} {δ C : ℝ}

/-- `X` is within `C` of a separated set with `f` contacts, point by point, and its short pairs
are exactly the contacts of that set. -/
def Follows (δ C : ℝ) (f : ℕ) (X : Finset (E d)) : Prop :=
  ∃ φ : E d → E d, Set.InjOn φ X ∧ (X.image φ).card = X.card ∧ Separated (X.image φ) ∧
    contacts (X.image φ) = f ∧ (∀ x ∈ X, dist x (φ x) ≤ C) ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (dist x y ^ 2 ≤ 1 + δ ↔ dist (φ x) (φ y) = 1)

/-- The contact graph of a separated set with `f` contacts and as many points is the graph of
short pairs of `X`. -/
def SameGraph (δ : ℝ) (f : ℕ) (X : Finset (E d)) : Prop :=
  shortPairs δ X = f ∧ ∃ φ : E d → E d, Set.InjOn φ X ∧ (X.image φ).card = X.card ∧
    Separated (X.image φ) ∧ contacts (X.image φ) = f ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (dist x y ^ 2 ≤ 1 + δ ↔ dist (φ x) (φ y) = 1)

/-- Passage from labelled sets to sets. -/
theorem of_labelled {X : Finset (E d)} (hn : X.card = n) (hX : Separated X) :
    ∃ p : Fin n → E d, SepL p ∧ shortPairs δ X = (pairsL δ p).card ∧
      ∀ q : Fin n → E d, SepL q → (pairsL 0 q).card = f → pairsL 0 q = pairsL δ p →
        ∃ φ : E d → E d, Set.InjOn φ X ∧ (X.image φ).card = X.card ∧ Separated (X.image φ) ∧
          contacts (X.image φ) = f ∧ (∀ x ∈ X, ∃ i, dist x (φ x) = dist (p i) (q i)) ∧
          ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (dist x y ^ 2 ≤ 1 + δ ↔ dist (φ x) (φ y) = 1) := by
  let e : Fin n ≃ X := (X.equivFinOfCardEq hn).symm
  let p : Fin n → E d := fun i => (e i).val
  have hpi : Function.Injective p := Subtype.val_injective.comp e.injective
  have hpX : univ.image p = X := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩,by simp [p]⟩
  have hp : SepL p := fun i j hij => hX (e i).property (e j).property (hpi.ne hij)
  have hcount : shortPairs δ X = (pairsL δ p).card := by
    rw [shortPairs, ← hpX, half_offDiag hpi (fun x y => dist x y ^ 2 ≤ 1 + δ)
      (fun x y => by rw [dist_comm])]
    rfl
  refine ⟨p,hp,hcount,fun q hq hqf heq => ?_⟩
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    obtain rfl : X = ∅ := card_eq_zero.mp hn
    refine ⟨id,by simp,by simp,by simp [Separated],?_,by simp,by simp⟩
    rw [← hqf]
    have : pairsL 0 q = ∅ := eq_empty_of_isEmpty _
    simp [this,contacts]
  have : Nonempty (Fin n) := ⟨⟨0,h0⟩⟩
  let φ : E d → E d := fun x => q (Function.invFun p x)
  have hφ : ∀ i, φ (p i) = q i := fun i => by
    simp only [φ]
    rw [Function.leftInverse_invFun hpi i]
  have hφX : X.image φ = univ.image q := by
    rw [← hpX, image_image]
    exact image_congr fun i _ => hφ i
  refine ⟨φ,?_,by
      rw [hφX,hn,card_image_of_injective _ hq.injective,card_univ,Fintype.card_fin],
    by rw [hφX]; exact (image_packing hq).2,by rw [hφX]; exact hq.contacts.trans hqf,?_,?_⟩
  · rw [← hpX]
    intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [hφ, hφ] at hxy
    rw [hq.injective hxy]
  · rw [← hpX]
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨i,by rw [hφ]⟩
  · rw [← hpX]
    intro x hx y hy hxy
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

/-- The explicit tolerance for `n` points in dimension `d`. -/
def tolerance (d n : ℕ) : ℝ := 1/(n*(basinBound d n+1))

theorem tolerance_pos (hn : 1 ≤ n) : 0 < tolerance d n := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  unfold tolerance; positivity

theorem tolerance_basin (hn : 1 ≤ n) (h0 : 0 ≤ δ) (hδ : δ ≤ tolerance d n) :
    n^2*δ^2*basinBound d n < 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hB : (0:ℝ) ≤ basinBound d n := Nat.cast_nonneg _
  have h1 : n*δ ≤ 1/((basinBound d n:ℝ)+1) := by
    calc n*δ ≤ n*(1/(n*(basinBound d n+1))) := mul_le_mul_of_nonneg_left hδ hn'.le
      _ = _ := by field_simp
  have h2 : (n*δ)^2 ≤ (1/((basinBound d n:ℝ)+1))^2 := pow_le_pow_left₀ (by positivity) h1 2
  calc n^2*δ^2*basinBound d n = (n*δ)^2*basinBound d n := by ring
    _ ≤ (1/((basinBound d n:ℝ)+1))^2*basinBound d n := mul_le_mul_of_nonneg_right h2 hB
    _ = basinBound d n/((basinBound d n:ℝ)+1)^2 := by rw [div_pow,one_pow]; ring
    _ < 1 := by rw [div_lt_one (by positivity)]; nlinarith

/-- Recovery of the graph, for every dimension and every number of points. -/
theorem same_graph (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : IsMaxContacts d n f) (h0 : 0 ≤ δ)
    (hδ : δ ≤ tolerance d n) {X : Finset (E d)} (hc : X.card = n) (hX : Separated X)
    (hf : f ≤ shortPairs δ X) : SameGraph δ f X := by
  obtain ⟨p,hp,hs,h⟩ := of_labelled (f := f) (δ := δ) hc hX
  obtain ⟨⟨h1,q,hq,hq2⟩,-⟩ := basin hn hd hm h0 (tolerance_basin hn h0 hδ) hp (hs ▸ hf)
  obtain ⟨φ,a,b,c,e,-,g⟩ := h q hq (by rw [hq2,h1]) hq2
  exact ⟨hs.trans h1,φ,a,b,c,e,g⟩

/-- Labelled closeness without any assumption of rigidity. -/
theorem close_labelled (hd : 1 ≤ d) (hm : IsMaxContacts d (n+1) f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ p : Fin (n+1) → E d, SepL p → f ≤ (pairsL δ p).card →
      ∃ q : Fin (n+1) → E d, SepL q ∧ (pairsL 0 q).card = f ∧ pairsL 0 q = pairsL δ p ∧
        ∀ i, dist (p i) (q i) ≤ ε := by
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  have hlim : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have htol : 0 < tolerance d (n+1) := tolerance_pos (by omega)
  by_contra! hbad
  choose δ h1 h2 p h3 h4 h5 using fun m : ℕ =>
    hbad (min (tolerance d (n+1)) (1 / ((m : ℝ) + 1))) (lt_min htol (by positivity))
  have h2b : ∀ m : ℕ, δ m ≤ 1 / ((m : ℝ) + 1) := fun m => (h2 m).trans (min_le_right _ _)
  have hle : ∀ m, δ m ≤ 3 := fun m => (h2b m).trans (by
    rw [div_le_iff₀ (by positivity)]
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith)
  have hconn (m) : ShortConn (δ m) (p m) :=
    (basin_graph (by omega) hd (max_labelled hm) (h1 m)
      (tolerance_basin (by omega) (h1 m) ((h2 m).trans (min_le_left _ _))) (h3 m) (h4 m)).1
  obtain ⟨q,hq,hqs,hqf,heq⟩ := compact_limit F hF (max_labelled hm) (squeeze_zero h1 h2b hlim) h3
    (fun m i => (hconn m).bounded (hle m) 0 i) h4
  have hev : ∀ᶠ m : ℕ in F, dist (fun i => p m i - p m 0) q < ε := by
    filter_upwards [hq (Metric.ball_mem_nhds q hε)] with m hm using hm
  obtain ⟨m,hm,hm'⟩ := (hev.and heq).exists
  have hdg (i j) : dist (q i + p m 0) (q j + p m 0) = dist (q i) (q j) := dist_add_right _ _ _
  have hpg : pairsL 0 (fun i => q i + p m 0) = pairsL 0 q := by
    ext a
    rw [mem_pairsL, mem_pairsL, hdg]
  obtain ⟨i,hi⟩ := h5 m (fun i => q i + p m 0) (fun i j hij => by rw [hdg]; exact hqs i j hij)
    (by rw [hpg]; exact hqf) (by rw [hpg]; exact hm'.symm)
  have h6 : dist (p m i) (q i + p m 0) = dist (p m i - p m 0) (q i) := by
    rw [dist_eq_norm,dist_eq_norm]; congr 1; abel
  rw [h6] at hi
  exact absurd (hi.trans ((dist_le_pi_dist _ _ i).trans_lt hm)) (lt_irrefl _)

/-- Closeness to a maximizer, for every dimension and every number of points. -/
theorem close_all (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : IsMaxContacts d n f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ X : Finset (E d), X.card = n → Separated X →
      f ≤ shortPairs δ X → Follows δ ε f X := by
  obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  obtain ⟨δ₀,h0,h⟩ := close_labelled hd hm hε
  refine ⟨δ₀,h0,fun δ h1 h2 X hc hX hf => ?_⟩
  obtain ⟨p,hp,hs,ht⟩ := of_labelled (f := f) (δ := δ) hc hX
  obtain ⟨q,hq,hqf,hq2,hqd⟩ := h δ h1 h2 p hp (hs ▸ hf)
  obtain ⟨φ,a,b,c,e,g,k⟩ := ht q hq hqf hq2
  exact ⟨φ,a,b,c,e,fun x hx => by obtain ⟨i,hi⟩ := g x hx; rw [hi]; exact hqd i,k⟩

/-- Recovery at `2d+k` points in every dimension `d ≥ 1` for `k = 1, 2, 3, 4`. -/
def EveryDimension : Prop := ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → k ≤ 4 →
  (∀ δ, 0 ≤ δ → δ ≤ tolerance d (2*d+k) → ∀ X : Finset (E d), X.card = 2*d+k → Separated X →
    allValue d k ≤ shortPairs δ X → SameGraph δ (allValue d k) X) ∧
  ∀ ε > 0, ∃ δ₀ > 0, ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ X : Finset (E d), X.card = 2*d+k → Separated X →
    allValue d k ≤ shortPairs δ X → Follows δ ε (allValue d k) X

theorem every_dimension : EveryDimension := fun d k hd hk hk4 =>
  ⟨fun _ h0 hδ _ hc hX hf =>
      same_graph (by omega) hd (all_dimensions d k hd hk hk4) h0 hδ hc hX hf,
    fun _ hε => close_all (by omega) hd (all_dimensions d k hd hk hk4) hε⟩

#print axioms every_dimension

/-! ### One formula for all dimensions in which every maximizer is known and rigid -/

theorem basinBound_mono {d d' n n' : ℕ} (hd : d ≤ d') (hn : n ≤ n') : basinBound d n ≤ basinBound d' n' := by
  have h1 : n*d+n.choose 2 ≤ n'*d'+n'.choose 2 :=
    Nat.add_le_add (Nat.mul_le_mul hn hd) (Nat.choose_le_choose 2 hn)
  have h2 : n^2*(4*d+2)^2 ≤ n'^2*(4*d'+2)^2 := by gcongr
  have h3 : 10*n^2 ≤ 10*n'^2 := by gcongr
  unfold basinBound rootBound
  set N := n*d+n.choose 2
  set N' := n'*d'+n'.choose 2
  set H := n^2*(4*d+2)^2
  set H' := n'^2*(4*d'+2)^2
  set b := 10*n^2
  set b' := 10*n'^2
  have h4 : 6+4*(H*b^4) ≤ 6+4*(H'*b'^4) := by gcongr
  have h5 : 6^(4*N+4) + H*b^4*(6+4*(H*b^4))^(4*N+4) ≤
      6^(4*N'+4) + H'*b'^4*(6+4*(H'*b'^4))^(4*N'+4) := by
    refine Nat.add_le_add (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.mul_le_mul (by gcongr) ((Nat.pow_le_pow_left h4 _).trans
        (Nat.pow_le_pow_right (by omega) (by omega))))
  refine Nat.mul_le_mul (Nat.factorial_le (Nat.pow_le_pow_right (by norm_num) h1)) ?_
  refine (Nat.pow_le_pow_left h5 _).trans (Nat.pow_le_pow_right ?_ (Nat.pow_le_pow_right (by norm_num) h1))
  have : 0 < 6^(4*N'+4) := by positivity
  omega

/-- The constant in the uniform tolerance. It does not depend on the dimension. -/
def uniformConstant : ℝ := 1/(10^38*(401*(basinBound 199 401+1)))

theorem uniformConstant_pos : 0 < uniformConstant := by unfold uniformConstant; positivity

theorem uniform_le_tolerance (hd : d ≤ 199) (hn : 1 ≤ n) (hn' : n ≤ 401)
    (h : δ ≤ uniformConstant/n^35) : δ ≤ tolerance d n := by
  have h0 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n:ℝ) ≤ 401 := by exact_mod_cast hn'
  have h2 : (basinBound d n:ℝ) ≤ basinBound 199 401 := by exact_mod_cast basinBound_mono hd hn'
  refine h.trans ((div_le_self uniformConstant_pos.le (one_le_pow₀ h0)).trans ?_)
  unfold uniformConstant tolerance
  refine one_div_le_one_div_of_le (by positivity) ?_
  calc (n:ℝ)*(basinBound d n+1) ≤ 401*(basinBound 199 401+1) := by gcongr
    _ ≤ 10^38*(401*(basinBound 199 401+1)) := le_mul_of_one_le_left (by positivity) (by norm_num)

theorem uniform_le_power (hn : 1 ≤ n) (h : δ ≤ uniformConstant/n^35) : δ ≤ 1/(10^38*n^35) := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  refine h.trans ?_
  rw [one_div,mul_inv,← div_eq_mul_inv]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  unfold uniformConstant
  rw [← one_div]
  refine one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) ?_)
  have : (0:ℝ) ≤ basinBound 199 401 := Nat.cast_nonneg _
  linarith

theorem Recovered.follows {X : Finset (E d)} (h : Recovered δ C X) (hf : shortPairs δ X = f) :
    Follows δ C f X := by
  obtain ⟨φ,a,b,-,c,e,g⟩ := h
  exact ⟨φ,a,card_image_of_injOn a,b,c.trans hf,e,g⟩

theorem Follows.mono {X : Finset (E d)} {C' : ℝ} (h : Follows δ C f X) (hC : C ≤ C') :
    Follows δ C' f X := by
  obtain ⟨φ,a,b,c,e,g,k⟩ := h
  exact ⟨φ,a,b,c,e,fun x hx => (g x hx).trans hC,k⟩

theorem follows_of_onset {X : Finset (E d)} (hd : 1 ≤ d) (h0 : 0 ≤ δ) (hc : X.card = n)
    (hX : Separated X) (hf : f ≤ shortPairs δ X) (hfd : f ≤ 4*d^2)
    (h : ∀ p : Fin n → E d, SepL p → f ≤ (pairsL δ p).card → ∃ q : Fin n → E d, SepL q ∧
      (pairsL 0 q).card = f ∧ pairsL 0 q = pairsL δ p ∧
      ‖(WithLp.toLp 2 (p - q) : Vel d n)‖ ≤ 20*Real.sqrt (d*f)*δ) :
    Follows δ (40*(d*Real.sqrt d)*δ) f X := by
  obtain ⟨p,hp,hs,ht⟩ := of_labelled (f := f) (δ := δ) hc hX
  obtain ⟨q,hq,hqf,hq2,hqd⟩ := h p hp (hs ▸ hf)
  obtain ⟨φ,a,b,c,e,g,k⟩ := ht q hq hqf hq2
  refine ⟨φ,a,b,c,e,fun x hx => ?_,k⟩
  obtain ⟨i,hi⟩ := g x hx
  have h1 : dist (p i) (q i) ≤ ‖(WithLp.toLp 2 (p - q) : Vel d n)‖ := by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (WithLp.toLp 2 (p - q) : Vel d n) i
  have h2 : Real.sqrt (d*f) ≤ 2*(d*Real.sqrt d) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    have h3 : (f:ℝ) ≤ 4*d^2 := by exact_mod_cast hfd
    calc (d:ℝ)*f ≤ d*(4*d^2) := by gcongr
      _ = (2*(d*Real.sqrt d))^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]; ring
  rw [hi]
  calc _ ≤ 20*Real.sqrt (d*f)*δ := h1.trans hqd
    _ ≤ 20*(2*(d*Real.sqrt d))*δ := by gcongr
    _ = _ := by ring

/-- One formula at `2d+2` points for every `d ≥ 5`. -/
theorem uniform_two (hd : 5 ≤ d) (h0 : 0 ≤ δ) (hδ : δ ≤ uniformConstant/(2*d+2 : ℕ)^35)
    {X : Finset (E d)} (hc : X.card = 2*d+2) (hX : Separated X) (hf : allValue d 2 ≤ shortPairs δ X) :
    Follows δ (20000*(d*Real.sqrt d)*δ) (allValue d 2) X := by
  have hv : allValue d 2 = twoMoreValue d :=
    (all_dimensions d 2 (by omega) (by omega) (by omega)).unique (second_value (by omega))
  rw [hv] at hf ⊢
  by_cases h : 200 ≤ d
  · have h1 := uniform_le_power (by omega) hδ
    have h2 : δ ≤ 1/(10^34*(2*d+2)^23) := by
      refine h1.trans (one_div_le_one_div_of_le (by positivity) ?_)
      push_cast
      have h3 : (1:ℝ) ≤ 2*d+2 := by linarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
      gcongr <;> norm_num
    obtain ⟨h3,-,-,-,h4,-⟩ := robust_two h h0 h2 hX hc hf
    exact h4.follows h3
  · refine (follows_of_onset (by omega) h0 hc hX hf ?_ fun p hp hp2 =>
      onset_two hd h0 (tolerance_basin (by omega) h0
        (uniform_le_tolerance (by omega) (by omega) (by omega) hδ)) hp hp2).mono (by gcongr; norm_num)
    unfold twoMoreValue; split_ifs <;> nlinarith

theorem uniform_three_value (hd : 8 ≤ d) : allValue d 3 = threeMoreValue d := by
  refine (all_dimensions d 3 (by omega) (by omega) (by omega)).unique ?_
  have h := three_all d (by omega)
  unfold Values.twoDPlusThreeValue at h
  rw [ite_eq_right (by omega)] at h
  have he : threeMoreValue d = if Values.OddSquare d then 2*d^2+d+3 else 2*d^2+d+1 := by
    unfold threeMoreValue; split_ifs <;> rfl
  rwa [he]

/-- One formula at `2d+3` points for `d = 5` and every `d ≥ 8`. -/
theorem uniform_three (hd : d = 5 ∨ 8 ≤ d) (h0 : 0 ≤ δ) (hδ : δ ≤ uniformConstant/(2*d+3 : ℕ)^35)
    {X : Finset (E d)} (hc : X.card = 2*d+3) (hX : Separated X) (hf : allValue d 3 ≤ shortPairs δ X) :
    Follows δ (20000*(d*Real.sqrt d)*δ) (allValue d 3) X := by
  have hm := all_dimensions d 3 (by omega) (by omega) (by omega)
  by_cases h : 200 ≤ d
  · have hv : allValue d 3 = threeMoreValue d := uniform_three_value (by omega)
    rw [hv] at hf ⊢
    have h2 : δ ≤ 1/(10^38*(2*d+3)^35) := by
      have h1 := uniform_le_power (by omega) hδ
      push_cast at h1; exact h1
    obtain ⟨h3,-,-,-,h4⟩ := poly_three h h0 h2 hX hc hf
    exact h4.follows h3
  · refine (follows_of_onset (by omega) h0 hc hX hf ?_ fun p hp hp2 =>
      onset_three hd hm h0 (tolerance_basin (by omega) h0
        (uniform_le_tolerance (by omega) (by omega) (by omega) hδ)) hp hp2).mono (by gcongr; norm_num)
    rcases hd with rfl | hd
    · decide
    · have hv : allValue d 3 = threeMoreValue d := uniform_three_value (by omega)
      rw [hv]; unfold threeMoreValue; split_ifs <;> nlinarith

#print axioms uniform_two
#print axioms uniform_three

end ContactProofs.PaperA
