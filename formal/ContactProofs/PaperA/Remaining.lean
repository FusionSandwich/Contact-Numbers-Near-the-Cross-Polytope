/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Conditioning
import ContactProofs.PaperA.Basin
import ContactProofs.PaperA.RobustOne
import ContactProofs.PaperA.RobustTwo
import ContactProofs.PaperA.PolyThree
import ContactProofs.PaperA.FiveList
import ContactProofs.PaperA.TripleClassification

/-! # Statements in the form used in the text

Theorem `th:basin` for the maximum `f_d(n)`, the explicit linear estimate at `2d+2` and `2d+3`
points, the recovery of a contact graph from inexact centres, and Theorem `th:introrobust`. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA
open Tol

variable {d n f : ℕ}

/-! ### Theorem `th:basin` -/

theorem max_labelled (h : IsMaxContacts d n f) (p : Fin n → E d) (hp : SepL p) :
    (pairsL 0 p).card ≤ f := by
  rw [← hp.contacts]
  exact h.2 ⟨univ.image p,by rw [card_image_of_injective _ hp.injective,card_univ,Fintype.card_fin],
    (image_packing hp).2,rfl⟩

/-- Theorem `th:basin`. -/
theorem basin (hn : 1 ≤ n) (hd : 1 ≤ d) (hm : IsMaxContacts d n f) {δ : ℝ} (h0 : 0 ≤ δ)
    (hδ : n^2*δ^2*basinBound d n < 1) {p : Fin n → E d} (hp : SepL p) (hc : f ≤ (pairsL δ p).card) :
    ((pairsL δ p).card = f ∧ ∃ q : Fin n → E d, SepL q ∧ pairsL 0 q = pairsL δ p) ∧
    ∀ a R e : ℝ, 0 < a → 0 < R → 0 < e →
      (∀ q : Fin n → E d, SepL q → (pairsL 0 q).card = f → ∀ z ∈ aligned q, ‖z‖ ≤ R →
        a*‖z‖^e ≤ ‖residual q z‖) → f*δ^2 < a^2*(R^e)^2 →
      ∃ q : Fin n → E d, SepL q ∧ pairsL 0 q = pairsL δ p ∧
        ‖(WithLp.toLp 2 (p - q) : Vel d n)‖ ≤ (Real.sqrt f*δ/a)^(1/e) := by
  have h := max_labelled hm
  refine ⟨(basin_graph hn hd h h0 hδ hp hc).2,fun a R e ha hR he hloc h2 => ?_⟩
  exact basin_distance hn hd h ha hR he hloc h0 hδ h2 hp hc

/-! ### The explicit linear estimate -/

theorem basinBound_large (hd : 1 ≤ d) (hn : 2 ≤ n) : 320000*d^2*n*n^2 ≤ n^2*basinBound d n := by
  have h1 : n^2*(4*d+2)^2*(10*n^2)^4 ≤ basinBound d n := by
    unfold basinBound rootBound
    set N := n*d+n.choose 2
    set H := n^2*(4*d+2)^2
    set b := 10*n^2
    set M := 6+4*(H*b^4)
    have h2 : H*b^4 ≤ 6^(4*N+4) + H*b^4*M^(4*N+4) :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))).trans (Nat.le_add_left _ _)
    refine h2.trans ((Nat.le_self_pow (pow_ne_zero N (show 5 ≠ 0 by norm_num)) _).trans ?_)
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  have h3 : 320000*d^2*n ≤ n^2*(4*d+2)^2*(10*n^2)^4 := by
    have h4 : n ≤ n^9 := Nat.le_self_pow (by norm_num) n
    calc 320000*d^2*n ≤ 160000*d^2*(n*n^9) := by nlinarith [Nat.mul_le_mul_left (160000*d^2) (Nat.mul_le_mul hn h4)]
      _ ≤ n^2*(4*d+2)^2*(10*n^2)^4 := by nlinarith [Nat.zero_le (n^10*d), Nat.zero_le (n^10)]
  calc 320000*d^2*n*n^2 = n^2*(320000*d^2*n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (h3.trans h1)

/-- The value `β = 1/(10√d)` works for every maximizer in Theorem `th:conditioning`. -/
theorem Quantitative.beta {X : Finset (E d)} (hd : 5 ≤ d) (h : Quantitative X) :
    AllConditioned X (1/(10*Real.sqrt d)) := by
  have hs : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d))
  have key (h : AllConditioned X (1/4)) : AllConditioned X (1/(10*Real.sqrt d)) :=
    fun n p hp hX z hz => (mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) (by linarith)) (norm_nonneg _)).trans (h n p hp hX z hz)
  rcases h.2 with ⟨_,_,_,h⟩ | ⟨_,_,_,_,h,_⟩ | ⟨_,_,h⟩
  · exact key h
  · exact h
  · exact key h

/-- If all maximizers are rigid and have singular values at least `1/(10√d)`, the short pairs
determine a maximizer at distance at most `20 √(d f) δ`. -/
theorem explicit_onset (hn : 2 ≤ n) (hd : 1 ≤ d) (hm : IsMaxContacts d n f)
    (hr : ∀ X : Finset (E d), X.card = n → Separated X → contacts X = f →
      Rigid X ∧ AllConditioned X (1/(10*Real.sqrt d))) {δ : ℝ} (h0 : 0 ≤ δ)
    (hδ : n^2*δ^2*basinBound d n < 1) {p : Fin n → E d} (hp : SepL p) (hc : f ≤ (pairsL δ p).card) :
    ∃ q : Fin n → E d, SepL q ∧ (pairsL 0 q).card = f ∧ pairsL 0 q = pairsL δ p ∧
      ‖(WithLp.toLp 2 (p - q) : Vel d n)‖ ≤ 20*Real.sqrt (d*f)*δ := by
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd0
  have hsn : 0 < Real.sqrt (2*n) := Real.sqrt_pos.mpr (by positivity)
  set β : ℝ := 1/(10*Real.sqrt d) with hβ
  have hβ0 : 0 < β := by positivity
  obtain ⟨⟨h1,-⟩,h2⟩ := basin (by omega) hd hm h0 hδ hp hc
  have hf : (f:ℝ) ≤ n^2 := by rw [← h1]; exact pairs_le p
  obtain ⟨q,hq,hq2,hq3⟩ := h2 (β/2) (β/(2*Real.sqrt (2*n))) 1 (by positivity) (by positivity)
    one_pos (fun q hq hqf z hz hz2 => by
      obtain ⟨h3,h4⟩ := hr (univ.image q)
        (by rw [card_image_of_injective _ hq.injective,card_univ,Fintype.card_fin])
        (image_packing hq).2 (hq.contacts.trans hqf)
      have := local_bound_linear hq (by omega) (flexes_bot hq (rigidL_of_rigid hq.injective h3))
        (h4 n q hq.injective rfl) hz hz2
      rw [Real.rpow_one]; linarith) (by
      have e1 : Real.sqrt d^2 = d := Real.sq_sqrt hd0.le
      have e2 : Real.sqrt (2*n)^2 = 2*n := Real.sq_sqrt (by positivity)
      have e3 : (β/2)^2*((β/(2*Real.sqrt (2*n)))^(1:ℝ))^2 = 1/(320000*d^2*n) := by
        rw [Real.rpow_one]
        have : (β/2)^2*(β/(2*Real.sqrt (2*n)))^2 =
            1/(10^4*(Real.sqrt d^2)^2*16*Real.sqrt (2*n)^2) := by
          rw [hβ]; field_simp; norm_num
        rw [this,e1,e2]; congr 1; ring
      rw [e3,lt_div_iff₀ (by positivity)]
      have h5 : (320000*(d:ℝ)^2*n*n^2) ≤ n^2*basinBound d n := by
        exact_mod_cast basinBound_large hd hn
      calc (f:ℝ)*δ^2*(320000*d^2*n) ≤ n^2*δ^2*(320000*d^2*n) := by gcongr
        _ = δ^2*(320000*(d:ℝ)^2*n*n^2) := by ring
        _ ≤ δ^2*(n^2*basinBound d n) := by gcongr
        _ < 1 := by linarith)
  refine ⟨q,hq,by rw [hq2,h1],hq2,hq3.trans (le_of_eq ?_)⟩
  rw [one_div_one,Real.rpow_one,Real.sqrt_mul hd0.le,hβ]
  field_simp
  ring

/-- The explicit onset at `2d+2` points in every dimension `d ≥ 5`. -/
theorem onset_two (hd : 5 ≤ d) {δ : ℝ} (h0 : 0 ≤ δ)
    (hδ : ((2*d+2 : ℕ):ℝ)^2*δ^2*basinBound d (2*d+2) < 1) {p : Fin (2*d+2) → E d} (hp : SepL p)
    (hc : twoMoreValue d ≤ (pairsL δ p).card) :
    ∃ q : Fin (2*d+2) → E d, SepL q ∧ (pairsL 0 q).card = twoMoreValue d ∧ pairsL 0 q = pairsL δ p ∧
      ‖(WithLp.toLp 2 (p - q) : Vel d (2*d+2))‖ ≤ 20*Real.sqrt (d*twoMoreValue d)*δ :=
  explicit_onset (by omega) (by omega) (second_value (by omega)) (fun X h1 h2 h3 => by
    have hX : MaximizesTwo X := (maximizesTwo_iff hd).mpr ⟨h1,h2,h3⟩
    exact ⟨two_rigid d hd X hX,(conditioning.1 d hd X hX).beta hd⟩) h0 hδ hp hc

/-- The explicit onset at `2d+3` points in dimension five and every dimension `d ≥ 8`. -/
theorem onset_three (hd : d = 5 ∨ 8 ≤ d) (hm : IsMaxContacts d (2*d+3) f) {δ : ℝ} (h0 : 0 ≤ δ)
    (hδ : ((2*d+3 : ℕ):ℝ)^2*δ^2*basinBound d (2*d+3) < 1) {p : Fin (2*d+3) → E d} (hp : SepL p)
    (hc : f ≤ (pairsL δ p).card) :
    ∃ q : Fin (2*d+3) → E d, SepL q ∧ (pairsL 0 q).card = f ∧ pairsL 0 q = pairsL δ p ∧
      ‖(WithLp.toLp 2 (p - q) : Vel d (2*d+3))‖ ≤ 20*Real.sqrt (d*f)*δ :=
  explicit_onset (by omega) (by omega) hm (fun X h1 h2 h3 => by
    have hX : MaximizesThree X := ⟨h1,h2,by rw [h3]; exact hm⟩
    refine ⟨?_,(conditioning.2 d hd X hX).beta (by omega)⟩
    rcases hd with rfl | hd
    · exact (five_all.2.1 X h1 h2 (h3.trans (hm.unique five_thirteen))).2
    · exact (triple_classification d hd).2.2.2.2.2.1 X hX) h0 hδ hp hc

/-! ### Inexact centres -/

/-- If the centres are known up to `η` and the noncontacts have length at least `1+g` with
`4η < g`, the pairs of length at most `1+g/2` are exactly the contacts. -/
theorem graph_from_centres {p x : Fin n → E d} {η g : ℝ} (hη : 4*η < g)
    (hg : ∀ i j, i ≠ j → dist (p i) (p j) ≠ 1 → 1 + g ≤ dist (p i) (p j))
    (hx : ∀ i, dist (x i) (p i) ≤ η) {i j : Fin n} (hij : i ≠ j) :
    dist (x i) (x j) ≤ 1 + g/2 ↔ dist (p i) (p j) = 1 := by
  have h1 := dist_triangle4 (x i) (p i) (p j) (x j)
  have h2 := dist_triangle4 (p i) (x i) (x j) (p j)
  have h3 := hx i
  have h4 := hx j
  rw [dist_comm (p j) (x j)] at h1
  rw [dist_comm (p i) (x i)] at h2
  constructor
  · intro h
    by_contra h5
    have := hg i j hij h5
    linarith
  · intro h
    linarith

/-- Dividing lengths by `√(1-ε)` turns slight overlaps into a larger tolerance. -/
theorem normalize {x y : E d} {ε δ : ℝ} (hε : ε < 1) (h1 : 1 - ε ≤ dist x y^2) :
    1 ≤ dist ((Real.sqrt (1-ε))⁻¹ • x) ((Real.sqrt (1-ε))⁻¹ • y) ∧
    (dist ((Real.sqrt (1-ε))⁻¹ • x) ((Real.sqrt (1-ε))⁻¹ • y)^2 ≤ 1 + (δ+ε)/(1-ε) ↔
      dist x y^2 ≤ 1 + δ) := by
  have h0 : 0 < 1-ε := by linarith
  have hs : 0 < Real.sqrt (1-ε) := Real.sqrt_pos.mpr h0
  have h2 : dist ((Real.sqrt (1-ε))⁻¹ • x) ((Real.sqrt (1-ε))⁻¹ • y)^2 = dist x y^2/(1-ε) := by
    rw [dist_smul₀,Real.norm_of_nonneg (inv_pos.mpr hs).le,mul_pow,inv_pow,Real.sq_sqrt h0.le]
    ring
  constructor
  · refine (one_le_sq_iff₀ dist_nonneg).mp ?_
    rw [h2,le_div_iff₀ h0]; linarith
  · rw [h2,show 1 + (δ+ε)/(1-ε) = (1+δ)/(1-ε) by field_simp; ring]
    exact div_le_div_iff_of_pos_right h0

/-! ### Theorem `th:introrobust` -/

theorem Recovered.weaken {X : Finset (E d)} {δ C D : ℝ} (h : Recovered δ C X) (hCD : C ≤ D) :
    Recovered δ D X := by
  obtain ⟨φ,h1,h2,h3,h4,h5,h6⟩ := h
  exact ⟨φ,h1,h2,h3,h4,fun x hx => (h5 x hx).trans hCD,h6⟩

/-- Theorem `th:introrobust`, including the case of `2d+3` points. -/
theorem reconstruction {δ : ℝ} (h0 : 0 ≤ δ) :
    (∀ d : ℕ, 3 ≤ d → δ ≤ 1/(2*d) → ∀ q : Fin d → Bool → E d, Motif δ q →
      ∃ F : E d ≃ᵢ E d, ∀ i b, dist (q i b) (F (vertex (i,b))) ≤ 3*Real.sqrt d*δ) ∧
    (∀ (d n f : ℕ) (X : Finset (E d)), Separated X → X.card = n →
      (n = 2*d+1 ∧ f = 2*d^2-d ∧ 6 ≤ d ∧ δ ≤ 1/(10^4*(2*d+1)^7) ∨
       n = 2*d+2 ∧ f = twoMoreValue d ∧ 200 ≤ d ∧ δ ≤ 1/(10^34*(2*d+2)^23) ∨
       n = 2*d+3 ∧ f = threeMoreValue d ∧ 200 ≤ d ∧ δ ≤ 1/(10^38*(2*d+3)^35)) →
      shortPairs δ X ≤ f ∧ (shortPairs δ X = f → Recovered δ (20000*(d*Real.sqrt d)*δ) X)) := by
  refine ⟨fun d hd hδ q hq => motif_frame hd h0 hδ q hq,?_⟩
  rintro d n f X hX hn h
  have key : f ≤ shortPairs δ X → shortPairs δ X = f ∧ Recovered δ (20000*(d*Real.sqrt d)*δ) X := by
    intro hc
    rcases h with ⟨rfl,rfl,hd,hδ⟩ | ⟨rfl,rfl,hd,hδ⟩ | ⟨rfl,rfl,hd,hδ⟩
    · obtain ⟨h1,h2,-⟩ := robust_one hd h0 hδ hX hn hc
      have hs : 1 ≤ Real.sqrt d := Real.one_le_sqrt.mpr (by exact_mod_cast (by omega : 1 ≤ d))
      refine ⟨h1,h2.weaken (mul_le_mul_of_nonneg_right ?_ h0)⟩
      nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
    · obtain ⟨h1,q,-,-,h2,-⟩ := robust_two hd h0 hδ hX hn hc
      exact ⟨h1,h2⟩
    · obtain ⟨h1,q,-,-,h2⟩ := poly_three hd h0 hδ hX hn hc
      exact ⟨h1,h2⟩
  refine ⟨?_,fun he => (key he.ge).2⟩
  by_contra! hc
  exact hc.ne' (key hc.le).1

#print axioms basin
#print axioms onset_two
#print axioms onset_three
#print axioms graph_from_centres
#print axioms normalize
#print axioms reconstruction
end ContactProofs.PaperA
