/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CompleteTwo
import ContactProofs.PaperA.ExactGap

/-! # Theorem `th:complete` for three added points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {δ : ℝ} {p : Fin d → Bool → E d} {w z : E d} {X : Finset (E d)}

set_option maxHeartbeats 2000000 in
/-- A point short to all axes but one and to a near-cap is beside a companion, with signs. -/
theorem near_companion (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : 10^7 * (d^2 * Real.sqrt d * δ) ≤ 1)
    (hp : Motif δ p) {F : E d ≃ᵢ E d}
    (hF : ∀ i b, dist (p i b) (F (vertex (i,b))) ≤ 3 * Real.sqrt d * δ)
    (hw : ∀ i b, 1 ≤ dist w (p i b)) (hz : ∀ i b, 1 ≤ dist z (p i b)) (hwz : 1 ≤ dist w z)
    (aw : axesTo δ p w = univ) (az : (axesTo δ p z).card + 1 = d)
    (hs : dist w z ^ 2 ≤ 1 + δ) (ho : ¬ Values.OddSquare d) :
    ∃ (e : Fin d) (m : Finset (Fin d)) (K : ℕ), (threshold d - 1 < K ∧ (K:ℝ) < threshold d) ∧
      dist z (F (site (signedHybrid e m K))) ≤ 20000*(d*Real.sqrt d)*δ ∧
      ∀ i b, 1 ≤ dist (site (signedHybrid e m K)) (vertex (i,b)) ∧
        (dist z (p i b) ^ 2 ≤ 1 + δ ↔ dist (site (signedHybrid e m K)) (vertex (i,b)) = 1) := by
  obtain ⟨hδ1,hδ2,hδ3⟩ := tolerance_two hd h0 hδ
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := small_tolerance hd h0 hδ1
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  -- the free axis
  have hcomp : (axesTo δ p z)ᶜ.card = 1 := by
    rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨e,he⟩ := card_eq_one.mp hcomp
  have hmem : ∀ i, i ∈ axesTo δ p z ↔ i ≠ e := by
    intro i
    have : i ∈ (axesTo δ p z)ᶜ ↔ i = e := by rw [he, mem_singleton]
    rw [mem_compl] at this
    tauto
  have hsz : ∀ i, i ≠ e → ∃ b, dist z (p i b) ^ 2 ≤ 1 + δ := fun i hi =>
    (mem_filter.mp ((hmem i).mpr hi)).2
  have hsw : ∃ b, dist w (p e b) ^ 2 ≤ 1 + δ :=
    (mem_filter.mp (show e ∈ axesTo δ p w by rw [aw]; exact mem_univ e)).2
  obtain ⟨be,hbe⟩ := hsw
  choose! σ hσ using hsz
  let τ : Fin d → Bool := fun i => if i = e then be else σ i
  let q := flip τ p
  have hq : Motif δ q := hp.flip τ
  have hwq : ∀ i b, 1 ≤ dist w (q i b) := fun i b => hw i _
  have hzq : ∀ i b, 1 ≤ dist z (q i b) := fun i b => hz i _
  have zt : ∀ i, i ≠ e → dist z (q i true) ^ 2 ≤ 1 + δ := fun i hi => by
    simp only [q, flip, τ, if_neg hi, if_true]
    exact hσ i hi
  have wt : dist w (q e true) ^ 2 ≤ 1 + δ := by
    simpa only [q, flip, τ, if_true] using hbe
  let m : Finset (Fin d) := univ.filter fun i => τ i = false
  have hmv : ∀ i b, signed (Equiv.refl (Fin d)) m (vertex (i,b)) = vertex (i,if b then τ i else !(τ i)) := by
    intro i b
    have hmi : i ∈ m ↔ τ i = false := by simp [m]
    cases b <;> cases h : τ i <;>
      simp [vertex_true,vertex_false,signed_axis,signed_neg,hmi,h]
  obtain ⟨G,hG⟩ : ∃ G : E d ≃ᵢ E d, ∀ x, G x = F (signed (Equiv.refl (Fin d)) m x) :=
    ⟨(signed (Equiv.refl (Fin d)) m).trans F,fun _ => rfl⟩
  have hGF : ∀ i b, dist (q i b) (G (vertex (i,b))) ≤ 3 * Real.sqrt d * δ := fun i b => by
    rw [hG,hmv]; exact hF i _
  obtain ⟨W,S,hW,hSm,hWa,hS,h2,h3⟩ := near_cap hd h0 hδ1 hq hGF hwq (by rw [axesTo_flip, aw])
  have heS : e ∉ S := fun h => by
    have := (hSm e true).mp wt
    exact absurd (this.mpr h) (by decide)
  obtain ⟨i0,hi0⟩ : ∃ i : Fin d, i ≠ e := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd2
    exact exists_ne e
  obtain ⟨Z,hZ,hB⟩ := framed hd h0 hδ1 hGF hzq ⟨i0,true,zt i0 hi0⟩
  have hdist : dist (site W) (site Z) = dist w z := by rw [← hW, ← hZ, G.isometry.dist_eq]
  set s := Real.sqrt d
  set β := 16*(s*δ) with hβ
  have hβ0 : 0 ≤ β := by positivity
  have hsβ : s*β = 16*(d*δ) := by rw [hβ, ← g2]; ring
  set a := ((∑ i, Z i ^ 2) - 1)/2
  have hlow := hB.low g1 g2 hβ0 (by linarith) g3
  have ha0 : 0 < a := by
    by_contra! hx
    nlinarith
  have hZa : ∀ i, i ≠ e → |Z i - a| ≤ β := fun i hi => by
    have k1 := hB.ge i true (zt i hi)
    have k2 := (abs_le.mp (hB.le i)).2
    rw [sgn_true, one_mul] at k1
    rw [abs_le]
    constructor <;> linarith
  have hβs : β ≤ 1/100 := by linarith
  have ha : a ≤ 3/2 := by
    obtain ⟨j0,hj0⟩ : ∃ k : Fin d, k ∉ ({i0,e} : Finset (Fin d)) := by
      by_contra! hc
      have h1 : (univ : Finset (Fin d)) ⊆ {i0,e} := fun k _ => hc k
      have h2 := card_le_card h1
      have h3 := card_le_two (a := i0) (b := e)
      rw [card_univ, Fintype.card_fin] at h2
      omega
    simp only [mem_insert, mem_singleton, not_or] at hj0
    have k1 : Z i0 ^ 2 + Z j0 ^ 2 ≤ 1 + 2*a := by
      rw [← hB.eq, ← sum_pair (Ne.symm hj0.1) (f := fun i => Z i ^ 2)]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
    have k2 := (abs_le.mp (hZa i0 hi0)).1
    have k3 := (abs_le.mp (hZa j0 hj0.2)).1
    by_contra! hx
    nlinarith
  have hf := free_coordinate_near hd g1 g2 hβ0 h0 hδ3 hβs heS
    (fun i => (hS i).trans (by linarith)) (hWa.trans (by linarith)) hB.eq hZa ha0.le ha
    (by rw [hdist]; exact hwz) (by rw [hdist]; exact hs)
  obtain ⟨hwin,ht,hu⟩ := near_hybrid (k := S.card) (e := e) hd ho g1 g2 hβ0 hδ2 hB.eq hZa hlow ha
    (hB.le e) hf
  have hdst : 0 ≤ d*(s*δ) := by positivity
  have hzd : dist z (G (hybrid e S.card)) ≤ 20000*(d*s)*δ := by
    rw [← hZ, G.isometry.dist_eq]
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).mp ?_
    unfold hybrid
    rw [site_dist_sq]
    have k1 : ∑ i, (Z i - hybridVector e S.card i)^2 ≤
        ∑ i : Fin d, ((181*(s*β))^2 + if i = e then (1100*(d*β))^2 else 0) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      by_cases hi : i = e
      · subst hi
        rw [if_pos rfl, hybridVector, if_pos rfl]
        have := pow_le_pow_left₀ (abs_nonneg _) hu 2
        nlinarith [sq_nonneg (181*(s*β))]
      · rw [if_neg hi, hybridVector, if_neg hi, add_zero]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        have k2 : Z i - hybridT d S.card = (Z i - a) + (a - hybridT d S.card) := by ring
        rw [k2]
        refine (abs_add_le _ _).trans ?_
        have : β ≤ s*β := le_mul_of_one_le_left hβ0 g3
        linarith [hZa i hi]
    have k3 : ∑ i : Fin d, ((181*(s*β))^2 + if i = e then (1100*(d*β))^2 else 0) =
        d*(181*(s*β))^2 + (1100*(d*β))^2 := by
      rw [sum_add_distrib]; simp
    rw [k3] at k1
    have k4 : d*(181*(s*β))^2 + (1100*(d*β))^2 = 1242761*256*(d*(s*δ))^2 := by
      have : (s*β)^2 = d*β^2 := by rw [← g2]; ring
      have h5 : d*(181*(s*β))^2 = 32761*(d*(s*β)^2) := by ring
      rw [h5, this, hβ]; ring
    have k5 : (20000*(d*s)*δ)^2 = 400000000*(d*(s*δ))^2 := by ring
    rw [k5]
    nlinarith [sq_nonneg (d*(s*δ))]
  have hdδ : d*δ ≤ d*(s*δ) := by
    have : δ ≤ s*δ := le_mul_of_one_le_left h0 g3
    gcongr
  have hzrel : ∀ i b, 1 ≤ dist (hybrid e S.card) (vertex (i,b)) ∧
      (dist z (q i b) ^ 2 ≤ 1 + δ ↔ dist (hybrid e S.card) (vertex (i,b)) = 1) := by
    intro i b
    obtain ⟨k1,k2,k3⟩ := hybrid_incidence hd2 hwin e i
    cases b
    · rw [vertex_false]
      refine ⟨k2.le,iff_of_false (fun h => ?_) k2.ne'⟩
      by_cases hi : i = e
      · subst hi
        have : i ∈ axesTo δ q z := mem_filter.mpr ⟨mem_univ _,false,h⟩
        rw [axesTo_flip] at this
        exact (hmem i).mp this rfl
      · exact absurd (one_end_only hd h0 hδ1 hq hzq i (zt i hi) h) (by decide)
    · rw [vertex_true]
      refine ⟨k1,?_⟩
      rw [k3]
      constructor
      · rintro h rfl
        have : i ∈ axesTo δ q z := mem_filter.mpr ⟨mem_univ _,true,h⟩
        rw [axesTo_flip] at this
        exact (hmem i).mp this rfl
      · exact zt i
  refine ⟨e,m,S.card,hwin,?_,?_⟩
  · rw [← signed_hybrid,← hG]; exact hzd
  · intro i b
    obtain ⟨b',hb'⟩ : ∃ b' : Bool, (if b' then τ i else !(τ i)) = b := by
      refine ⟨b == τ i,?_⟩
      cases b <;> cases h : τ i <;> simp
    have h1 := hzrel i b'
    have h2 : q i b' = p i b := by simp only [q,flip,hb']
    rw [h2] at h1
    have h3 : dist (site (signedHybrid e m S.card)) (vertex (i,b)) =
        dist (hybrid e S.card) (vertex (i,b')) := by
      rw [← signed_hybrid,← hb',← hmv,(signed (Equiv.refl (Fin d)) m).isometry.dist_eq]
    rw [h3]; exact h1

#print axioms near_companion

end ContactProofs.PaperA
