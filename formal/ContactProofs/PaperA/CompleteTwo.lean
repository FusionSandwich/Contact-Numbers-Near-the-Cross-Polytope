/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CompleteOne

/-! # Theorem `th:complete` for two added points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {δ : ℝ} {p : Fin d → Bool → E d} {w z : E d} {X : Finset (E d)}

theorem tolerance_two (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : 10^7 * (d^2 * Real.sqrt d * δ) ≤ 1) :
    δ * d * d ≤ 1/1000 ∧ d^2*(16*(Real.sqrt d*δ)) ≤ 1/500000 ∧ δ ≤ 16*(Real.sqrt d*δ) := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : 1 ≤ Real.sqrt d := by
    rw [Real.one_le_sqrt]; linarith
  have h2 : δ ≤ Real.sqrt d * δ := le_mul_of_one_le_left h0 h1
  have h3 : (d:ℝ)^2*δ ≤ d^2*(Real.sqrt d*δ) := by gcongr
  refine ⟨?_,by linarith,by linarith⟩
  have : δ*d*d = d^2*δ := by ring
  linarith

/-- Both added points are short to every axis. -/
theorem two_caps_case (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : 10^7 * (d^2 * Real.sqrt d * δ) ≤ 1)
    (hp : Motif δ p) (hX : points p ∪ {w,z} = X)
    (hw : ∀ i b, 1 ≤ dist w (p i b)) (hz : ∀ i b, 1 ≤ dist z (p i b)) (hwz : 1 ≤ dist w z)
    (aw : axesTo δ p w = univ) (az : axesTo δ p z = univ)
    (hodd : Values.OddSquare d → dist w z ^ 2 ≤ 1 + δ) :
    (dist w z ^ 2 ≤ 1 + δ → Values.OddSquare d) ∧ Recovered δ (51*d*δ) X := by
  obtain ⟨hδ1,hδ2,hδ3⟩ := tolerance_two hd h0 hδ
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := small_tolerance hd h0 hδ1
  have hd1 : 1 ≤ d := by omega
  obtain ⟨F,hF⟩ := motif_frame hd h0 g7 p hp
  obtain ⟨W,S,hW,_,_,hS,h2,h3⟩ := near_cap hd h0 hδ1 hp hF hw aw
  obtain ⟨Z,T,hZ,_,_,hT,k2,k3⟩ := near_cap hd h0 hδ1 hp hF hz az
  have hdist : dist (site W) (site Z) = dist w z := by rw [← hW, ← hZ, F.isometry.dist_eq]
  obtain ⟨n1,n2⟩ := near_caps (S := S) (T := T) (W := W) (Z := Z) hd g1 g2
    (β := 16*(Real.sqrt d*δ)) (by positivity) (by linarith) h0 hδ3
    (fun i => (hS i).trans (by linarith)) (fun i => (hT i).trans (by linarith)) (by rwa [hdist])
  rw [hdist] at n2
  have hrel : 1 ≤ dist (cap S) (cap T) ∧ (dist w z ^ 2 ≤ 1 + δ ↔ dist (cap S) (cap T) = 1) := by
    refine ⟨(cap_sep_iff hd1 S T).mpr n1,?_⟩
    rw [cap_contact_iff hd1]
    exact ⟨n2,fun h => hodd (oddSquare_of_threshold hd1 h)⟩
  refine ⟨fun h => oddSquare_of_threshold hd1 (n2 h),?_⟩
  have hη : 3 * Real.sqrt d * δ ≤ 51*d*δ := by
    have : Real.sqrt d * δ ≤ d*δ := by gcongr
    have : 0 ≤ d*δ := by positivity
    linarith
  refine recovered_beside hd h0 hδ1 hp F (κ := Bool) (fun b => if b then w else z)
    (fun b => if b then cap S else cap T) ?_ ?_ ?_ ?_ ?_ (fun i b => (hF i b).trans hη) ?_
  · rw [← hX]; ext y; simp [or_comm, eq_comm]
  · rintro (_ | _)
    · exact hz
    · exact hw
  · rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · rw [dist_comm]; exact hwz
    · exact hwz
    · exact absurd rfl h
  · rintro (_ | _)
    · exact k3
    · exact h3
  · rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · rw [dist_comm (if false = true then w else z), dist_comm (if false = true then cap S else cap T)]
      exact hrel
    · exact hrel
    · exact absurd rfl h
  · rintro (_ | _)
    · exact k2.trans (by linarith)
    · exact h2.trans (by linarith)

/-- Interchange of the two ends on some axes. -/
def flip (τ : Fin d → Bool) (p : Fin d → Bool → E d) : Fin d → Bool → E d :=
  fun i b => p i (if b then τ i else !(τ i))

theorem Motif.flip (hp : Motif δ p) (τ : Fin d → Bool) : Motif δ (flip τ p) := by
  refine ⟨fun i => ?_,fun i j s t hij => hp.2 i j _ _ hij⟩
  have := hp.1 i
  unfold PaperA.flip
  cases τ i
  · simpa [dist_comm] using this
  · simpa using this

theorem points_flip (τ : Fin d → Bool) : points (flip τ p) = points p := by
  ext y
  simp only [mem_points, flip]
  constructor
  · rintro ⟨i,b,rfl⟩
    exact ⟨i,_,rfl⟩
  · rintro ⟨i,b,rfl⟩
    refine ⟨i,b == τ i,?_⟩
    cases b <;> cases h : τ i <;> simp

theorem axesTo_flip (τ : Fin d → Bool) : axesTo δ (flip τ p) w = axesTo δ p w := by
  unfold axesTo
  refine filter_congr fun i _ => ?_
  constructor
  · rintro ⟨b,h⟩
    exact ⟨_,h⟩
  · rintro ⟨b,h⟩
    refine ⟨b == τ i,?_⟩
    unfold flip
    cases b <;> cases h' : τ i <;> simp_all

set_option maxHeartbeats 2000000 in
/-- One added point is short to every axis, the other to all axes but one and to the first. -/
theorem hybrid_case (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : 10^7 * (d^2 * Real.sqrt d * δ) ≤ 1)
    (hp : Motif δ p) (hX : points p ∪ {w,z} = X)
    (hw : ∀ i b, 1 ≤ dist w (p i b)) (hz : ∀ i b, 1 ≤ dist z (p i b)) (hwz : 1 ≤ dist w z)
    (aw : axesTo δ p w = univ) (az : (axesTo δ p z).card + 1 = d)
    (hs : dist w z ^ 2 ≤ 1 + δ) (ho : ¬ Values.OddSquare d) :
    Recovered δ (20000*(d*Real.sqrt d)*δ) X := by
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
  obtain ⟨F,hF⟩ := motif_frame hd h0 g7 q hq
  obtain ⟨W,S,hW,hSm,hWa,hS,h2,h3⟩ := near_cap hd h0 hδ1 hq hF hwq (by rw [axesTo_flip, aw])
  have heS : e ∉ S := fun h => by
    have := (hSm e true).mp wt
    exact absurd (this.mpr h) (by decide)
  obtain ⟨i0,hi0⟩ : ∃ i : Fin d, i ≠ e := by
    have : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd2
    exact exists_ne e
  obtain ⟨Z,hZ,hB⟩ := framed hd h0 hδ1 hF hzq ⟨i0,true,zt i0 hi0⟩
  have hdist : dist (site W) (site Z) = dist w z := by rw [← hW, ← hZ, F.isometry.dist_eq]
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
  have hzd : dist z (F (hybrid e S.card)) ≤ 20000*(d*s)*δ := by
    rw [← hZ, F.isometry.dist_eq]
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
  have hrel : 1 ≤ dist (cap S) (hybrid e S.card) ∧
      (dist w z ^ 2 ≤ 1 + δ ↔ dist (cap S) (hybrid e S.card) = 1) := by
    have := hybrid_contact hd2 e S heS
    rw [dist_comm] at this
    exact ⟨this.ge,iff_of_true hs this⟩
  have hη : 3 * s * δ ≤ 20000*(d*s)*δ := by
    have : s*δ ≤ d*(s*δ) := le_mul_of_one_le_left (by positivity) (g3.trans g4)
    linarith
  refine recovered_beside hd h0 hδ1 hq F (κ := Bool) (fun b => if b then w else z)
    (fun b => if b then cap S else hybrid e S.card) ?_ ?_ ?_ ?_ ?_ (fun i b => (hF i b).trans hη) ?_
  · rw [points_flip, ← hX]; ext y; simp [or_comm, eq_comm]
  · rintro (_ | _)
    · exact hzq
    · exact hwq
  · rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · rw [dist_comm]; exact hwz
    · exact hwz
    · exact absurd rfl h
  · rintro (_ | _)
    · exact hzrel
    · exact h3
  · rintro (_ | _) (_ | _) h
    · exact absurd rfl h
    · rw [dist_comm (if false = true then w else z),
        dist_comm (if false = true then cap S else hybrid e S.card)]
      exact hrel
    · exact hrel
    · exact absurd rfl h
  · rintro (_ | _)
    · exact hzd
    · exact h2.trans (by linarith)

theorem core_value (hd : 1 ≤ d) : 2*d*(d-1) + 2*d = 2*d^2 := by
  obtain ⟨a,rfl⟩ : ∃ a, d = a+1 := ⟨d-1,by omega⟩
  simp only [Nat.add_sub_cancel]
  ring

/-- Theorem `th:complete` for two added points. -/
theorem complete_two (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : 10^7 * (d^2 * Real.sqrt d * δ) ≤ 1)
    (hp : Motif δ p) (hX : Separated X) (hn : X.card = 2*d+2) (hP : points p ⊆ X) :
    shortPairs δ X ≤ twoMoreValue d ∧ (shortPairs δ X = twoMoreValue d →
      Recovered δ (20000*(d*Real.sqrt d)*δ) X ∧
      ((∀ y ∈ X \ points p, (shortTo δ (points p) y).card = d) → Recovered δ (51*d*δ) X)) := by
  obtain ⟨hδ1,hδ2,hδ3⟩ := tolerance_two hd h0 hδ
  obtain ⟨g1,g2,g3,g4,g5,g6,g7,g8⟩ := small_tolerance hd h0 hδ1
  have hdiff : (X \ points p).card = 2 := by
    rw [card_sdiff_of_subset hP, hn, points_card hp]; omega
  obtain ⟨w,z,hne,hwz⟩ := card_eq_two.mp hdiff
  obtain ⟨hwX,hwP⟩ := mem_sdiff.mp (show w ∈ X \ points p by rw [hwz]; simp)
  obtain ⟨hzX,hzP⟩ := mem_sdiff.mp (show z ∈ X \ points p by rw [hwz]; simp)
  have hXe : points p ∪ {w,z} = X := by rw [← hwz, union_sdiff_of_subset hP]
  have hsep : ∀ y ∈ X, y ∉ points p → ∀ i b, 1 ≤ dist y (p i b) := fun y hy hyP i b =>
    hX hy (hP (mem_points.mpr ⟨i,b,rfl⟩)) fun he => hyP (mem_points.mpr ⟨i,b,he⟩)
  have hw := hsep w hwX hwP
  have hz := hsep z hzX hzP
  have hd1 : 1 ≤ dist w z := hX hwX hzX hne
  have hins : X = insert z (insert w (points p)) := by
    rw [← hXe]; ext y; simp only [mem_union, mem_insert, mem_singleton]; tauto
  have hzw : z ∉ insert w (points p) := by
    simp only [mem_insert, not_or]; exact ⟨hne.symm,hzP⟩
  have hlink : (shortTo δ (insert w (points p)) z).card =
      (axesTo δ p z).card + if dist w z ^ 2 ≤ 1 + δ then 1 else 0 := by
    rw [← shortTo_points hd h0 hδ1 hp hz]
    unfold shortTo
    rw [filter_insert, dist_comm z w]
    split
    · rw [card_insert_of_notMem fun h => hwP (mem_filter.mp h).1]
    · rfl
  have hcount : shortPairs δ X = shortPairs δ (points p) + (axesTo δ p w).card +
      ((axesTo δ p z).card + if dist w z ^ 2 ≤ 1 + δ then 1 else 0) := by
    rw [hins, shortPairs_insert _ hzw, shortPairs_insert _ hwP, hlink,
      shortTo_points hd h0 hδ1 hp hw]
  have hmot := shortPairs_motif hd h0 hδ1 hp
  have lw := axes_le (δ := δ) (p := p) w
  have lz := axes_le (δ := δ) (p := p) z
  have hsq := core_value (show 1 ≤ d by omega)
  have full : ∀ y, (axesTo δ p y).card = d → axesTo δ p y = univ := fun y h => by
    rw [← card_eq_iff_eq_univ, Fintype.card_fin, h]
  have caps : (axesTo δ p w).card = d → (axesTo δ p z).card = d →
      (Values.OddSquare d → dist w z ^ 2 ≤ 1 + δ) →
      (dist w z ^ 2 ≤ 1 + δ → Values.OddSquare d) ∧ Recovered δ (51*d*δ) X := fun h1 h2 h3 =>
    two_caps_case hd h0 hδ hp hXe hw hz hd1 (full w h1) (full z h2) h3
  have up : Recovered δ (51*d*δ) X → Recovered δ (20000*(d*Real.sqrt d)*δ) X := by
    rintro ⟨φ,k1,k2,k3,k4,k5,k6⟩
    refine ⟨φ,k1,k2,k3,k4,fun x hx => (k5 x hx).trans ?_,k6⟩
    have : d*δ ≤ d*(Real.sqrt d*δ) := by
      have : δ ≤ Real.sqrt d*δ := le_mul_of_one_le_left h0 g3
      gcongr
    have : 0 ≤ d*δ := by positivity
    linarith
  unfold twoMoreValue
  constructor
  · by_cases ho : Values.OddSquare d
    · rw [if_pos ho]
      split at hcount <;> omega
    · rw [if_neg ho]
      by_contra! hx
      have hs : dist w z ^ 2 ≤ 1 + δ := by
        by_contra hs
        rw [if_neg hs] at hcount
        omega
      rw [if_pos hs] at hcount
      exact ho ((caps (by omega) (by omega) fun h => absurd h ho).1 hs)
  · intro heq
    constructor
    · by_cases ho : Values.OddSquare d
      · rw [if_pos ho] at heq
        have hs : dist w z ^ 2 ≤ 1 + δ := by
          by_contra hs
          rw [if_neg hs] at hcount
          omega
        rw [if_pos hs] at hcount
        exact up (caps (by omega) (by omega) fun _ => hs).2
      · rw [if_neg ho] at heq
        by_cases hs : dist w z ^ 2 ≤ 1 + δ
        · rw [if_pos hs] at hcount
          by_cases h1 : (axesTo δ p w).card = d
          · by_cases h2 : (axesTo δ p z).card = d
            · exact up (caps h1 h2 fun _ => hs).2
            · exact hybrid_case hd h0 hδ hp hXe hw hz hd1 (full w h1) (by omega) hs ho
          · exact hybrid_case hd h0 hδ hp (by rw [pair_comm]; exact hXe) hz hw
              (by rwa [dist_comm]) (full z (by omega)) (by omega) (by rwa [dist_comm]) ho
        · rw [if_neg hs] at hcount
          exact up (caps (by omega) (by omega) fun h => absurd h ho).2
    · intro hall
      have h1 : (axesTo δ p w).card = d := by
        rw [← shortTo_points hd h0 hδ1 hp hw]; exact hall w (by rw [hwz]; simp)
      have h2 : (axesTo δ p z).card = d := by
        rw [← shortTo_points hd h0 hδ1 hp hz]; exact hall z (by rw [hwz]; simp)
      refine (caps h1 h2 fun ho => ?_).2
      by_contra hs
      rw [if_neg hs] at hcount
      rw [if_pos ho] at heq
      omega

#print axioms complete_two

end ContactProofs.PaperA
