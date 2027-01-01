/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CapBounds
import ContactProofs.PaperA.Hybrid

/-! # A hybrid and the three-point construction for nonintegral threshold -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d k : ℕ}

theorem hybrid_degree (hd : 2 ≤ d)
    (hk : threshold d - 1 < k ∧ (k : ℝ) < threshold d) (e : Fin d) :
    degree (cross d) (hybrid e k) = d - 1 := by
  rw [degree_cross]
  calc
    _ = ∑ i : Fin d, if i ≠ e then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro i _
      obtain ⟨_, hn, he⟩ := hybrid_incidence hd hk e i
      simp [hn.ne', he]
    _ = _ := by
      rw [← sum_filter]
      have h : univ.filter (fun i => i ≠ e) = univ.erase e := by ext; simp
      rw [h, sum_const, card_erase_of_mem (mem_univ _)]
      simp

/-- A hybrid has exactly the same contact count as a pair of nontouching caps. -/
theorem hybrid_spec (hd : 2 ≤ d) (e : Fin d) (s : Finset (Fin d)) (he : e ∉ s)
    (hk : threshold d - 1 < s.card ∧ (s.card : ℝ) < threshold d) :
    (insert (hybrid e s.card) (insert (cap s) (cross d))).card = 2 * d + 2 ∧
    Separated (insert (hybrid e s.card) (insert (cap s) (cross d))) ∧
    contacts (insert (hybrid e s.card) (insert (cap s) (cross d))) = 2 * d ^ 2 := by
  have hd1 : 1 ≤ d := by omega
  have hc : dist (cap s) (hybrid e s.card) = 1 := by
    rw [dist_comm, hybrid_contact hd e s he]
  obtain ⟨hn, hs, h⟩ := pair_spec (cross_separated d) (cap_separated hd1 s)
    (hybrid_separated hd hk e) hc.ge
  rw [cross_card] at hn
  rw [cross_contacts, cap_degree hd1, hybrid_degree hd hk, ite_eq_left hc] at h
  exact ⟨hn, hs, by have := core_plus_two hd1; omega⟩

/-- Two caps touch the same hybrid point. The sign masks fit off its
exceptional coordinate and their mutual distance is strictly above one. -/
theorem hybrid_masks (hd : 5 ≤ d) (ho : ¬ Values.OddSquare d) (e : Fin d) :
    ∃ s t : Finset (Fin d), e ∉ s ∧ e ∉ t ∧ s.card = ⌊threshold d⌋₊ ∧
      t.card = ⌊threshold d⌋₊ ∧ 1 < dist (cap s) (cap t) := by
  obtain ⟨hk, hfit, hlo, _⟩ := threshold_floor hd ho
  obtain ⟨s, t, hs, ht, hcs, hct, hst⟩ := two_masks (univ.erase e) ⌊threshold d⌋₊ (by
    rw [card_erase_of_mem (mem_univ e), card_univ, Fintype.card_fin]
    omega)
  have hd1 : 1 ≤ d := by omega
  have hh : threshold d < (hamming s t : ℝ) := by
    rw [hamming_disjoint hst, hcs, hct, Nat.cast_add]
    have h : (1 : ℝ) ≤ (⌊threshold d⌋₊ : ℝ) := by exact_mod_cast hk
    linarith
  exact ⟨s, t, fun h => (mem_erase.mp (hs h)).1 rfl, fun h => (mem_erase.mp (ht h)).1 rfl,
    hcs, hct, lt_of_le_of_ne ((cap_sep_iff hd1 s t).mpr hh.le)
      (fun he => hh.ne ((cap_contact_iff hd1 s t).mp he.symm))⟩

theorem exists_hybrid (hd : 5 ≤ d) (ho : ¬ Values.OddSquare d) :
    ∃ (e : Fin d) (s : Finset (Fin d)), e ∉ s ∧ s.card = ⌊threshold d⌋₊ ∧
      (insert (hybrid e s.card) (insert (cap s) (cross d))).card = 2 * d + 2 ∧
      Separated (insert (hybrid e s.card) (insert (cap s) (cross d))) ∧
      contacts (insert (hybrid e s.card) (insert (cap s) (cross d))) = 2 * d ^ 2 := by
  let e : Fin d := ⟨0, by omega⟩
  obtain ⟨s, _, hs, _, hcs, _, _⟩ := hybrid_masks hd ho e
  exact ⟨e, s, hs, hcs, hybrid_spec (by omega) e s hs
    (by rw [hcs]; exact (threshold_floor hd ho).2.2)⟩

/-- Three additions for a nonintegral threshold, as in the construction
section of Theorem `th:three`. -/
theorem lower_three_nonintegral (hd : 5 ≤ d) (ho : ¬ Values.OddSquare d) :
    2 * d ^ 2 + d + 1 ∈ contactCounts d (2 * d + 3) := by
  let e : Fin d := ⟨0, by omega⟩
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  obtain ⟨s, t, hs, ht, hcs, hct, hst⟩ := hybrid_masks hd ho e
  have hxs := hybrid_contact hd2 e s hs
  have hxt := hybrid_contact hd2 e t ht
  rw [hcs] at hxs
  rw [hct] at hxt
  have hk := (threshold_floor hd ho).2.2
  have h := triple_counts (cross_separated d) (cap_separated hd1 s)
    (cap_separated hd1 t) (hybrid_separated hd2 hk e) hst.le hxs hxt
  rw [cross_card, cross_contacts, cap_degree hd1, cap_degree hd1, core_plus_two hd1,
    hybrid_degree hd2 hk, ite_eq_right hst.ne'] at h
  have ha : 2 * d ^ 2 + (d - 1) + 0 + 2 = 2 * d ^ 2 + d + 1 := by omega
  rwa [ha] at h

#print axioms exists_hybrid
#print axioms lower_three_nonintegral

end ContactProofs.PaperA
