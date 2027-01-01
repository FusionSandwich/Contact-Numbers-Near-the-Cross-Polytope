/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Deletion

/-! # Reverse degree estimates for Lemma `j3:depth` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d t : ℕ} {X S U : Finset (E d)} {D : E d → Finset (E d)}

/-- Persistence down to sets of size d+3+t. We use t=0 or 1. -/
def Deep (S : Finset (E d)) (t : ℕ) : Prop :=
  ∀ Y ⊆ S, d+3+t ≤ Y.card → ∃ V, HeavyPart Y V

theorem Deep.subset (h : Deep S t) (hu : U ⊆ S) : Deep U t :=
  fun _ hy => h _ (hy.trans hu)

theorem Deep.robust (h : Deep S t) (hn : d+4+t ≤ S.card) : Robust S := by
  refine ⟨h _ (Subset.refl _) (by omega),fun v hv => h _ (erase_subset v S) ?_⟩
  rw [card_erase_of_mem hv]
  omega

theorem Deletions.central_sep (h : Deletions S U D) : Separated (central S D) :=
  by
    intro _ ha _ hb hn
    exact h.sep (central_sub _ _ ha) (central_sub _ _ hb) hn

/-- All three degree tests come from the same maximum. -/
theorem Deletions.pick (h : Deletions S U D) (hn : d+5 ≤ S.card) :
    ∃ v ∈ central S D, let B := central S D
      3 ≤ (neighbors B v).card ∧
      (3*B.card < 2*noncontacts B → 4 ≤ (neighbors B v).card) ∧
      (4*B.card < 2*noncontacts B → 5 ≤ (neighbors B v).card) := by
  let B := central S D
  obtain ⟨v,hv,hmax⟩ := exists_max_image B (fun u => (neighbors B u).card) h.family.nonempty
  obtain ⟨x,hx,hdeg⟩ := high_block_degree h hn
  have hs := h.central_sep
  have hh (k : ℕ) (hk : (neighbors B v).card ≤ k) : 2*noncontacts B ≤ k*B.card := by
    have hsum : (∑ u ∈ B, (neighbors B u).card) ≤ ∑ _u ∈ B, k :=
      sum_le_sum fun u hu => (hmax u hu).trans hk
    rw [degree_handshake (show Separated B from hs),sum_const,smul_eq_mul,Nat.mul_comm B.card k] at hsum
    exact hsum
  change ∃ v ∈ B, 3 ≤ (neighbors B v).card ∧
    (3*B.card < 2*noncontacts B → 4 ≤ (neighbors B v).card) ∧
    (4*B.card < 2*noncontacts B → 5 ≤ (neighbors B v).card)
  refine ⟨v,hv,hdeg.trans (hmax x hx),?_,?_⟩
  · intro he; by_contra! hl; exact he.not_ge (hh 3 (by omega))
  · intro he; by_contra! hl; exact he.not_ge (hh 4 (by omega))

theorem Deletions.base_excess (h : Deletions S U D) (ht : t ≤ 1)
    (hn : d+4+t ≤ S.card) :
    (central S D).card + t ≤ noncontacts (central S D) := by
  by_cases h0 : t = 0
  · subst t; exact h.last_cycle (by omega)
  obtain ⟨v,hv,hd⟩ := high_block_degree h (by omega)
  have he := (h.family.erase_linked hv).tree_bound
  rw [card_erase_of_mem hv] at he
  have hs := h.central_sep
  rw [erase_cost hs hv]
  omega

/-- The nested child loses a vertex and the cycle count drops by
at least the deleted degree minus one, including any further pruning. -/
theorem Deletions.child (h : Deletions S U D) (hp : Deep S t)
    (hn : d+5+t ≤ S.card) {v : E d} (hv : v ∈ central S D) :
    ∃ V D', Deletions (S.erase v) V D' ∧
      (central (S.erase v) D').card < (central S D).card ∧
      noncontacts (central (S.erase v) D') + (central S D).card +
        (neighbors (central S D) v).card ≤
        noncontacts (central S D) + (central (S.erase v) D').card + 1 := by
  have hvs := central_sub _ _ hv
  have hp' := hp.subset (erase_subset v S)
  have hn' : d+4+t ≤ (S.erase v).card := by rw [card_erase_of_mem hvs]; omega
  obtain ⟨V,D',h'⟩ := (hp'.robust hn').data (h.erase_sep v)
  have hsub : central (S.erase v) D' ⊆ (central S D).erase v :=
    subset_erase.mpr ⟨h.nesting h' (erase_subset v S),
      fun hm => notMem_erase v S (central_sub _ _ hm)⟩
  have he := (h.family.erase_linked hv).cycle_mono hsub h'.family.nonempty
  have hb := card_le_card hsub
  rw [card_erase_of_mem hv] at he hb
  have hs := h.central_sep
  have htwo := h.family.two_le
  refine ⟨V,D',h',by omega,?_⟩
  rw [erase_cost hs hv]
  omega

#print axioms Deletions.pick
#print axioms Deletions.child

end ContactProofs.PaperA
