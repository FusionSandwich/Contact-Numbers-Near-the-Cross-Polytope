/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Block
import ContactProofs.PaperA.GraphDegrees

/-! # The cycle-rank argument in the proof of Theorem `th:contain`

The comparison of cycle ranks is written with vertices added on opposite
sides of the inequality, so there is no truncated subtraction. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {S U X : Finset (E d)} {D : E d → Finset (E d)}

/-- The obstruction to finishing at a set of at least d+3 points. -/
def Persists (S : Finset (E d)) : Prop :=
  ∀ T ⊆ S, d + 3 ≤ T.card → ∃ V, HeavyPart T V

theorem Persists.subset (h : Persists S) {T : Finset (E d)} (ht : T ⊆ S) : Persists T :=
  fun Y hy => h Y (hy.trans ht)

theorem Persists.robust (h : Persists S) (hn : d + 4 ≤ S.card) : Robust S := by
  refine ⟨h S (Subset.refl _) (by omega), fun v hv => h _ (erase_subset v S) ?_⟩
  rw [card_erase_of_mem hv]
  omega

/-- At the final robust set the block cannot be a single edge. -/
theorem Deletions.last_cycle (h : Deletions S U D) (hn : d + 4 ≤ S.card) :
    (central S D).card ≤ noncontacts (central S D) := by
  have hc : 3 ≤ (central S D).card := by
    have ht := h.family.two_le
    by_contra hn'
    have hu := h.nullity_one (by omega)
    have hl := nullity S
    omega
  obtain ⟨v,hv⟩ := h.family.nonempty
  have hd := min_two_neighbors h.family.central_linked hc
    (fun _ ha => h.family.erase_linked ha) hv
  have he := (h.family.erase_linked hv).tree_bound
  rw [card_erase_of_mem hv] at he
  have hs : Separated (central S D) := by
    intro a ha b hb hab
    exact h.sep (central_sub _ _ ha) (central_sub _ _ hb) hab
  rw [erase_cost hs hv]
  omega

/-- Deleting a block vertex costs its degree minus one in cycle rank. -/
theorem Deletions.lift_cost (h : Deletions S U D) (hp : Persists S)
    {v : E d} (hv : v ∈ central S D) (hn : d + 5 ≤ S.card) (k : ℕ)
    (child : ∀ V D', Deletions (S.erase v) V D' →
      (central (S.erase v) D').card + k ≤ noncontacts (central (S.erase v) D')) :
    (central S D).card + k + (neighbors (central S D) v).card ≤
      noncontacts (central S D) + 1 := by
  have hvs := central_sub _ _ hv
  have hp' := hp.subset (erase_subset v S)
  have hn' : d + 4 ≤ (S.erase v).card := by rw [card_erase_of_mem hvs]; omega
  obtain ⟨V,D',h'⟩ := (hp'.robust hn').data (h.erase_sep v)
  have hsub : central (S.erase v) D' ⊆ (central S D).erase v :=
    subset_erase.mpr ⟨h.nesting h' (erase_subset v S),
      fun hm => notMem_erase v S (central_sub _ _ hm)⟩
  have he := (h.family.erase_linked hv).cycle_mono hsub h'.family.nonempty
  rw [card_erase_of_mem hv] at he
  have hs : Separated (central S D) := by
    intro a ha b hb hab
    exact h.sep (central_sub _ _ ha) (central_sub _ _ hb) hab
  have hc := child V D' h'
  rw [erase_cost hs hv]
  omega

/-- Each step before the last robust set contributes at least two to the
cycle rank. This applies to any number of vertices in excess of d+4. -/
theorem cycle_chain (k : ℕ) (h : Deletions S U D) (hp : Persists S)
    (hn : d + 4 + k ≤ S.card) :
    (central S D).card + 2 * k ≤ noncontacts (central S D) := by
  induction k generalizing S U D with
  | zero => simpa using h.last_cycle (by omega)
  | succ k ih =>
    have hsize : d + 5 ≤ S.card := by omega
    obtain ⟨v,hv,hd⟩ := high_block_degree h hsize
    have hvs := central_sub _ _ hv
    have hnext : d + 4 + k ≤ (S.erase v).card := by rw [card_erase_of_mem hvs]; omega
    have hc := h.lift_cost hp hv hsize (2 * k) (fun _ _ h' =>
      ih h' (hp.subset (erase_subset v S)) hnext)
    omega

/-- The equality case of the cycle estimate forces an initial degree at
least four, so the first deletion gives a strict improvement. -/
theorem no_persistence (hd : 5 ≤ d) (h : Deletions X U D)
    (hn : X.card = 2 * d + 2) (he : noncontacts X ≤ 3 * d + 1)
    (hu : d + 5 ≤ U.card) : ¬ Persists X := by
  intro hp
  have hc := cycle_chain (d - 2) h hp (by omega)
  have hm := h.root.linked.cycle_mono h.family.subset h.family.nonempty
  have hux := noncontacts_mono h.root.subset
  have hbu := card_le_card h.family.subset
  have hav : 3 * (central X D).card < 2 * noncontacts (central X D) := by omega
  have hs : Separated (central X D) := by
    intro a ha b hb hab
    exact h.sep (central_sub _ _ ha) (central_sub _ _ hb) hab
  obtain ⟨v,hv,hdeg⟩ := large_degree hs hav
  have hvs := central_sub _ _ hv
  have hnext : d + 4 + (d - 3) ≤ (X.erase v).card := by
    rw [card_erase_of_mem hvs]
    omega
  have hh := h.lift_cost hp hv (by omega) (2 * (d - 3)) (fun _ _ h' =>
    cycle_chain (d - 3) h' (hp.subset (erase_subset v X)) hnext)
  omega

/-- Termination of the deletion argument given the size estimate for the
initial heavy component. -/
theorem deletion_endpoint (hd : 5 ≤ d) (hX : Separated X)
    (hn : X.card = 2 * d + 2) (he : noncontacts X ≤ 3 * d + 1)
    (hU : HeavyPart X U) (hu : d + 5 ≤ U.card) :
    ∃ Y ⊆ X, d + 3 ≤ Y.card ∧ ∀ C ∈ components (N Y), ¬ Supercritical (N Y) C := by
  by_contra! hno
  have hp : Persists X := by
    intro Y hy hsize
    obtain ⟨C,hc,hs⟩ := hno Y hy hsize
    exact ⟨partPoints C, C, hc, hs, rfl⟩
  obtain ⟨V,D,h⟩ := (hp.robust (by omega)).data hX
  have hs := hU.mono h.root hX hU.subset
  exact no_persistence hd h hn he (hu.trans (card_le_card hs)) hp

#print axioms cycle_chain
#print axioms deletion_endpoint

end ContactProofs.PaperA
