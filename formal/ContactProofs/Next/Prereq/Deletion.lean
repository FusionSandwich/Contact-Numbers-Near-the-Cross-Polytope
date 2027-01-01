/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.Block
import ContactProofs.Next.Prereq.GraphDegrees
import ContactProofs.Next.Prereq.Growth

/-! # The cycle-rank argument in the proof of Theorem `th:contain`

The comparison of cycle ranks is written with vertices added on opposite
sides of the inequality, so there is no truncated subtraction. -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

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
  have he := tree_bound (h.family.erase_linked hv)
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
    fun _ hz => mem_erase.mpr ⟨(mem_erase.mp (central_sub _ _ hz)).1,
      h.nesting h' (erase_subset v S) hz⟩
  have he := cycle_mono (h.family.erase_linked hv) hsub h'.family.nonempty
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

#print axioms cycle_chain
end ContactProofs.Next
