/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.Missing

/-! # Spending the noncontacts left over after the critical-component budget -/

open Finset Classical
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ} {S T Z X : Finset (E d)}

/-- All pairs of distinct points are contacts. -/
def AllTouch (T : Finset (E d)) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1

/-- Inserting a common contact preserves a simplex. -/
theorem AllTouch.insert_point (h : AllTouch T) {x : E d}
    (ha : ∀ y ∈ T, dist x y = 1) : AllTouch (insert x T) := by
  intro y hy z hz hne
  rcases mem_insert.mp hy with ey | hyT
  · rw [ey]
    exact ha z ((mem_insert.mp hz).resolve_left (fun ez => hne (ey.trans ez.symm)))
  · rcases mem_insert.mp hz with ez | hzT
    · rw [ez, dist_comm]
      exact ha y hyT
    · exact h y hyT z hzT hne

theorem misses_union (hd : Disjoint Z S) (x : E d) :
    misses (Z ∪ S) x = misses Z x + misses S x := by
  unfold misses
  rw [filter_union]
  exact card_union_of_disjoint (disjoint_left.mpr fun _ ha hb =>
    disjoint_left.mp hd (mem_filter.mp ha).1 (mem_filter.mp hb).1)

/-- For every noncontact beyond the vertex costs, removing at most one
vertex suffices to leave a simplex with exactly the prescribed costs. -/
theorem survivors (hd : Disjoint Z S) (p : E d → ℕ) (hp : ∀ x ∈ S, p x ≤ misses Z x) :
    ∃ T ⊆ S, AllTouch T ∧ (∀ x ∈ T, misses Z x = p x) ∧
      S.card + noncontacts Z + (∑ x ∈ S, p x) ≤ T.card + noncontacts (Z ∪ S) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨∅, Subset.refl _, by simp [AllTouch], by simp, by simp⟩
  | @insert x S hx ih =>
    have hd' : Disjoint Z S := disjoint_left.mpr fun _ ha hb =>
      disjoint_left.mp hd ha (mem_insert_of_mem hb)
    obtain ⟨T,ht,htouch,heq,hcard⟩ := ih hd' (fun _ h => hp _ (mem_insert_of_mem h))
    have hxn : x ∉ Z := fun hm => disjoint_left.mp hd hm (mem_insert_self _ _)
    have hn : x ∉ Z ∪ S := by simp [hx,hxn]
    have hxt : x ∉ T := fun h => hx (ht h)
    have hc := hp x (mem_insert_self _ _)
    have hu : Z ∪ insert x S = insert x (Z ∪ S) := by
      ext y
      simp only [mem_insert, mem_union]
      tauto
    rw [hu, noncontacts_insert hn, misses_union hd', card_insert_of_notMem hx, sum_insert hx]
    by_cases hg : misses Z x + misses S x = p x
    · have ha (y : E d) (hy : y ∈ S) : dist x y = 1 := by
        by_contra h
        have hpos : 0 < misses S x := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy,h⟩⟩
        omega
      refine ⟨insert x T, insert_subset (mem_insert_self _ _) (ht.trans (subset_insert x S)),
        ?_, ?_, ?_⟩
      · exact htouch.insert_point (fun y hy => ha y (ht hy))
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · omega
        · exact heq _ hy
      · rw [card_insert_of_notMem hxt]
        omega
    · exact ⟨T, ht.trans (subset_insert x S), htouch, heq, by omega⟩

/-- The constant-cost case used to find two touching outside points. -/
theorem outside_survivors (hz : Z ⊆ X) (a : ℕ) (hp : ∀ x ∈ X, x ∉ Z → a ≤ misses Z x) :
    ∃ T ⊆ X \ Z, AllTouch T ∧ (∀ x ∈ T, misses Z x = a) ∧
      X.card - Z.card + noncontacts Z + (X.card - Z.card) * a ≤ T.card + noncontacts X := by
  have hd : Disjoint Z (X \ Z) := disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp hb).2 ha
  obtain ⟨T,ht,ha,he,hc⟩ := survivors hd (fun _ => a)
    (fun x hx => hp x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul, card_sdiff_of_subset hz, union_sdiff_of_subset hz] at hc
  exact ⟨T,ht,ha,he,hc⟩

#print axioms survivors
#print axioms outside_survivors
end ContactProofs.Next
