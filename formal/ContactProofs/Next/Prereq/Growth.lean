/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Connected
import ContactProofs.Next.Prereq.Missing

/-! # The internal edges in Lemma `lem:extract` and growth of the cycle rank -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ} {S T K X : Finset (E d)}

/-- Grow S to T by taking an adjacent vertex of K at each step. -/
private theorem grow_linked (hk : Linked K) (hkt : K ⊆ T) (n : ℕ)
    (hst : S ⊆ T) (ht : T ⊆ S ∪ K) (hm : ∃ y ∈ K, y ∈ S)
    (hn : T.card ≤ S.card + n) :
    noncontacts S + T.card ≤ noncontacts T + S.card := by
  induction n generalizing S with
  | zero =>
    have he := eq_of_subset_of_card_le hst (by omega)
    rw [he]
  | succ n ih =>
    by_cases hks : K ⊆ S
    · have he : S = T := Subset.antisymm hst (ht.trans (union_subset (Subset.refl _) hks))
      rw [he]
    obtain ⟨x, hx, hxs, y, _, hy, hxy⟩ := hk.2 S hm hks
    have hg := noncontacts_step hxs ⟨y, hy, hxy.ne'⟩
    have hi : insert x S ⊆ T := insert_subset (hkt hx) hst
    have ht' : T ⊆ insert x S ∪ K :=
      ht.trans (union_subset_union (subset_insert x S) (Subset.refl _))
    have hc := card_insert_of_notMem hxs
    have h := ih hi ht' ⟨x, hx, mem_insert_self _ _⟩ (by omega)
    omega

/-- Monotonicity of edges minus vertices under connected enlargement. -/
theorem cycle_mono (h : Linked T) (hst : S ⊆ T) (hs : S.Nonempty) :
    noncontacts S + T.card ≤ noncontacts T + S.card := by
  obtain ⟨y, hy⟩ := hs
  exact grow_linked h (Subset.refl _) T.card hst subset_union_right
    ⟨y, hst hy, hy⟩ (by omega)

theorem tree_bound {B : Finset (E d)} (h : Linked B) : B.card ≤ noncontacts B + 1 := by
  obtain ⟨v,hv⟩ := h.1
  have ht := cycle_mono h (singleton_subset_iff.mpr hv) (singleton_nonempty v)
  rw [card_singleton] at ht
  omega

/-- A disjoint connected component contributes at least its size minus one. -/
theorem contribution (hk : Linked K) (hdis : Disjoint S K) :
    noncontacts S + (K.card - 1) ≤ noncontacts (S ∪ K) := by
  obtain ⟨x, hx⟩ := hk.1
  have hxs : x ∉ S := fun hs => disjoint_left.mp hdis hs hx
  have ht : insert x S ⊆ S ∪ K :=
    insert_subset (mem_union_right _ hx) subset_union_left
  have hu : S ∪ K ⊆ insert x S ∪ K :=
    union_subset_union (subset_insert x S) (Subset.refl _)
  have hg := grow_linked hk (show K ⊆ S ∪ K from subset_union_right)
    (S ∪ K).card ht hu ⟨x, hx, mem_insert_self _ _⟩ (by omega)
  have he := noncontacts_mono (subset_insert x S)
  have hpos : 0 < K.card := card_pos.mpr ⟨x,hx⟩
  rw [card_union_of_disjoint hdis, card_insert_of_notMem hxs] at hg
  omega

theorem component_sum_union {A : Finset (Finset X)} (hA : A ⊆ components (N X)) :
    (∑ C ∈ A, (C.card - 1)) ≤ noncontacts (A.biUnion partPoints) := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert C A hn ih =>
    have hc := hA (mem_insert_self C A)
    have ha : A ⊆ components (N X) := fun _ h => hA (mem_insert_of_mem h)
    have hd : Disjoint (A.biUnion partPoints) (partPoints C) := by
      refine disjoint_left.mpr fun x hx hxc => ?_
      obtain ⟨D, hD, hxD⟩ := mem_biUnion.mp hx
      have hne : D ≠ C := fun he => hn (he ▸ hD)
      exact disjoint_left.mp (partPoints_disjoint (components_disjoint (ha hD) hc hne)) hxD hxc
    have hh := contribution (component_linked hc) hd
    rw [card_partPoints] at hh
    rw [sum_insert hn, biUnion_insert, union_comm (partPoints C)]
    have h := ih ha
    omega

/-- The internal contribution in equations (count) and (budget). -/
theorem component_budget {A : Finset (Finset X)} (hA : A ⊆ components (N X)) :
    (∑ C ∈ A, (C.card - 1)) ≤ noncontacts X := by
  refine (component_sum_union hA).trans (noncontacts_mono ?_)
  intro x hx
  obtain ⟨C, _, hc⟩ := mem_biUnion.mp hx
  exact partPoints_subset C hc

#print axioms cycle_mono
#print axioms component_budget

end ContactProofs.Next
