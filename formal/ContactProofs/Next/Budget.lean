/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Setup
import ContactProofs.Next.Prereq.GraphDegrees
import ContactProofs.Next.Prereq.SphereLemma
import ContactProofs.PaperA.Basic

/-! # Eleven §§2 and 4, tight sphere cases -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {X S Z : Points} {c : E 4}

/-- The remaining sphere assertion of Eleven §2, local to the given
counterexample and the ten-point subsets of minimum cost. -/
def NoSeven (X : Points) : Prop :=
  ∀ S ⊆ X, S.card = 10 → noncontacts S = 13 → ∀ c : E 4, (sphereSlice S c).card < 7

/-- All eight points on the critical sphere are paired. -/
theorem eight_internal (hs : Separated Z) (hn : Z.card = 8) (hc : OnSphere Z c) :
    noncontacts Z = 4 := by
  have hA := hc.full_count hs (show Z.card = 2 * 4 from hn)
  have hl := hc.critical_cost.trans (component_budget (X := Z) (filter_subset _ _))
  have hu : ∀ z ∈ Z, (neighbors Z z).card ≤ 1 := by
    intro z hz
    let i : Z := ⟨z,hz⟩
    let C := piece (N Z) i
    have hC : C ∈ components (N Z) := piece_mem _ _
    have hcrit : C ∈ criticalParts (N Z) := by
      by_contra h
      have hdis : C ⊆ univ \ (criticalParts (N Z)).biUnion id := by
        intro j hj
        refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
        intro he
        obtain ⟨D,hd,hm⟩ := mem_biUnion.mp he
        exact disjoint_left.mp (components_disjoint hC (mem_filter.mp hd).1
          (fun heq => h (heq.symm ▸ hd))) hj hm
      have hd : (↑(criticalParts (N Z)) : Set (Finset Z)).PairwiseDisjoint id :=
        fun _ ha _ hb hne => components_disjoint (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne
      have he : ((criticalParts (N Z)).biUnion id).card = 8 := by
        rw [card_biUnion hd]
        calc
          _ = ∑ _C ∈ criticalParts (N Z), 2 :=
            sum_congr rfl (fun C hC => hc.full_pairs hs hn C hC)
          _ = 8 := by simp [hA]
      have ht := card_le_card hdis
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_coe,hn,he] at ht
      have hp := card_pos.mpr (component_nonempty hC)
      omega
    have hi : z ∈ partPoints C := (mem_partPoints i).mpr (self_mem_piece _ _)
    have hsub : neighbors Z z ⊆ (partPoints C).erase z := by
      intro y hy
      obtain ⟨hy',he⟩ := neighbor_mem.mp hy
      exact mem_erase.mpr ⟨fun eq => neighbor_self Z z (eq ▸ hy),
        (mem_partPoints (⟨y,hy'⟩ : Z)).mpr
          ((edge_mem_iff hC ((N_pos_iff Z i ⟨y,hy'⟩).mpr he)).mp (self_mem_piece _ _))⟩
    have hb := card_le_card hsub
    rw [card_erase_of_mem hi,card_partPoints,hc.full_pairs hs hn C hcrit] at hb
    exact hb
  have ht := sum_le_sum hu
  rw [degree_handshake hs,sum_const,smul_eq_mul,hn] at ht
  omega

/-- Eleven §4, the full orthoplex is excluded by the touching cap test. -/
theorem Bad.no_eight (b : Bad X) (c : E 4) : (sphereSlice X c).card < 8 := by
  let Z := sphereSlice X c
  have hc := slice_sphere X c
  have hs := Values.sep_sub b.sep (slice_subset X c)
  have hn := hc.size_le hs
  by_contra! h
  have he : Z.card = 8 := by change (sphereSlice X c).card = 8; omega
  have ha := hc.full_count hs he
  have hi := eight_internal hs he hc
  apply tight_impossible (c := c) (by decide) (by decide) b.sep (a := 4) (by decide) he ha hi
  change noncontacts X + 2 ≤ X.card - Z.card + 4 + (X.card - Z.card) * 4
  have := b.edges
  rw [b.size,he]
  omega

/-- Eleven §2. At both the nine-point and the ten-point budget, a section
of size at least seven would need a fourth internal noncontact. -/
theorem Bad.seven_budget (b : Bad X) (h : S ⊆ X) (c : E 4)
    (hh : 7 ≤ (sphereSlice S c).card) (hk : noncontacts S ≤ 4 * (S.card - 7) + 1) :
    let Z := sphereSlice S c
    Z.card = 7 ∧ (criticalParts (N Z)).card = 3 ∧ 4 ≤ noncontacts Z ∧
      ∀ x ∈ S, x ∉ Z → 3 ≤ misses Z x := by
  let Z := sphereSlice S c
  have hz : Z ⊆ S := slice_subset S c
  have hc : OnSphere Z c := slice_sphere S c
  have hs := Values.sep_sub b.sep h
  have hZ := Values.sep_sub hs hz
  have hu := (card_le_card (subset_slice hc (hz.trans h))).trans_lt (b.no_eight c)
  change 7 ≤ Z.card at hh
  have he : Z.card = 7 := by omega
  obtain ⟨hl,hr⟩ := hc.critical_bounds hZ
  have ha : (criticalParts (N Z)).card = 3 := by omega
  have hi := hc.critical_cost.trans (component_budget (X := Z) (filter_subset _ _))
  refine ⟨he,ha,?_,?_⟩
  · change 4 ≤ noncontacts Z
    by_contra! hlow
    have h3 : noncontacts Z = 3 := by omega
    apply tight_impossible (c := c) (by decide) (by decide) hs (a := 3) (by decide) he ha h3
    change noncontacts S + 2 ≤ S.card - Z.card + 3 + (S.card - Z.card) * 3
    rw [he]
    omega
  · intro x hx hx'
    change 3 ≤ misses Z x
    rw [← ha]
    exact misses_le hc hZ fun eq => hx' (mem_filter.mpr ⟨hx,eq⟩)

/-- Eleven §2 at nine points. The tighter budget leaves no fourth edge. -/
theorem Bad.no_seven_nine (b : Bad X) (h : S ⊆ X) (hn : S.card = 9)
    (hk : noncontacts S ≤ 9) (c : E 4) : (sphereSlice S c).card < 7 := by
  by_contra! hh
  obtain ⟨he,_,h4,hm⟩ := b.seven_budget h c hh (by omega)
  have ho := outside_budget (slice_subset S c) hm
  rw [hn, he] at ho
  omega

#print axioms Bad.seven_budget
#print axioms Bad.no_eight
#print axioms Bad.no_seven_nine

end ContactProofs.Next
