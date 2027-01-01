/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.AntipodalPairs
import ContactProofs.PaperA.Budget
import ContactProofs.PaperA.Survivors

/-! # Sections with the minimum possible number of noncontacts -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z T : Finset (E d)} {x c : E d}

theorem AllTouch.zero (h : AllTouch T) : noncontacts T = 0 := by
  induction T using Finset.induction_on with
  | empty => simp [noncontacts,contacts]
  | @insert x T hx ih =>
    have ht : AllTouch T := fun _ ha _ hb => h _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb)
    have hm : T.filter (fun y => dist x y ≠ 1) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hy,hn⟩ := mem_filter.mp hy
      exact hn (h _ (mem_insert_self _ _) _ (mem_insert_of_mem hy) (fun he => hx (he ▸ hy)))
    rw [noncontacts_insert hx, ih ht, misses, hm, card_empty]

theorem OnSphere.simplex (hc : OnSphere T c) (h : AllTouch T) : T.card ≤ d := by
  have hs : Separated T := fun _ ha _ hb hne => (h _ ha _ hb hne).ge
  have ha := (hc.critical_bounds hs).1
  have hi := hc.critical_cost.trans (component_budget (X := T) (filter_subset _ _))
  rw [h.zero] at hi
  omega

/-- With no spare internal edge, every nontrivial component is critical. -/
theorem OnSphere.tight_component (hc : OnSphere Z c)
    (he : noncontacts Z = (criticalParts (N Z)).card)
    {D : Finset Z} (hd : D ∈ components (N Z)) (hn : 2 ≤ D.card) :
    D ∈ criticalParts (N Z) ∧ D.card = 2 := by
  let A := criticalParts (N Z)
  have hsub : A ⊆ components (N Z) := filter_subset _ _
  have hm : D ∈ A := by
    by_contra h
    have hb := component_budget (X := Z) (insert_subset hd hsub)
    rw [sum_insert h] at hb
    have hi : A.card ≤ ∑ C ∈ A, (C.card - 1) := hc.critical_cost
    change noncontacts Z = A.card at he
    omega
  have hlo : ∀ C ∈ A, 1 ≤ C.card - 1 := fun C hC => by
    have := hc.two_le hC
    omega
  have hh : (∑ _C ∈ A, (1 : ℕ)) = ∑ C ∈ A, (C.card - 1) := by
    refine le_antisymm (sum_le_sum hlo) ?_
    simpa only [sum_const,smul_eq_mul,mul_one] using (component_budget hsub).trans_eq he
  have h := (sum_eq_sum_iff_of_le hlo).mp hh _ hm
  exact ⟨hm,by omega⟩

/-- Any edge of a tight section joins two antipodes. -/
theorem OnSphere.tight_edge (hc : OnSphere Z c) (hZ : Separated Z)
    (he : noncontacts Z = (criticalParts (N Z)).card)
    {i j : Z} (h : 1 < dist i.val j.val) :
    ({i,j} : Finset Z) ∈ criticalParts (N Z) ∧ j.val - c = -(i.val - c) := by
  have hne : i ≠ j := by
    rintro rfl
    rw [dist_self] at h
    norm_num at h
  have hd := piece_mem (N Z) i
  have hi := self_mem_piece (N Z) i
  have hj := (edge_mem_iff hd ((N_pos_iff Z i j).mpr h)).mp hi
  obtain ⟨hm,hn⟩ := hc.tight_component he hd (one_lt_card.mpr ⟨i,hi,j,hj,hne⟩)
  have hp : ({i,j} : Finset Z) = piece (N Z) i := by
    apply eq_of_subset_of_card_le (insert_subset hi (singleton_subset_iff.mpr hj))
    simp [hn,hne]
  rw [← hp] at hm
  exact ⟨hm,hc.antipodal hZ hne hm⟩

/-- The spherical contacts of an off-sphere point in a tight section
are mutually touching. -/
theorem OnSphere.contact_simplex (hc : OnSphere Z c) (hZ : Separated Z)
    (he : noncontacts Z = (criticalParts (N Z)).card) (hx : dist x c ^ 2 ≠ 1/2) :
    AllTouch (Z.filter fun y => dist x y = 1) := by
  intro y hy z hz hne
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  rcases (hZ hy hz hne).eq_or_lt with h | h
  · exact h.symm
  let i : Z := ⟨y,hy⟩
  let j : Z := ⟨z,hz⟩
  obtain ⟨k,hk,hmiss⟩ := hc.misses_critical hZ hx
    (hc.tight_edge hZ he (i := i) (j := j) h).1
  rcases mem_insert.mp hk with hk | hk
  · rw [hk] at hmiss
    exact (hmiss hy').elim
  · rw [mem_singleton.mp hk] at hmiss
    exact (hmiss hz').elim

/-- At full degree, each spherical point or its antipode is touched. -/
theorem OnSphere.signed_contacts (hc : OnSphere Z c) (hZ : Separated Z)
    (he : noncontacts Z = (criticalParts (N Z)).card)
    (hx : dist x c ^ 2 ≠ 1/2) (hn : degree Z x = d) {z : E d} (hz : z ∈ Z) :
    dist (x - c) (z - c) = 1 ∨ dist (x - c) (-(z - c)) = 1 := by
  let T := Z.filter (fun y => dist x y = 1)
  have ht : T ⊆ Z := filter_subset _ _
  have hs : AllTouch T := hc.contact_simplex hZ he hx
  have heq (y : E d) : dist (x - c) (y - c) = dist x y := by
    rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right]
  by_cases hm : z ∈ T
  · exact Or.inl ((heq z).trans (mem_filter.mp hm).2)
  right
  have hex : ∃ y ∈ T, 1 < dist z y := by
    by_contra! h
    have h1 (y : E d) (hy : y ∈ T) : dist z y = 1 :=
      le_antisymm (h y hy) (hZ hz (ht hy) (fun h => hm (h ▸ hy)))
    have ha : AllTouch (insert z T) := by
      intro u hu v hv hne
      rcases mem_insert.mp hu with rfl | huT <;> rcases mem_insert.mp hv with rfl | hvT
      · exact (hne rfl).elim
      · exact h1 _ hvT
      · rw [dist_comm]; exact h1 _ huT
      · exact hs _ huT _ hvT hne
    have hc' : OnSphere (insert z T) c := fun _ hy => hc _ (insert_subset hz ht hy)
    have hsize := hc'.simplex ha
    change T.card = d at hn
    rw [card_insert_of_notMem hm, hn] at hsize
    omega
  obtain ⟨y,hy,he'⟩ := hex
  have hop := (hc.tight_edge hZ he (i := ⟨z,hz⟩) (j := ⟨y,ht hy⟩) he').2
  change y - c = -(z - c) at hop
  rw [← hop, heq]
  exact (mem_filter.mp hy).2

#print axioms OnSphere.tight_component
#print axioms OnSphere.signed_contacts
end ContactProofs.PaperA
