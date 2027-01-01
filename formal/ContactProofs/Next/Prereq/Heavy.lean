/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.Restriction
import ContactProofs.PaperA.Connected
import ContactProofs.PaperA.Components

/-! # The distinguished component under enlargement and deletion -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ} {S T U V : Finset (E d)}

/-- U is a supercritical component of the configuration S. -/
def HeavyPart (S U : Finset (E d)) : Prop :=
  ∃ C ∈ components (N S), Supercritical (N S) C ∧ U = partPoints C

theorem HeavyPart.subset (h : HeavyPart S U) : U ⊆ S := by
  obtain ⟨C, _, _, rfl⟩ := h
  exact partPoints_subset C

theorem HeavyPart.linked (h : HeavyPart S U) : Linked U := by
  obtain ⟨C, hc, _, rfl⟩ := h
  exact component_linked hc

theorem HeavyPart.closed (h : HeavyPart S U) {x y : E d}
    (hx : x ∈ U) (hy : y ∈ S) (he : 1 < dist x y) : y ∈ U := by
  obtain ⟨C, hc, _, rfl⟩ := h
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  let j : S := ⟨y, hy⟩
  exact (mem_partPoints j).mpr ((edge_mem_iff hc ((N_pos_iff S i j).mpr he)).mp hi)

theorem HeavyPart.negative (h : HeavyPart S U) : ∃ u : U → ℝ, energy (N U) u < 0 := by
  obtain ⟨C, _, ⟨v, hs, hv⟩, rfl⟩ := h
  have hz : ∀ i : S, i.val ∉ partPoints C → v i = 0 :=
    fun i hi => hs i fun he => hi ((mem_partPoints i).mpr he)
  exact ⟨_, (restrict_energy (partPoints_subset C) hz).trans_lt hv⟩

/-- Every connected supercritical set in T lies inside the heavy component of T. -/
theorem HeavyPart.contains (hV : HeavyPart T V) (hT : Separated T) (hu : U ⊆ T)
    (hl : Linked U) (hn : ∃ u : U → ℝ, energy (N U) u < 0) : U ⊆ V := by
  obtain ⟨C, hc, hs, rfl⟩ := hV
  obtain ⟨x, hx⟩ := hl.1
  let a : T := ⟨x, hu hx⟩
  let D := piece (N T) a
  have hd : D ∈ components (N T) := piece_mem _ _
  have hsub : U ⊆ partPoints D := hl.subset_piece hu (i := a) hx
  obtain ⟨u, hneg⟩ := hn
  have hbig : Supercritical (N T) D := by
    refine ⟨fun j => atPoint u j.val, ?_, ?_⟩
    · intro j hj
      have hnot : j.val ∉ U := fun hm => hj ((mem_partPoints j).mp (hsub hm))
      exact dite_eq_right hnot
    · rw [extend_energy hu]
      exact hneg
  have he : D = C := by
    by_contra hne
    exact (hs.others (N_hermitian T) (N_nonneg T hT) (centered T) hc hd hne).not_supercritical hbig
  rwa [he] at hsub

theorem HeavyPart.mono (hU : HeavyPart S U) (hV : HeavyPart T V)
    (hT : Separated T) (hu : U ⊆ T) : U ⊆ V :=
  hV.contains hT hu hU.linked hU.negative

/-- A null vector vanishes off the supercritical component. -/
theorem HeavyPart.kernel_support (hU : HeavyPart S U) (hS : Separated S)
    {v : S → ℝ} (hk : (1 - N S) *ᵥ v = 0) (i : S) (hi : i.val ∉ U) : v i = 0 := by
  obtain ⟨C, hc, hs, rfl⟩ := hU
  let D := piece (N S) i
  have hd : D ∈ components (N S) := piece_mem _ _
  have hne : D ≠ C := by
    intro he
    apply hi
    exact (mem_partPoints i).mpr (he ▸ (show i ∈ D from self_mem_piece _ _))
  have hl := hs.others (N_hermitian S) (N_nonneg S hS) (centered S) hc hd hne
  have hz : (1 - N S) *ᵥ cut D v = 0 := by
    rw [cut_shift (N_nonneg S hS) hd, hk]
    funext j
    simp [cut]
  have hzero : cut D v = 0 := by
    by_contra hn
    have hp := hl _ (cut_supported D v) hn
    rw [energy, hz, dotProduct_zero] at hp
    exact lt_irrefl _ hp
  have hmem : i ∈ D := self_mem_piece _ _
  simpa only [cut, ite_eq_left hmem, Pi.zero_apply] using congrFun hzero i

#print axioms HeavyPart.mono
#print axioms HeavyPart.kernel_support

end ContactProofs.Next
