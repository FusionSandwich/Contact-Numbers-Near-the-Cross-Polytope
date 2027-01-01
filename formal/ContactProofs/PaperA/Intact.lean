/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CriticalCenter
import ContactProofs.PaperA.IndependentSide

/-! # Intact critical components in Lemma `j3:trees` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {d : ℕ} {Z S U : Finset (E d)} {C : Finset Z}
variable {D : E d → Finset (E d)} {c x : E d}

/-- The entire connected critical set lies in the surviving heavy
component, even if other vertices of the original sphere were erased. -/
theorem HeavyPart.intact (h : HeavyPart S U) (hs : Separated S) (hz : Separated Z)
    (hc : C ∈ criticalParts (N Z)) (ht : partPoints C ⊆ S) : partPoints C ⊆ U := by
  have hl := component_linked (mem_filter.mp hc).1
  have hm : ∃ y ∈ partPoints C, y ∈ U := by
    by_contra! hn
    obtain ⟨v,hv,hp,hk,_⟩ := critical_generator hz hc
    have ht' := partPoints_subset C
    let w := v ∘ incl ht'
    have he : energy (N (partPoints C)) w = 0 := by
      have h0 (i : Z) (hi : i.val ∉ partPoints C) : v i = 0 :=
        hv i (fun hj => hi ((mem_partPoints i).mpr hj))
      rw [show w = v ∘ incl ht' from rfl,restrict_energy ht' h0,energy,hk,dotProduct_zero]
    let a := fun i : S => atPoint w i.val
    have ha : a ≠ 0 := by
      intro h0
      obtain ⟨i,hi⟩ := component_nonempty (mem_filter.mp hc).1
      let k : partPoints C := ⟨i.val,(mem_partPoints i).mpr hi⟩
      have hh : atPoint w k.val = 0 := congrFun h0 (incl ht k)
      rw [atPoint_val] at hh
      exact (hp i hi).ne' hh
    have hpos : 0 < energy (N S) a := by
      refine h.positive_side hs (x := 0) ?_ ha
      intro i hi hiU
      have hu : i.val ∉ partPoints C := fun hi' => hn _ hi' hiU
      exact (hi (dif_neg hu)).elim
    have he' : energy (N S) a = 0 := (extend_energy ht w).trans he
    exact hpos.ne' he'
  by_contra hn
  obtain ⟨x,hx,hxu,y,_,hy,he⟩ := hl.2 U hm hn
  exact hxu (h.closed hy (ht hx) (by rwa [dist_comm]))

#print axioms HeavyPart.intact

end ContactProofs.PaperA
