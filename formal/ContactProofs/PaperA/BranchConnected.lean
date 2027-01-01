/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TreeStage

/-! # Projection of an intact critical component to the central block -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z S U : Finset (E d)} {C : Finset Z}
variable {D : E d → Finset (E d)} {c x : E d}

/-- A connected set meeting the central block stays connected on
intersection with that block. The endpoint of any crossing edge
is the projection of the entire attachment on its side. -/
theorem BlockFamily.linked_inter (F : BlockFamily S U D) {T : Finset (E d)}
    (ht : Linked T) (hu : T ⊆ U) (hm : (T ∩ central S D).Nonempty) :
    Linked (T ∩ central S D) := by
  apply F.linked_projection ht hu inter_subset_left inter_subset_right
  intro x hx
  refine mem_inter.mpr ⟨?_,(F.project_spec (hu hx)).1⟩
  let R := T.filter fun y => F.project y = F.project x
  by_cases h : T ⊆ R
  · obtain ⟨y,hy⟩ := hm
    obtain ⟨hyt,hyb⟩ := mem_inter.mp hy
    have he := (mem_filter.mp (h hyt)).2
    rw [F.project_self hyb] at he
    exact he ▸ hyt
  obtain ⟨u,huT,huR,v,hvT,hvR,he⟩ :=
    ht.2 R ⟨x,hx,mem_filter.mpr ⟨hx,rfl⟩⟩ h
  have hv := (mem_filter.mp hvR).2
  have hne : F.project v ≠ F.project u :=
    fun h => huR (mem_filter.mpr ⟨huT,h.symm.trans hv⟩)
  have hproj := F.crossing (hu hvT) (hu huT) (by rwa [dist_comm]) hne
  rwa [← hv,← hproj]

theorem TreeStage.branch_linked (H : TreeStage Z S U D c)
    (hc : C ∈ criticalParts (N Z)) : Linked (branchSet (central S D) C) := by
  have ht := H.del.root.intact H.del.sep H.sep hc ((partPoints_subset C).trans H.sub)
  obtain ⟨x,hx⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) H.two)
  obtain ⟨y,hy,_⟩ := H.branch_hit hx hc
  exact H.del.family.linked_inter (component_linked (mem_filter.mp hc).1) ht ⟨y,hy⟩

#print axioms BlockFamily.linked_inter
#print axioms TreeStage.branch_linked

end ContactProofs.PaperA
