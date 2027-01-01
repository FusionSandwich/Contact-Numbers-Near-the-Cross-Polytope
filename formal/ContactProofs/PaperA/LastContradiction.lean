/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LastTriangle

/-! # The largest-width row admits at most one further outsider -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
open TripleSign
variable {d : ℕ} {X : Finset (E d)} {F : FinalStage X} {x y : E d}

/-- The fourth projection has to be minus the sum of the first three.
Its squared distance to that vector is at most 3 + 3 - 6. -/
theorem fourth_projection {a b t u : E d}
    (ha : ‖a‖^2 = 3) (hb : ‖b‖^2 = 3) (ht : ‖t‖^2 = 3)
    (hab : ⟪a,b⟫ = -1) (hat : ⟪a,t⟫ = -1) (hbt : ⟪b,t⟫ = -1)
    (hu : ‖u‖^2 ≤ 3) (hua : ⟪u,a⟫ ≤ -1) (hub : ⟪u,b⟫ ≤ -1)
    (hut : ⟪u,t⟫ ≤ -1) : u = -(a+b+t) := by
  rw [← sub_eq_zero,sub_neg_eq_add]
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  apply le_antisymm
  · simp only [inner_add_left,inner_add_right,real_inner_self_eq_norm_sq,
      real_inner_comm a b,real_inner_comm a t,real_inner_comm b t,
      real_inner_comm u a,real_inner_comm u b,real_inner_comm u t]
    linarith only [ha,hb,ht,hab,hat,hbt,hu,hua,hub,hut]
  · rw [real_inner_self_eq_norm_sq]
    positivity

theorem LastAxes.impossible (G : LastAxes F) : False := by
  have hn : F.Remainder.card = 3 := F.level_three.2
  obtain ⟨a,ha,b,hb,t,ht,hab,hat,hbt⟩ := two_lt_card.mp (show 2 < F.Remainder.card by omega)
  have he := G.triangle_data.2.2
  have hf (z) (hz : z ∈ F.O \ F.Remainder) :
      G.proj z = -(G.proj a + G.proj b + G.proj t) := by
    obtain ⟨hz,hnz⟩ := mem_sdiff.mp hz
    have hu (v) (hv : v ∈ F.Remainder) :=
      G.proj_le hz (F.rem_sub hv) (fun h => hnz (h ▸ hv))
    exact fourth_projection (G.norm_proj ha) (G.norm_proj hb) (G.norm_proj ht)
      (he _ ha _ hb hab) (he _ ha _ ht hat) (he _ hb _ ht hbt) (G.bound hz)
      (hu _ ha) (hu _ hb) (hu _ ht)
  have hm : 1 < (F.O \ F.Remainder).card := by
    rw [card_sdiff_of_subset F.rem_sub,F.outside_size,hn]
    have := F.dim
    omega
  obtain ⟨u,hu,v,hv,hne⟩ := one_lt_card.mp hm
  have hh := G.proj_le (mem_sdiff.mp hu).1 (mem_sdiff.mp hv).1 hne
  rw [(hf _ hu).trans (hf _ hv).symm,real_inner_self_eq_norm_sq] at hh
  linarith only [hh,sq_nonneg ‖G.proj v‖]

theorem maximum_width_impossible (G : FinalStage X) (hw : G.w+3 = d) : False := by
  obtain ⟨L⟩ := G.last_axes hw
  exact L.impossible

#print axioms fourth_projection
#print axioms maximum_width_impossible

end ContactProofs.PaperA
