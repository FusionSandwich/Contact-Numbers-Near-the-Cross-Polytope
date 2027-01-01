/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyTriangle
import ContactProofs.PaperA.ManySurvivors

/-! # The general upper bound from containment and the triangle obstruction -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d j : ℕ} {X : Finset (E d)}

/-- Pull the one-axis miss condition back through an arbitrary core frame. -/
theorem oneMiss_pullback (hX : Separated X) (f : E d ≃ᵢ E d)
    (hf : (cross d).image f ⊆ X) {x : E d} (hx : x ∈ X) (hn : x ∉ (cross d).image f)
    (hc : degree ((cross d).image f) x = d-1) : OneMiss (f.symm x) := by
  constructor
  · intro z hz
    have hm : f z ∈ (cross d).image f := mem_image_of_mem f hz
    rw [← f.isometry.dist_eq,f.apply_symm_apply]
    exact hX hx (hf hm) (fun h => hn (h ▸ hm))
  · rw [← degree_isometry f,f.apply_symm_apply,hc]

theorem MissClique.small (htri : ManyTriangle) (hd : 8 ≤ d)
    (ho : ¬ Values.OddSquare d) (hX : Separated X) (f : E d ≃ᵢ E d)
    (hf : (cross d).image f ⊆ X) {T : Finset (E d)}
    (ht : T ⊆ X \ ((cross d).image f ∪ addedCaps X ((cross d).image f)))
    (h : MissClique ((cross d).image f) (addedCaps X ((cross d).image f)) T)
    (hc : (addedCaps X ((cross d).image f)).Nonempty) : T.card ≤ 1 := by
  obtain ⟨z,hz⟩ := hc
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hz
  obtain ⟨s,hs⟩ := (ext_degree (by omega) hX f hf h₁).2.mp h₂
  have hmiss (x : E d) (hx : x ∈ T) : OneMiss (f.symm x) := by
    obtain ⟨ha,hb⟩ := mem_sdiff.mp (ht hx)
    exact oneMiss_pullback hX f hf ha (fun hm => hb (mem_union_left _ hm)) (h.2.1 x hx)
  have hcap (x : E d) (hx : x ∈ T) : dist (f.symm x) (cap s) = 1 := by
    rw [← hs,f.symm.isometry.dist_eq,h.2.2 x hx z hz]
  rw [card_le_one]
  intro x hx y hy
  by_contra hne
  exact htri d hd ho s _ _ (hmiss x hx) (hmiss y hy) (hcap x hx) (hcap y hy)
    ((f.symm.isometry.dist_eq x y).trans (h.1 x hx y hy hne))

theorem many_core_lower (hd : 1 ≤ d) (hn : X.card = 2*d+j) (hX : Separated X)
    (hc : ContainsCross X) : (j+1)*d ≤ noncontacts X := by
  obtain ⟨f,hf⟩ := hc
  have hs : ((cross d).image f).card = 2*d :=
    (card_image_of_injective _ f.injective).trans (cross_card d)
  have hp (x : E d) (hx : x ∈ X) (hu : x ∉ (cross d).image f) :
      d ≤ misses ((cross d).image f) x := by
    have := (ext_degree hd hX f hf (mem_sdiff.mpr ⟨hx,hu⟩)).1
    have := degree_add_misses ((cross d).image f) x
    omega
  have h := outside_budget hf hp
  rw [hs,hn,core_cost hd,Nat.add_sub_cancel_left] at h
  rw [Nat.add_mul,one_mul,add_comm]
  exact h

/-- The loss D is at least D_j. The nonintegral case uses the triangle
obstruction only for j ≥ 4. -/
theorem many_core_cost (htri : ManyTriangle) (hd : 8 ≤ d) (hn : X.card = 2*d+j)
    (hX : Separated X) (hc : ContainsCross X) :
    (j+1)*d + manyLoss d j ≤ noncontacts X := by
  by_cases ho : Values.OddSquare d
  · rw [manyLoss,if_pos ho,add_zero]
    exact many_core_lower (by omega) hn hX hc
  by_cases he : noncontacts X < (j+1)*d+j
  · obtain ⟨f,hf⟩ := hc
    obtain ⟨heq,hc,T,ht,hcount,hcl⟩ := many_survivors (by omega) hn hX ho f hf he
    have hle := hcl.small htri hd ho hX f hf ht (card_pos.mp (by omega))
    have hj : j ≤ 3 := by omega
    rw [manyLoss,if_neg ho,if_pos hj,heq]
  · have := manyLoss_le d j
    omega

/-- General upper bound with the two geometric inputs named. -/
theorem many_upper_of (hcontain : QuadraticContainment) (htri : ManyTriangle)
    (hj : 1 ≤ j) (hd : 900*(j+2)^2 ≤ d) (hn : X.card = 2*d+j) (hX : Separated X) :
    contacts X ≤ manyValue d j := by
  obtain ⟨h1,h2⟩ := many_range hj hd
  by_contra! he
  have hc := hcontain j d hj hd X hn hX (few_of_many hn h2 he.le)
  have hb := many_core_cost htri (by omega) hn hX hc
  rw [noncontacts,hn,many_balance (by omega)] at hb
  have hpos : 0 < (j+1)*d := Nat.mul_pos (by omega) (by omega)
  omega

#print axioms MissClique.small
#print axioms many_core_cost
#print axioms many_upper_of

end ContactProofs.PaperA
