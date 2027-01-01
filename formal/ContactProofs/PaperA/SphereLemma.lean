/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SectionCaps
import ContactProofs.PaperA.SphereCases
import ContactProofs.PaperA.DimensionBudget

/-! # Lemma `lem:sphere` and the tight sections in Theorem `th:contain` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)} {c : E d}

/-- In a tight section every outside point of minimum cost is a cap.
Two such points in the surviving simplex exclude dimensions four to six. -/
theorem tight_impossible (hd : 4 ≤ d) (hu : d ≤ 7) (hX : Separated X)
    {a : ℕ} (ha : 0 < a) (hz : (sphereSlice X c).card = d + a)
    (hk : (criticalParts (N (sphereSlice X c))).card = a)
    (he : noncontacts (sphereSlice X c) = a)
    (hb : noncontacts X + 2 ≤ X.card - (sphereSlice X c).card + a +
      (X.card - (sphereSlice X c).card) * a) : False := by
  let Z := sphereSlice X c
  have hc : OnSphere Z c := slice_sphere X c
  have hs : Z ⊆ X := slice_subset X c
  have hZ := separated_subset hX hs
  change Z.card = d + a at hz
  change (criticalParts (N Z)).card = a at hk
  change noncontacts Z = a at he
  change noncontacts X + 2 ≤ X.card - Z.card + a + (X.card - Z.card) * a at hb
  have hoff (x : E d) (hx : x ∈ X) (hn : x ∉ Z) : dist x c ^ 2 ≠ 1/2 :=
    fun h => hn (mem_filter.mpr ⟨hx,h⟩)
  obtain ⟨T,ht,hall,hcost,hsize⟩ := outside_survivors hs a
    (fun x hx hn => hk ▸ hc.misses_le hZ (hoff x hx hn))
  have hr (x : E d) (hx : x ∈ T) : 1/2 < dist x c ^ 2 := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (ht hx)
    apply hc.radius_gt hZ (hk.symm ▸ ha) (hoff x hm hn)
    exact fun z h => hX hm (hs h) (fun he => hn (he ▸ h))
  have hdeg (x : E d) (hx : x ∈ T) : degree Z x = d := by
    have h := degree_add_misses Z x
    rw [hcost _ hx, hz] at h
    omega
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨m,hm,heq⟩ := hc.touching_caps hZ (he.trans hk.symm) (by omega)
    (hr _ hx) (hr _ hy) (hdeg _ hx) (hdeg _ hy) (hall _ hx _ hy hne)
  have h₈ : 8 ≤ 4 * m * (m + 1) := by
    exact Nat.mul_le_mul (show 4 ≤ 4 * m by omega) (show 2 ≤ m + 1 by omega)
  omega

/-- The residual case of Theorem `th:contain` requires exactly four
internal edges and full use of the noncontact allowance. -/
theorem ResidualSphere.reduce (hd : 4 ≤ d) (hX : Separated X) (hn : X.card = 2 * d + 2)
    (he : noncontacts X ≤ 3 * d + 1) (h : ResidualSphere X c) :
    d ≤ 6 ∧ (sphereSlice X c).card = d + 3 ∧
    (criticalParts (N (sphereSlice X c))).card = 3 ∧
    noncontacts (sphereSlice X c) = 4 ∧ noncontacts X = 3 * d + 1 := by
  unfold ResidualSphere at h
  try dsimp only at h
  rcases h with ⟨hd',hz,ha,hi,ht⟩ | ⟨hz,ha,hl,hu,hb⟩
  · exact (tight_impossible (c := c) hd (by omega) hX (a := 4) (by omega)
      (by omega) ha hi (by omega)).elim
  · have hdim := endpoint_dimension hX hn he hz ha
    have h4 : noncontacts (sphereSlice X c) = 4 := by
      by_contra! hne
      exact tight_impossible hd (by omega) hX (a := 3) (by omega) hz ha (by omega) (by omega)
    exact ⟨hdim,hz,ha,h4,by omega⟩

/-- The stronger budget excludes the four-edge residual case entirely. -/
theorem sphere_forces_cross (hd : 4 ≤ d) (hX : Separated X) (hn : X.card = 2*d + 2)
    (he : noncontacts X ≤ 3*d) (hc : d + 3 ≤ (sphereSlice X c).card) :
    ContainsCross X := by
  rcases sphere_cases hd hX hn (by omega) hc with h | h
  · exact h
  · obtain ⟨_,_,_,_,hh⟩ := h.reduce hd hX hn (by omega)
    omega

/-- Lemma `lem:sphere` with the geometric radius as stated. -/
def SphereLemma : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ X : Finset (E d), Separated X → X.card = 2*d + 2 →
    noncontacts X ≤ 3*d → ∀ Y ⊆ X, d + 3 ≤ Y.card →
      (∃ c, ∀ y ∈ Y, dist y c = 1 / Real.sqrt 2) → ContainsCross X

theorem sphere_lemma : SphereLemma := by
  rintro d hd X hX hn he Y hy hsize ⟨c,hc⟩
  have hs := (onSphere_iff Y c).mpr hc
  exact sphere_forces_cross hd hX hn he (hsize.trans (card_le_card (hs.subset_slice hy)))

#print axioms ResidualSphere.reduce
#print axioms sphere_lemma
end ContactProofs.PaperA
