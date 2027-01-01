/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.SectionCaps

/-! # Lemma `lem:sphere` and the tight sections in Theorem `th:contain` -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)} {c : E d}

/-- In a tight section every outside point of minimum cost is a cap.
Two such points in the surviving simplex exclude dimensions four to six. -/
theorem tight_impossible (hd : 4 ≤ d) (hu : d ≤ 6) (hX : Separated X)
    {a : ℕ} (ha : 0 < a) (hz : (sphereSlice X c).card = d + a)
    (hk : (criticalParts (N (sphereSlice X c))).card = a)
    (he : noncontacts (sphereSlice X c) = a)
    (hb : noncontacts X + 2 ≤ X.card - (sphereSlice X c).card + a +
      (X.card - (sphereSlice X c).card) * a) : False := by
  let Z := sphereSlice X c
  have hc : OnSphere Z c := slice_sphere X c
  have hs : Z ⊆ X := slice_subset X c
  have hZ := Values.sep_sub hX hs
  change Z.card = d + a at hz
  change (criticalParts (N Z)).card = a at hk
  change noncontacts Z = a at he
  change noncontacts X + 2 ≤ X.card - Z.card + a + (X.card - Z.card) * a at hb
  have hoff (x : E d) (hx : x ∈ X) (hn : x ∉ Z) : dist x c ^ 2 ≠ 1/2 :=
    fun h => hn (mem_filter.mpr ⟨hx,h⟩)
  obtain ⟨T,ht,hall,hcost,hsize⟩ := outside_survivors hs a
    (fun x hx hn => hk ▸ misses_le hc hZ (hoff x hx hn))
  have hr (x : E d) (hx : x ∈ T) : 1/2 < dist x c ^ 2 := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp (ht hx)
    apply radius_gt hc hZ (hk.symm ▸ ha) (hoff x hm hn)
    exact fun z h => hX hm (hs h) (fun he => hn (he ▸ h))
  have hdeg (x : E d) (hx : x ∈ T) : degree Z x = d := by
    have h := degree_add_misses Z x
    rw [hcost _ hx, hz] at h
    omega
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp (show 1 < T.card by omega)
  obtain ⟨m,hm,heq⟩ := touching_caps hc hZ (he.trans hk.symm) (by omega)
    (hr _ hx) (hr _ hy) (hdeg _ hx) (hdeg _ hy) (hall _ hx _ hy hne)
  have h₈ : 8 ≤ 4 * m * (m + 1) := by
    exact Nat.mul_le_mul (show 4 ≤ 4 * m by omega) (show 2 ≤ m + 1 by omega)
  omega

#print axioms tight_impossible
end ContactProofs.Next
