/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TightSection
import ContactProofs.PaperA.Axes
import ContactProofs.PaperA.CapCriterion

/-! # Recognizing touching caps on a section with no spare internal edge -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z T : Finset (E d)} {x y c : E d}

theorem OnSphere.radius_gt (hc : OnSphere Z c) (hZ : Separated Z)
    (ha : 0 < (criticalParts (N Z)).card) (hx : dist x c ^ 2 ≠ 1/2)
    (hs : ∀ z ∈ Z, 1 ≤ dist x z) : 1/2 < dist x c ^ 2 := by
  obtain ⟨C,hC⟩ := card_pos.mp ha
  obtain ⟨hm,hh⟩ := mem_filter.mp hC
  obtain ⟨v,hv,hp,hk⟩ := Critical.positive (N_hermitian Z) (N_nonneg Z hZ) hc.psd hm hh
  have hn (i : Z) : 0 ≤ v i := by
    by_cases h : i ∈ C
    · exact (hp i h).le
    · exact (hv i h).symm.le
  obtain ⟨i,hi⟩ := component_nonempty hm
  exact hc.outside_radius hn (sum_pos' (fun j _ => hn j) ⟨i, mem_univ _,hp i hi⟩) hk hx hs

/-- A simplex of d points on the section supplies all d coordinate axes. -/
theorem OnSphere.frame (hc : OnSphere Z c) (ht : T ⊆ Z) (ha : AllTouch T)
    (hn : T.card = d) :
    ∃ f : E d ≃ₗᵢ[ℝ] E d, ∀ i, f (axis i) + c ∈ Z := by
  let e : Fin d ≃ T := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hn])
  let p := fun i => (e i).val - c
  have hp (i : Fin d) : ‖p i‖ ^ 2 = 1/2 := by
    rw [show p i = (e i).val - c from rfl, ← dist_eq_norm]
    exact hc _ (ht (e i).property)
  have ho (i j : Fin d) (hij : i ≠ j) : ⟪p i,p j⟫ = 0 := by
    have hd := ha _ (e i).property _ (e j).property (Subtype.val_injective.ne (e.injective.ne hij))
    have hg := norm_sub_sq_real (p i) (p j)
    rw [show p i - p j = (e i).val - (e j).val from sub_sub_sub_cancel_right _ _ _,
      ← dist_eq_norm, hd, hp, hp] at hg
    linarith
  obtain ⟨f,hf⟩ := axes_rotation p hp ho
  refine ⟨f,fun i => ?_⟩
  rw [hf,show p i = (e i).val - c from rfl, sub_add_cancel]
  exact ht (e i).property

/-- The signed contact equations identify the cap in the chosen frame. -/
theorem OnSphere.in_frame (hc : OnSphere Z c) (hZ : Separated Z)
    (he : noncontacts Z = (criticalParts (N Z)).card)
    (hd : 1 ≤ d) {f : E d ≃ₗᵢ[ℝ] E d} (hf : ∀ i, f (axis i) + c ∈ Z)
    (hx : 1/2 < dist x c ^ 2) (hn : degree Z x = d) :
    ∃ s, f.symm (x - c) = cap s := by
  obtain ⟨v,hv⟩ := site_surjective (f.symm (x - c))
  have hp : 0 < height v := by
    have hnorm := site_norm_sq v
    rw [hv,f.symm.norm_map, ← dist_eq_norm] at hnorm
    unfold height
    linarith
  rw [← hv]
  apply cap_of_saturated hd
  intro i
  have h := hc.signed_contacts hZ he (Ne.symm hx.ne) hn (hf i)
  rw [add_sub_cancel_right] at h
  have hfv : f (site v) = x - c := by rw [hv,f.apply_symm_apply]
  rcases h with h | h
  · have hh : dist (site v) (axis i) = 1 := by rw [← f.isometry.dist_eq, hfv, h]
    rw [(site_positive_contact v i).mp hh, abs_of_pos hp]
  · have hh : dist (site v) (-axis i) = 1 := by rw [← f.isometry.dist_eq, hfv, map_neg, h]
    rw [(site_negative_contact v i).mp hh, abs_neg, abs_of_pos hp]

/-- Two touching exterior points with full contact degree force the
odd-square condition of the introduction. -/
theorem OnSphere.touching_caps (hc : OnSphere Z c) (hZ : Separated Z)
    (he : noncontacts Z = (criticalParts (N Z)).card) (hd : 1 ≤ d)
    (hx : 1/2 < dist x c ^ 2) (hy : 1/2 < dist y c ^ 2)
    (hn : degree Z x = d) (hm : degree Z y = d) (hxy : dist x y = 1) :
    Values.OddSquare d := by
  have ht : Z.filter (fun z => dist x z = 1) ⊆ Z := filter_subset _ _
  obtain ⟨f,hf⟩ := hc.frame ht (hc.contact_simplex hZ he (Ne.symm hx.ne)) hn
  obtain ⟨s,hs⟩ := hc.in_frame hZ he hd hf hx hn
  obtain ⟨t,ht'⟩ := hc.in_frame hZ he hd hf hy hm
  have h : dist (cap s) (cap t) = 1 := by
    rw [← hs, ← ht', f.symm.isometry.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right,
      ← dist_eq_norm, hxy]
  exact oddSquare_of_threshold hd ((cap_contact_iff hd s t).mp h)

#print axioms OnSphere.radius_gt
#print axioms OnSphere.touching_caps
end ContactProofs.PaperA
