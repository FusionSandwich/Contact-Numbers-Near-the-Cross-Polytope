/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PetersenMass
import ContactProofs.PaperA.PetersenSupport

/-! # Moment equations of a deleted point -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Petersen

open Matrix
open scoped RealInnerProductSpace
variable {d : ℕ} {D R X : Finset (E d)}

variable {x : E d}

theorem test_site (x y : E d) : testRow y ((1,‖x‖^2),x) = 1 - dist x y ^ 2 := by
  rw [dist_comm,dist_eq_norm,norm_sub_sq_real]
  simp only [testRow]
  ring

namespace Recovered
variable (H : Recovered D R)

include H in
theorem nonpositive {u : R → ℝ} (hn : ∀ i, ((1-N R) *ᵥ u) i ≤ 0) :
    ∀ i, u i ≤ 0 := by
  let a : R → ℝ := fun i => |u i|
  have he : energy (N R) a ≤ energy (N R) u := energy_abs_le (N_nonneg R H.sep) u
  have hs : u ⬝ᵥ ((1-N R) *ᵥ a) = a ⬝ᵥ ((1-N R) *ᵥ u) := by
    have h := (isHermitian_one.sub (N_hermitian R)).star_dotProduct_mulVec_comm u a
    first | simpa using h | simpa using h.symm
  have hh : (u+a) ⬝ᵥ ((1-N R) *ᵥ u) ≤ 0 := by
    refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos ?_ (hn i)
    change 0 ≤ u i + |u i|
    linarith only [neg_le_abs (u i)]
  have hz : u + a = 0 := by
    by_contra hn'
    have hp := H.light (u+a) hn'
    rw [energy,mulVec_add,dotProduct_add,add_dotProduct,add_dotProduct,hs] at hp
    rw [add_dotProduct] at hh
    unfold energy at he
    linarith only [hp,hh,he]
  intro i
  have hi : u i + |u i| = 0 := congrFun hz i
  linarith [abs_nonneg (u i)]

theorem exterior (x : E d) :
    ∃ z : I → ℝ, ∃ u : R → ℝ,
      (∀ i, stars z i = 1 - dist x (H.points i).val ^ 2) ∧
      (∀ j : R, ((1-N R) *ᵥ u) j = 1 - dist x j.val ^ 2) ∧
      1 = (∑ i, solution z i) + ∑ j, u j ∧
      1 = stars z ⬝ᵥ solution z + energy (N R) u := by
  obtain ⟨⟨z,u⟩,he⟩ := H.onto ((1,‖x‖^2),x)
  have ha (i) : stars z i = 1 - dist x (H.points i).val ^ 2 := by
    rw [← H.test_D z u i,he,test_site]
  have hb (j : R) : ((1-N R) *ᵥ u) j = 1 - dist x j.val ^ 2 := by
    rw [← H.test_R z u j,he,test_site]
  refine ⟨z,u,ha,hb,?_,?_⟩
  · have h := H.mass_eq z u
    rw [he] at h
    exact h
  · have h := H.test z u x
    rw [he,test_site,dist_self] at h
    rw [energy,dotProduct_comm u]
    simp only [dotProduct]
    simp only [ha,hb]
    simpa only [zero_pow (by decide : 2 ≠ 0),sub_zero] using h

theorem two_blocks (hx : ∀ t ∈ D ∪ R, 1 ≤ dist x t) :
    ∃ h : V → ℝ, h ∈ M.mulVecLin.range ∧ (∀ i, 0 ≤ h i) ∧ h ≠ 0 ∧
      (∀ i, h i = dist x (H.points i).val ^ 2 - 1) ∧ 1 ≤ misses R x := by
  obtain ⟨z,u,ha,hb,hm,he⟩ := H.exterior x
  have hr : -stars z ∈ M.mulVecLin.range := by
    rw [image]
    exact ⟨-z,map_neg stars z⟩
  have hn (i) : 0 ≤ (-stars z) i := by
    rw [Pi.neg_apply,ha]
    exact neg_nonneg.mpr (sub_nonpos.mpr ((sep_sq _ _).mp
      (hx _ (mem_union_left _ (H.points i).property))))
  have hg : ∀ i, ((1-N R) *ᵥ u) i ≤ 0 := by
    intro i
    rw [hb]
    exact sub_nonpos.mpr ((sep_sq _ _).mp (hx _ (mem_union_right _ i.property)))
  refine ⟨-stars z,hr,hn,?_,fun i => by rw [Pi.neg_apply,ha,neg_sub],?_⟩
  · intro hz
    have h0 := stars_injective ((neg_eq_zero.mp hz).trans (map_zero stars).symm)
    subst z
    have hu : (∑ j, u j) ≤ 0 := sum_nonpos fun i _ => H.nonpositive hg i
    rw [univ_eq_attach] at hu
    simp [solution] at hm
    linarith
  · have hu : u ≠ 0 := by
      intro h0
      have ht : M *ᵥ (-solution z) = -stars z := by rw [mulVec_neg,solve]
      have h := inverse_sign hn ht
      rw [neg_dotProduct,dotProduct_neg,neg_neg] at h
      rw [h0,energy,zero_dotProduct,add_zero] at he
      linarith
    apply card_pos.mpr
    by_contra h
    apply hu
    apply H.kernel_R
    funext i
    have hh : dist x i.val = 1 := by
      by_contra hne
      exact h ⟨i.val,mem_filter.mpr ⟨i.property,hne⟩⟩
    rw [hb,hh,one_pow,sub_self,Pi.zero_apply]

end Recovered
#print axioms Recovered.nonpositive
#print axioms Recovered.exterior
#print axioms Recovered.two_blocks

end ContactProofs.PaperA.Petersen
