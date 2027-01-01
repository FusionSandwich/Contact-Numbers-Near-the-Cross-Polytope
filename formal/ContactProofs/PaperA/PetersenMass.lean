/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PetersenFeatures
import ContactProofs.PaperA.Scaled
import ContactProofs.PaperA.Missing

/-! # Full moment rank and the mass equation in the recovered section -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Petersen

open Matrix
open scoped RealInnerProductSpace
variable {d : ℕ} {D R X : Finset (E d)}

namespace Recovered
variable (H : Recovered D R)

include H in
theorem kernel_R (u : R → ℝ) (h : (1-N R) *ᵥ u = 0) : u = 0 := by
  by_contra hn
  have hh := H.light u hn
  rw [energy,h,dotProduct_zero] at hh
  exact lt_irrefl _ hh

theorem injective : Function.Injective H.assemble := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  rintro ⟨z,u⟩ h
  have hs : H.assemble (z,u) = 0 := LinearMap.mem_ker.mp h
  have hz : stars z = 0 := by
    funext i
    rw [← H.test_D z u i,hs]
    simp [testRow]
  have hu : (1-N R) *ᵥ u = 0 := by
    funext j
    rw [← H.test_R z u j,hs]
    simp [testRow]
  exact Prod.ext (stars_injective (hz.trans (map_zero stars).symm)) (H.kernel_R u hu)

theorem onto : Function.Surjective H.assemble := by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  have hh := H.assemble.finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr H.injective,Module.finrank_prod,
    Module.finrank_pi,Module.finrank_pi,Fintype.card_coe] at hh
  have hn := H.size
  have hh' : Module.finrank ℝ H.assemble.range = 5 + R.card := by simpa [I] using hh
  rw [show Module.finrank ℝ (Moments d) = 2 + d by
    unfold Moments
    rw [Module.finrank_prod,Module.finrank_prod,Module.finrank_self,
      show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin]]
  omega

theorem mass_eq (z : I → ℝ) (u : R → ℝ) :
    (H.assemble (z,u)).1.1 = (∑ i, solution z i) + ∑ j, u j := rfl

include H in
theorem mass_five : ∃ u : R → ℝ, (1-N R) *ᵥ u = 1 ∧ (∑ j, u j) = 5 := by
  obtain ⟨⟨z,u⟩,he⟩ := H.onto ((0,-1),0)
  have hz : stars z = stars (fun _ => 1/2) := by
    funext i
    rw [← H.test_D z u i,he,stars_apply]
    norm_num [testRow]
  have hu : (1-N R) *ᵥ u = 1 := by
    funext j
    rw [← H.test_R z u j,he]
    norm_num [testRow]
  have hm := H.mass_eq z u
  rw [he,stars_injective hz] at hm
  have hh : (∑ i, solution (fun _ => 1/2) i) = -5 := by
    norm_num [solution,stars_apply,I,V]
  rw [hh] at hm
  change (0:ℝ) = _ at hm
  exact ⟨u,hu,by linarith⟩

include H in
theorem edge_left (hd : d ≤ 7) : 1 ≤ noncontacts R := by
  by_contra! he
  have ha : 1-N R = 1 := by
    have hn : N R = 0 := by
      ext i j
      by_cases h : i = j
      · subst j; simp
      have hh : dist i.val j.val = 1 := by
        by_contra hn
        have hi := noncontacts_step (notMem_erase i.val R)
          ⟨j.val,mem_erase.mpr ⟨Subtype.val_injective.ne fun e => h e.symm,j.property⟩,hn⟩
        rw [insert_erase i.property] at hi
        omega
      simp [N,h,hh]
    rw [hn,sub_zero]
  obtain ⟨u,hu,hv⟩ := H.mass_five
  rw [ha,one_mulVec] at hu
  rw [hu] at hv
  have hm : (R.card:ℝ) = 5 := by simpa using hv
  have hR : R.card = 5 := by exact_mod_cast hm
  have := H.size
  omega

end Recovered
#print axioms Recovered.onto
#print axioms Recovered.mass_five
#print axioms Recovered.edge_left

end ContactProofs.PaperA.Petersen
