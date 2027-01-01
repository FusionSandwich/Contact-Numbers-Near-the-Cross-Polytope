/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.Robust
import ContactProofs.PaperA.Propagation

/-! # Nullity from the central row equations of Lemma `lem:block` -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ} {S U : Finset (E d)} {D : E d → Finset (E d)}

/-- Bounding kernel dimension by a finite list of determining coordinates. -/
theorem sample_bound {ι : Type*} [Fintype ι] (f : ι → S)
    (h : ∀ u : S → ℝ, (1 - N S) *ᵥ u = 0 → (∀ i, u (f i) = 0) → u = 0) :
    Module.finrank ℝ (1 - N S).mulVecLin.ker ≤ Fintype.card ι := by
  let K := (1 - N S).mulVecLin.ker
  let g : K →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun u i => u.val (f i)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hg : Function.Injective g := by
    intro u v huv
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply h
    · exact LinearMap.mem_ker.mp (K.sub_mem u.property v.property)
    · intro i
      exact sub_eq_zero.mpr (congrFun huv i)
  have hb := LinearMap.finrank_le_finrank_of_injective hg
  rw [Module.finrank_pi] at hb
  exact hb

namespace Deletions

/-- At a zero central coordinate the omitted rows contribute zero.
The only possibly nonzero term is the chosen central neighbor. -/
theorem propagates (h : Deletions S U D) {u : S → ℝ} (hk : (1 - N S) *ᵥ u = 0) :
    Propagates (central S D) (atPoint u) := by
  intro x hx hz y hy hrest
  have hxs := central_sub _ _ hx
  have hys := central_sub _ _ (neighbor_mem.mp hy).1
  let a : S := ⟨x,hxs⟩
  let b : S := ⟨y,hys⟩
  have hza : u a = 0 := (atPoint_val u a).symm.trans hz
  have hpos : 0 < N S a b := (N_pos_iff S a b).mpr (neighbor_mem.mp hy).2
  have hsum : (∑ j : S, N S a j * u j) = 0 := by
    have he := hk
    rw [sub_mulVec, one_mulVec, sub_eq_zero] at he
    change (N S *ᵥ u) a = 0
    rw [← he, hza]
  have hother (j : S) (_ : j ∈ univ) (hne : j ≠ b) : N S a j * u j = 0 := by
    by_cases hn : j.val ∈ D x
    · rcases (N_nonneg S h.sep a j).eq_or_lt with he | he
      · rw [← he, zero_mul]
      have hdist : 1 < dist x j.val := (N_pos_iff S a j).mp he
      have hj := h.family.central_neighbor hx hn hdist
      have hzj := hrest j.val (neighbor_mem.mpr ⟨hj,hdist⟩)
        (fun eq => hne (Subtype.ext eq))
      rw [atPoint_val] at hzj
      rw [hzj, mul_zero]
    · rw [h.kernel_after hk hxs hz j hn, mul_zero]
  rw [sum_eq_single_of_mem b (mem_univ _) hother] at hsum
  exact (atPoint_val u b).trans ((mul_eq_zero.mp hsum).resolve_left hpos.ne')

/-- In the edge case a single initial coordinate suffices. -/
theorem nullity_one (h : Deletions S U D) (hn : (central S D).card = 2) :
    Module.finrank ℝ (1 - N S).mulVecLin.ker ≤ 1 := by
  obtain ⟨x,hx⟩ := h.family.nonempty
  let a : S := ⟨x, central_sub _ _ hx⟩
  have hb := sample_bound (S := S) (fun _ : Unit => a) (by
    intro u hk hz
    apply h.kernel_zero hk
    exact (h.propagates hk).one h.family.central_linked (edge_small hn) hx
      ((atPoint_val u a).trans (hz ())))
  simpa using hb

/-- Two consecutive coordinates suffice when the block has maximum degree
at most two. This includes the cycle case in Lemma `lem:block`. -/
theorem nullity_two (h : Deletions S U D)
    (hd : ∀ x ∈ central S D, (neighbors (central S D) x).card ≤ 2) :
    Module.finrank ℝ (1 - N S).mulVecLin.ker ≤ 2 := by
  obtain ⟨x,hx⟩ := h.family.nonempty
  obtain ⟨y,hy⟩ := h.family.central_linked.has_neighbor h.family.two_le hx
  let a : S := ⟨x, central_sub _ _ hx⟩
  let b : S := ⟨y, central_sub _ _ (neighbor_mem.mp hy).1⟩
  let f : Bool → S := fun i => if i then a else b
  have hb := sample_bound f (by
    intro u hk hz
    apply h.kernel_zero hk
    exact (h.propagates hk).two h.family.central_linked hd hx hy
      ((atPoint_val u a).trans (hz true)) ((atPoint_val u b).trans (hz false)))
  simpa using hb

end Deletions

#print axioms Deletions.nullity_one
#print axioms Deletions.nullity_two

end ContactProofs.Next
