/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Exceptional
import ContactProofs.PaperA.Axes
import ContactProofs.PaperA.ThreeSigns

/-! # Reading equation `eq:exception` in an orthonormal frame -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

/-- Membership in the translated and rescaled configuration. -/
def Realized {d : ℕ} (X : Finset (E d)) (o v : E d) : Prop :=
  ∃ x ∈ X, Real.sqrt 2 • (x - o) = v

def rowInFrame (u : Fin 5 → E 5) (j : Fin 13) : E 5 :=
  let v := fun i => (exceptionRows j i : ℝ) / 10
  v 0 • u 0 + v 1 • u 1 + v 2 • u 2 + v 3 • u 3 + v 4 • u 4

private theorem site_five (v : Fin 5 → ℝ) :
    site v = v 0 • axis 0 + v 1 • axis 1 + v 2 • axis 2 + v 3 • axis 3 + v 4 • axis 4 := by
  ext i
  fin_cases i <;> simp [PiLp.add_apply,PiLp.smul_apply,axis_apply] <;> ring

/-- Realization of all twelve rows gives ambient congruence. -/
theorem congruent_table {X : Finset (E 5)} {o : E 5} (hn : X.card = 12)
    (u : Fin 5 → E 5) (hu : Orthonormal ℝ u)
    (h : ∀ i : Fin 12, Realized X o (rowInFrame u i.castSucc)) :
    Congruent exceptional X := by
  have he := orthonormal_iff_ite.mp hu
  let p := fun i => (1 / Real.sqrt 2 : ℝ) • u i
  have hp (i : Fin 5) : ‖p i‖ ^ 2 = 1/2 := by
    dsimp only [p]
    rw [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,div_pow,Real.sq_sqrt (by norm_num),
      ← real_inner_self_eq_norm_sq,he i i,if_pos rfl]
    norm_num
  have ho (i j : Fin 5) (hne : i ≠ j) : ⟪p i,p j⟫ = 0 := by
    dsimp only [p]
    rw [real_inner_smul_left,real_inner_smul_right,he,if_neg hne,mul_zero,mul_zero]
  obtain ⟨f,hf⟩ := axes_rotation p hp ho
  have hrow (j : Fin 13) : Real.sqrt 2 • f (exceptionPoint j) = rowInFrame u j := by
    have h' (i : Fin 5) : Real.sqrt 2 • f (axis i) = u i := by
      rw [hf]
      dsimp only [p]
      rw [smul_smul,mul_div_cancel₀ _ (by positivity),one_smul]
    have step (t : ℝ) (i : Fin 5) : Real.sqrt 2 • (t • f (axis i)) = t • u i := by
      rw [smul_comm, h']
    rw [exceptionPoint,site_five]
    simp only [rowInFrame,map_add,map_smul,smul_add,step]
  let g := f.toIsometryEquiv.trans (shiftBy o)
  refine ⟨g,eq_of_subset_of_card_le ?_ ?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    obtain ⟨x,hx,heq⟩ := h i
    have hz : f (exceptionPoint i.castSucc) = x - o := by
      apply sub_eq_zero.mp
      have h0 : Real.sqrt 2 • (f (exceptionPoint i.castSucc) - (x - o)) = 0 := by
        rw [smul_sub,hrow,heq,sub_self]
      exact (smul_eq_zero.mp h0).resolve_left (by positivity)
    change f (exceptionPoint i.castSucc) + o ∈ X
    rwa [hz,sub_add_cancel]
  · rw [card_image_of_injective _ g.injective,exceptional_spec.1,hn]

/-- The tetrahedral rows with a common perpendicular component. -/
def tetraRow {d : ℕ} (a b c r : E d) (s : TripleSign) : E d :=
  (1/2 : ℝ) • (r + (TripleSign.value s.1 • a + TripleSign.value s.2.1 • b +
    TripleSign.value s.2.2 • c))

set_option maxHeartbeats 1200000 in
theorem exceptional_rows {X : Finset (E 5)} {o a b c p r : E 5}
    (ha : Realized X o a ∧ Realized X o (-a))
    (hb : Realized X o b ∧ Realized X o (-b))
    (hc : Realized X o c ∧ Realized X o (-c))
    (hp : Realized X o p) (hq : Realized X o ((2/5 : ℝ) • r - p))
    (ht : ∀ s ∈ TripleSign.even, Realized X o (tetraRow a b c r s)) :
    ∀ i : Fin 12, Realized X o
      (rowInFrame ![a,b,c,p,(1/2 : ℝ) • (r-p)] i.castSucc) := by
  have h₀ := ht TripleSign.origin (by decide)
  have h₁ := ht TripleSign.first (by decide)
  have h₂ := ht TripleSign.second (by decide)
  have h₃ := ht TripleSign.third (by decide)
  intro i
  fin_cases i <;> norm_num [rowInFrame,exceptionRows,Fin.castSucc]
  · exact ha.1
  · exact ha.2
  · exact hb.1
  · exact hb.2
  · exact hc.1
  · exact hc.2
  · convert h₀ using 1
    simp [tetraRow,TripleSign.origin,TripleSign.value]
    module
  · convert h₁ using 1
    simp [tetraRow,TripleSign.first,TripleSign.value]
    module
  · convert h₂ using 1
    simp [tetraRow,TripleSign.second,TripleSign.value]
    module
  · convert h₃ using 1
    simp [tetraRow,TripleSign.third,TripleSign.value]
    module
  · exact hp
  · convert hq using 1
    module

#print axioms congruent_table
#print axioms exceptional_rows
end ContactProofs.PaperA
