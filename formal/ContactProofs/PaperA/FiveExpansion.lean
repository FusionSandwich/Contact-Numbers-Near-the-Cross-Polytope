/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FiveContribution
import ContactProofs.PaperA.FiveBase

/-! # Resolving a ray into its three path projections and the anchor -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
variable {d : ℕ} {X : Finset (E d)} {F : FinalStage X} {x y : E d}

namespace FinalStage

variable (P : ∀ C : F.Cs, FivePlane F C)

theorem five_expansion (hw : F.w+6 = d) (hx : x ∈ F.PO) :
    ray F.c x = F.baseRay + ∑ C, (P C).proj x := by
  apply F.sphere.determine F.sep_Z (by rw [F.count,F.section_size])
  intro i
  rw [inner_add_left,sum_inner]
  by_cases hi : i.val ∈ F.W
  · have hv (C : F.Cs) : i ∉ C.val :=
      fun h => (mem_sdiff.mp hi).2 (F.inside C.property ((mem_partPoints i).mpr h))
    have hz := sum_eq_zero (s := (univ : Finset F.Cs))
      (fun C _ => (P C).off_plane (hv C) x)
    rw [hz,add_zero,base_one hw hi]
    exact (po_coord hx i).mp (F.touch_anchor (F.po_sub hx) hi)
  have hc : i.val ∈ F.Cs.biUnion partPoints := by
    rw [show F.Cs.biUnion partPoints = F.Z \ F.W from (F.five_structure hw).2.1]
    exact mem_sdiff.mpr ⟨i.property,hi⟩
  obtain ⟨A,ha,hm⟩ := mem_biUnion.mp hc
  let C : F.Cs := ⟨A,ha⟩
  have hC : i ∈ C.val := (mem_partPoints i).mp hm
  rw [F.base_orth C.property hC,zero_add,sum_eq_single_of_mem C (mem_univ _)]
  · exact ((P C).on_plane hC x).symm
  intro D _ hne
  have hdis := crit_disjoint D.property C.property (Subtype.val_injective.ne hne)
  exact (P D).off_plane (fun h => disjoint_left.mp hdis h hC) x

theorem five_dot (hw : F.w+6 = d) (hx : x ∈ F.PO) (hy : y ∈ F.PO) :
    ⟪ray F.c x,ray F.c y⟫ = (F.w:ℝ) + ∑ C, ⟪(P C).proj x,ray F.c y⟫ := by
  conv_lhs => lhs; rw [five_expansion P hw hx]
  rw [inner_add_left,sum_inner,F.base_value (F.po_sub hy)]

include P in
theorem five_length (hw : F.w+6 = d) (hx : x ∈ F.PO) : 6 ≤ ‖ray F.c x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,five_dot P hw hx hx]
  have hh : (∑ _C : F.Cs, (2:ℝ)) ≤ ∑ C, ⟪(P C).proj x,ray F.c x⟫ :=
    sum_le_sum fun C _ => (P C).two hw hx
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe,show F.Cs.card = 3 from F.count] at hh
  have h6 : ((3:ℕ):ℝ)*2 = 6 := by norm_num
  rw [h6] at hh
  linarith only [hh,Nat.cast_nonneg (α := ℝ) F.w]

end FinalStage
#print axioms FinalStage.five_expansion
#print axioms FinalStage.five_length

end ContactProofs.PaperA
