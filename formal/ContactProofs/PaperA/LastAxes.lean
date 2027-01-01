/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FinalTrees
import ContactProofs.PaperA.PairFrame

/-! # The three axes at maximum width -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
open TripleSign
variable {d : ℕ} {X : Finset (E d)} {F : FinalStage X} {x y : E d}

structure LastAxes {d : ℕ} {X : Finset (E d)} (F : FinalStage X) where
  frame : PairFrame F.Z
  cover : (criticalParts (N F.Z)).biUnion partPoints = F.Z \ F.W

theorem FinalStage.last_axes (G : FinalStage X) (hw : G.w+3 = d) :
    Nonempty (LastAxes G) := by
  obtain ⟨hp,he⟩ := G.full_parts (r := 2) (by omega) (fun _ hc => G.sphere.two_le hc)
  have pick (C) (hc : C ∈ criticalParts (N G.Z)) : ∃ i : G.Z, PairAxis C i := by
    obtain ⟨i,j,h,hh⟩ := card_eq_two.mp (hp C hc)
    exact ⟨i,hc,by simp [hh],j,h,hh⟩
  obtain ⟨A,B,C,hab,hac,hbc,h⟩ := card_eq_three.mp G.count
  obtain ⟨i,hi⟩ := pick A (by simp [h])
  obtain ⟨j,hj⟩ := pick B (by simp [h])
  obtain ⟨k,hk⟩ := pick C (by simp [h])
  exact ⟨⟨⟨A,B,C,i,j,k,hi,hj,hk,hab,hac,hbc,h⟩,he⟩⟩

namespace FinalStage

abbrev axisVal (G : FinalStage X) (x : E d) (i : G.Z) :=
  ⟪ray G.c x,radial G.c i⟫

theorem axis_upper (hx : x ∈ F.O) (i : F.Z) :
    F.axisVal x i ≤ 1 ∧ (dist x i.val = 1 ↔ F.axisVal x i = 1) := by
  have he := ray_contact (F.pos hx) (F.sphere i.val i.property)
  exact ⟨he.1.mp (F.sep_out hx _ i.property),he.2⟩

variable {C : Finset F.Z} {i : F.Z}

theorem axis_mate (hi : PairAxis C i) :
    ∃ j : F.Z, i ≠ j ∧ C = {i,j} ∧ radial F.c j = -radial F.c i := by
  obtain ⟨j,hij,h⟩ := hi.mate
  have hc := hi.crit
  rw [h] at hc
  exact ⟨j,hij,h,by rw [radial,radial,F.sphere.antipodal F.sep_Z hij hc,smul_neg]⟩

theorem axis_sq (hx : x ∈ F.O) (hi : PairAxis C i) : F.axisVal x i ^ 2 ≤ 1 := by
  obtain ⟨j,_,_,h⟩ := axis_mate (F := F) hi
  have hu := (axis_upper hx i).1
  have hl : -F.axisVal x i ≤ 1 := by
    change -⟪ray F.c x,radial F.c i⟫ ≤ 1
    rw [← inner_neg_right,← h]
    exact (axis_upper hx j).1
  nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]

theorem rem_sign (hx : x ∈ F.Remainder) (hi : PairAxis C i) :
    value (decide (F.axisVal x i = 1)) = F.axisVal x i := by
  obtain ⟨j,hij,h,hj⟩ := axis_mate (F := F) hi
  have hm := F.rem_miss hx hi.crit
  have ha := F.rem_sub hx
  have hh : F.axisVal x i = 1 ∨ F.axisVal x i = -1 := by
    by_cases ht : dist x i.val = 1
    · exact Or.inl ((axis_upper ha i).2.mp ht)
    have ht' : dist x j.val = 1 := by
      by_contra hn
      have he : 1 < misses (partPoints C) x := by
        apply one_lt_card.mpr
        exact ⟨i.val,mem_filter.mpr ⟨(mem_partPoints i).mpr hi.mem,ht⟩,
          j.val,mem_filter.mpr ⟨(mem_partPoints j).mpr (by simp [h]),hn⟩,
          fun e => hij (Subtype.ext e)⟩
      omega
    have hv := (axis_upper ha j).2.mp ht'
    unfold axisVal at hv ⊢
    rw [hj,inner_neg_right] at hv
    exact Or.inr (by linarith)
  rcases hh with h₁|h₁ <;> norm_num [h₁,value]

end FinalStage
#print axioms FinalStage.axis_sq
#print axioms FinalStage.rem_sign

end ContactProofs.PaperA
