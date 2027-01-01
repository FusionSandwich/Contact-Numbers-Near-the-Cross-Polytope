/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.QuadProduct

/-! # Exclusion of four pairs and the extra light edge -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.QuadFrame

open scoped RealInnerProductSpace
variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}
variable (F : QuadFrame Z)
open TripleSign
variable (H : QuadData Z O c)
include H

theorem no_pairs (hn : F.D.card = 2) : False := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < O.card from lt_of_lt_of_le (by decide) (count_outside H))
  obtain ⟨l,hl,_⟩ := H.axis_at ha F.crit hn
  let s := fun x => ⟪ray c x,radial c l⟫
  let r := fun x => F.residual c x - s x • radial c l
  have hr (x) (hx : x ∈ O) : ⟪r x,radial c l⟫ = 0 := by
    unfold r
    rw [inner_sub_left,F.on_last H x hl.mem,real_inner_smul_left,
      H.sphere.radial_unit,mul_one]
    try exact sub_self _
  have horth {m : Z} (hm : m ∉ F.D) : ⟪radial c l,radial c m⟫ = 0 :=
    H.sphere.radial_orth H.sep (mem_filter.mp F.crit).1 hl.mem hm
  have hi : F.i ∉ F.D := fun h => disjoint_left.mp (crit_disjoint F.a.crit F.crit F.ad) F.a.mem h
  have hj : F.j ∉ F.D := fun h => disjoint_left.mp (crit_disjoint F.b.crit F.crit F.bd) F.b.mem h
  have hk : F.k ∉ F.D := fun h => disjoint_left.mp (crit_disjoint F.f.crit F.crit F.cd) F.f.mem h
  have he (x) (hx : x ∈ O) (y) (hy : y ∈ O) : r x = r y := by
    apply H.determine
    intro m
    obtain ⟨hi₁,hj₁,hk₁⟩ := F.normal H hx
    obtain ⟨hi₂,hj₂,hk₂⟩ := F.normal H hy
    by_cases hu : m ∈ F.A
    · apply H.pair_test F.a hu
      simp only [r,inner_sub_left,hi₁,hi₂,real_inner_smul_left,horth hi,mul_zero]
    by_cases hv : m ∈ F.B
    · apply H.pair_test F.b hv
      simp only [r,inner_sub_left,hj₁,hj₂,real_inner_smul_left,horth hj,mul_zero]
    by_cases hw : m ∈ F.C
    · apply H.pair_test F.f hw
      simp only [r,inner_sub_left,hk₁,hk₂,real_inner_smul_left,horth hk,mul_zero]
    by_cases hz : m ∈ F.D
    · exact H.pair_test hl hz ((hr _ hx).trans (hr _ hy).symm)
    simp only [r,inner_sub_left,F.other H x hu hv hw,F.other H y hu hv hw,
      H.remaining F.parts hx hu hv hw hz,H.remaining F.parts hy hu hv hw hz,
      real_inner_smul_left,horth hz,mul_zero]
  let b := fun x => decide (s x = 1)
  have hs (x) (hx : x ∈ O) : value (b x) = s x := by
    have h : s x = 1 ∨ s x = -1 := H.sign hl hx
    rcases h with h|h <;> norm_num [b,h,value]
  refine not_four_words (count_outside H) H.touch H.pos (fun x => (F.word c x,b x))
    (‖r a‖^2+4) ?_
  intro x hx y hy
  have hdot : ⟪F.residual c x,F.residual c y⟫ = ‖r a‖^2 + s x*s y := by
    have hdec (u) (hu : u ∈ O) : F.residual c u = r a + s u • radial c l := by
      rw [← he u hu a ha]
      exact (sub_add_cancel _ _).symm
    have hrev := (real_inner_comm _ _).trans (hr _ ha)
    rw [hdec _ hx,hdec _ hy]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
      hr _ ha,hrev,H.sphere.radial_unit,mul_zero,zero_add,add_zero,mul_one]
    rw [real_inner_self_eq_norm_sq]
    <;> ring
  have hb (u v : Bool) : value u * value v =
      1-2*((if u = v then 0 else 1 : ℕ):ℝ) := by cases u <;> cases v <;> norm_num [value]
  rw [F.product H hx hy,← F.residual_dot H hx y,hdot,← hs _ hx,← hs _ hy,hb]
  simp only [fourFlips,Nat.cast_add]
  ring

#print axioms no_pairs

end ContactProofs.PaperA.QuadFrame
