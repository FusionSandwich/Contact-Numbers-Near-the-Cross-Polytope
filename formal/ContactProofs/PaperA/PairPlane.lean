/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairWords
import ContactProofs.PaperA.Remainder

/-! # The last two coordinates of the exceptional configuration -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.PairFrame

variable {d : ℕ} {Z O : Finset (E d)} {c a : E d}
variable (F : PairFrame Z) (H : SectionData Z O c)
include H

/-- The common residual ray is parallel to the sum of the remaining
two unit vectors. Its squared norm determines their inner product. -/
theorem last_two (ha : a ∈ O) (hd : d = 5) (hr : ‖F.residual c a‖^2 = 5) :
    ∃ p q : Z, p ∈ remainderPoints F.A F.B F.C ∧ q ∈ remainderPoints F.A F.B F.C ∧
      ⟪F.residual c a,radial c p⟫ = 1 ∧
      ⟪radial c p,radial c q⟫ = -(3/5) ∧
      (2/5 : ℝ) • F.residual c a = radial c p + radial c q := by
  let R := remainderPoints F.A F.B F.C
  have hn : R.card = 2 := by
    unfold R
    rw [remainder_card F.a F.b F.f.crit F.ab F.ac F.bc,H.size,F.f.card]
    omega
  obtain ⟨p,q,_,hpq⟩ := card_eq_two.mp hn
  have hp : p ∈ R := by simp [hpq]
  have hq : q ∈ R := by simp [hpq]
  have ht (i : Z) (hi : i ∈ R) : ⟪F.residual c a,radial c i⟫ = 1 := by
    obtain ⟨u,v,w⟩ := remainder_mem.mp hi
    exact F.other H ha u v w
  let r := F.residual c a
  let b := ⟪radial c p,radial c q⟫
  have ho {D : Finset Z} (hD : D ∈ criticalParts (N Z)) {i : Z} (hi : i ∈ D)
      {j : Z} (hj : j ∈ R) : ⟪radial c j,radial c i⟫ = 0 :=
    (real_inner_comm _ _).trans (remainder_orth H.sphere H.sep F.parts hj hD hi)
  have he : (1 + b) • r = radial c p + radial c q := by
    obtain ⟨h1,h2,h3⟩ := F.normal H ha
    have aux {D : Finset Z} (hD : D ∈ criticalParts (N Z)) {i : Z}
        (hi : i ∈ D) (hz : ⟪r,radial c i⟫ = 0) :
        ⟪(1+b) • r,radial c i⟫ = ⟪radial c p + radial c q,radial c i⟫ := by
      rw [real_inner_smul_left,hz,mul_zero,inner_add_left,ho hD hi hp,ho hD hi hq,add_zero]
    apply H.determine
    intro i
    by_cases h : i ∈ F.A
    · exact H.pair_test F.a h (aux F.a.crit F.a.mem h1)
    by_cases h' : i ∈ F.B
    · exact H.pair_test F.b h' (aux F.b.crit F.b.mem h2)
    by_cases h'' : i ∈ F.C
    · exact H.pair_test F.f h'' (aux F.f.crit F.f.mem h3)
    have hi : i ∈ R := remainder_mem.mpr ⟨h,h',h''⟩
    have hi' : ⟪r,radial c i⟫ = 1 := ht i hi
    rw [real_inner_smul_left,hi',mul_one,inner_add_left]
    rw [hpq,mem_insert,mem_singleton] at hi
    rcases hi with hip|hiq
    · rw [hip,H.sphere.radial_unit,real_inner_comm (radial c p) (radial c q)]
    · rw [hiq,H.sphere.radial_unit,add_comm]
  have hdot : ⟪r,(1+b) • r⟫ = ⟪r,radial c p + radial c q⟫ := by rw [he]
  have hrr : ‖r‖^2 = 5 := hr
  have hp' : ⟪r,radial c p⟫ = 1 := ht p hp
  have hq' : ⟪r,radial c q⟫ = 1 := ht q hq
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hrr,inner_add_right,hp',hq'] at hdot
  have hb : b = -(3/5) := by linarith
  rw [show 1 + b = 2/5 by linarith] at he
  exact ⟨p,q,hp,hq,hp',hb,he⟩

#print axioms last_two
end ContactProofs.PaperA.PairFrame
