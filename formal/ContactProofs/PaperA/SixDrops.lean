/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FinalWidth

/-! # Sharp drops for the width-two row in dimension six -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

section
variable {d w m n : ℕ} {X : Finset (E d)}

theorem Pruned.Next.step_four {P : Pruned X w m} {Q : Pruned X w n}
    (h : P.Next Q) (hn : d+5 ≤ P.S.card) (k : ℕ)
    (hb : P.B.card < 2*(k+2)) (he : Q.B.card + k ≤ noncontacts Q.B) :
    P.B.card + (k+3) ≤ noncontacts P.B := by
  obtain ⟨v,hv,_,_,hm,hl⟩ := h
  obtain ⟨x,hx,h3,h4,_⟩ := P.del.pick hn
  have hm' := hm x hx
  change 3 ≤ (neighbors P.B x).card at h3
  change 3*P.B.card < 2*noncontacts P.B → 4 ≤ (neighbors P.B x).card at h4
  have ht : P.B.card + (k+2) ≤ noncontacts P.B := by omega
  have := h4 (by omega)
  omega

end

namespace FinalStage
variable {X : Finset (E 6)} (F : FinalStage X)

theorem six_early : F.A.Next F.P := by
  rcases F.earlier with h|⟨L,h,_⟩
  · exact h
  · obtain ⟨v,hv,he,_⟩ := h
    have hn := L.size
    rw [he,card_erase_of_mem (central_sub _ _ hv),F.A.size] at hn
    omega

theorem six_drops (hw : F.w = 2) (he : noncontacts F.Q.B = F.Q.B.card+6) :
    noncontacts F.P.B = F.P.B.card+9 ∧
    noncontacts F.A.B = F.A.B.card+12 ∧
    ∀ x ∈ F.A.B, (neighbors F.A.B x).card ≤ 4 := by
  have hP : F.P.B.card+F.w ≤ 6+3+5 := F.P.order
  have hA : F.A.B.card+F.w ≤ 6+3+6 := F.A.order
  have hm := F.pq.step_four (by rw [F.P.size]; decide) 6 (by omega) he.ge
  have hh := F.six_early.step_four (by rw [F.A.size]; decide) 9 (by omega) hm
  have hU : noncontacts F.A.B ≤ F.A.B.card + pruningBound 6 F.w 6 := F.A.edges
  rw [show pruningBound 6 F.w 6 = 12 by rw [hw]; decide] at hU
  obtain ⟨v,_,_,_,hmax,hlim⟩ := F.six_early
  obtain ⟨x,hx,h3,h4,_⟩ := F.A.del.pick (by rw [F.A.size]; decide)
  change 3*F.A.B.card < 2*noncontacts F.A.B → 4 ≤ (neighbors F.A.B x).card at h4
  have hv := (h4 (by omega)).trans (hmax x hx)
  refine ⟨by omega,by omega,?_⟩
  intro y hy
  exact (hmax y hy).trans (by omega)

theorem six_graph (hw : F.w = 2) (he : noncontacts F.Q.B = F.Q.B.card+6) :
    F.A.U.card = 13 ∧ noncontacts F.A.U = 25 ∧ noncontacts X = 25 ∧
    12 ≤ F.A.B.card ∧ noncontacts F.A.B = F.A.B.card+12 ∧
    ∀ x ∈ F.A.B, (neighbors F.A.B x).card ≤ 4 := by
  obtain ⟨_,he',hdeg⟩ := F.six_drops hw he
  have hn := F.width
  rw [F.size] at hn
  have hm : noncontacts F.A.B + F.A.U.card ≤ noncontacts F.A.U + F.A.B.card :=
    F.root_heavy.linked.cycle_mono F.A.del.family.subset F.A.del.family.nonempty
  have hu := noncontacts_mono F.root_heavy.subset
  have hh := F.sparse.1
  have hl : (∑ x ∈ F.A.B, (neighbors F.A.B x).card) ≤ ∑ _x ∈ F.A.B, 4 :=
    sum_le_sum hdeg
  rw [degree_handshake (show Separated F.A.B from F.A.del.central_sep),sum_const,
    smul_eq_mul] at hl
  exact ⟨by omega,by omega,by omega,by omega,he',hdeg⟩

end FinalStage
#print axioms FinalStage.six_graph

end ContactProofs.PaperA
