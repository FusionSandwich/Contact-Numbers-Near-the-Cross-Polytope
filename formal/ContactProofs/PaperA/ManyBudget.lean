/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Extract

/-! # Local extraction in the general range -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d j : ℕ} {X Y : Finset (E d)}

/-- The edge budget between the two roots j+1 and d−2. -/
theorem many_budget_interval {i a : ℕ} (hi : j+1 ≤ i) (hs : i+2 ≤ d)
    (ha : 2*d+j-i-d ≤ a) : (j+2)*(d-1) ≤ (i+1)*a := by
  have hu : d+j ≤ a+i := by omega
  have h₁ := Nat.mul_le_mul_left (i+1) hu
  have h₃ : (i-(j+1))*(i+2) ≤ (i-(j+1))*d := Nat.mul_le_mul_left _ hs
  have he : i-(j+1)+(j+1) = i := Nat.sub_add_cancel hi
  have h₄ : d-1+1 = d := by omega
  generalize i-(j+1) = k at h₃ he
  generalize d-1 = m at h₄ ⊢
  have h₅ := congrArg (fun n : ℕ => n*(i+2)) he
  have h₆ := congrArg (fun n : ℕ => n*d) he
  have h₇ := congrArg (fun n : ℕ => (j+2)*n) h₄
  nlinarith only [h₁,h₃,h₅,h₆,h₇]

/-- In the absence of a core, deleting at most d−2 vertices always
leaves a supercritical component. -/
theorem many_supercritical (hX : Separated X) (hn : X.card = 2*d+j)
    (hb : noncontacts X < (j+2)*(d-1)) (hc : ¬ ContainsCross X)
    (hy : Y ⊆ X) (hs : d+j+2 ≤ Y.card) :
    ∃ C ∈ components (N Y), Supercritical (N Y) C := by
  by_contra! h
  obtain ⟨c,he⟩ := extract hX hy (by omega) h
  unfold Extraction at he
  try dsimp only at he
  obtain ⟨_,_,hlo,hhi,ha,_,hcost,hbase,hfull⟩ := he
  let i := X.card - (sphereSlice X c).card
  have h₁ : j ≤ i := by unfold i; omega
  have hcard := card_le_card hy
  have h₂ : i + 2 ≤ d := by unfold i; omega
  by_cases heq : j = i
  · apply hc
    exact (containsCross_iff X).mpr ⟨_,slice_subset X c,hfull (by unfold i at heq; omega)⟩
  · have h₃ : j+1 ≤ i := by omega
    rw [hn] at ha
    have hbound := many_budget_interval h₃ h₂
      (a := (criticalParts (N (sphereSlice X c))).card) (by
        unfold i
        rw [hn]
        exact ha)
    exact hb.not_ge (hbound.trans (hbase.trans hcost))

#print axioms many_budget_interval
#print axioms many_supercritical

end ContactProofs.PaperA
