/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ExceptionalData

/-! # Integer incidence tests for Lemma `j3:seventh` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

def rawTouch (i j : Fin 12) : Prop := rawSq i.castSucc j.castSucc = 200

instance (i j : Fin 12) : Decidable (rawTouch i j) := by
  unfold rawTouch
  infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem raw_degrees : ∀ i : Fin 12,
    (∑ j, if rawTouch i j then (1:ℕ) else 0) = if i.val < 10 then 8 else 10 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem raw_mixed : ∀ i j : Fin 12, i.val < 10 → 10 ≤ j.val → rawTouch i j := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem raw_triangle : ∀ i j : Fin 12, i ≠ j → ¬ rawTouch i j →
    ∀ k : Fin 12, k ≠ i → k ≠ j → rawTouch i k ∨ rawTouch j k := by
  decide +kernel

#print axioms raw_degrees
#print axioms raw_mixed
#print axioms raw_triangle

end ContactProofs.PaperA
