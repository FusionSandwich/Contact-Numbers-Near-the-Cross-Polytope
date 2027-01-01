/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FieldPacking
import ContactProofs.PaperA.PowerLimit

/-! # Failure of linear containment along powers of two -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- The field construction meets the strict edge budget in the
chosen ambient dimensions for all q=2^(n+3). -/
theorem power_counterexample (n : ℕ) :
    ViolatesContainment (fieldDim n) (fieldExtra n) := by
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  let F := GaloisField 2 (n+3)
  letI : Fintype F := Fintype.ofFinite F
  have hcard : Fintype.card F = fieldOrder n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 (n+3) (by omega)
  have hq := field_order_ge n
  obtain ⟨hfit,hd,_⟩ := field_fit n
  obtain ⟨X,hn,hs,he,hc⟩ := field_packing F hcard (by omega) hd hfit
  exact ⟨X,hn.trans (field_size n).symm,hs,
    (field_edge_gap n _ he).trans (field_strict n),hc⟩

/-- The counterexample clause. -/
theorem many_counterexamples : ManyCounterexamples := by
  refine ⟨fieldDim,fieldExtra,fun n => ⟨?_,power_counterexample n⟩,extra_tendsto,field_limit⟩
  have := field_order_ge n
  unfold fieldExtra
  omega

#print axioms power_counterexample
#print axioms many_counterexamples

end ContactProofs.PaperA
