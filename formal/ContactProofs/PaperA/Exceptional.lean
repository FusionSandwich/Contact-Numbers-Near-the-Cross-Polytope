/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Counting
import ContactProofs.PaperA.Scaled
import ContactProofs.PaperA.ExceptionalData

/-! # The exceptional twelve points and the extension in dimension five -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

def exceptionPoint (i : Fin 13) : E 5 :=
  site fun k => (exceptionRows i k : ℝ) / 10

def exceptionSet {n : ℕ} (f : Fin n → Fin 13) : Finset (E 5) :=
  univ.image (fun i => exceptionPoint (f i))

/-- Equation `eq:exception` in the original, unit-contact coordinates. -/
def exceptional : Finset (E 5) := exceptionSet (Fin.castSucc : Fin 12 → Fin 13)

theorem exception_dist (i j : Fin 13) :
    dist (exceptionPoint i) (exceptionPoint j) ^ 2 = (rawSq i j : ℝ) / 200 := by
  unfold exceptionPoint rawSq
  rw [site_dist_sq]
  push_cast
  rw [sum_div, sum_div]
  apply sum_congr rfl
  intro k _
  ring

theorem exception_sep (i j : Fin 13) (hne : i ≠ j) :
    1 ≤ dist (exceptionPoint i) (exceptionPoint j) := by
  rw [sep_sq, exception_dist]
  have h : (200 : ℝ) ≤ rawSq i j := by exact_mod_cast raw_spacing i j hne
  linarith

theorem exception_contact (i j : Fin 13) :
    dist (exceptionPoint i) (exceptionPoint j) = 1 ↔ rawSq i j = 200 := by
  rw [contact_sq, exception_dist, div_eq_iff (by norm_num : (200 : ℝ) ≠ 0), one_mul]
  norm_cast

/-- Transfer of the integer contact counts to the shared contact function. -/
theorem exception_spec {n : ℕ} {f : Fin n → Fin 13} (hf : Function.Injective f) :
    (exceptionSet f).card = n ∧ Separated (exceptionSet f) ∧
      contacts (exceptionSet f) = rawCount f := by
  have h := image_packing (p := fun i => exceptionPoint (f i))
    (fun i j hij => exception_sep _ _ (hf.ne hij))
  refine ⟨?_, h.2, ?_⟩
  · rw [exceptionSet, card_image_of_injective _ h.1, card_univ, Fintype.card_fin]
  · rw [exceptionSet, contacts_image h.1]
    simp only [exception_contact, rawCount]

/-- Table `tab:exception`, the exceptional maximizer candidate. -/
theorem exceptional_spec :
    exceptional.card = 12 ∧ Separated exceptional ∧ contacts exceptional = 50 := by
  have hf : Function.Injective (Fin.castSucc : Fin 12 → Fin 13) := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin 13 => k.val) h)
  have h := exception_spec hf
  rw [raw_twelve] at h
  exact h

theorem exceptional_ten :
    (exceptionSet tenIndex).card = 10 ∧ Separated (exceptionSet tenIndex) ∧
      contacts (exceptionSet tenIndex) = 30 := by
  have hf : Function.Injective tenIndex := by
    intro i j h
    exact Fin.ext (congrArg (fun k : Fin 13 => k.val) h)
  have h := exception_spec hf
  rw [raw_ten] at h
  exact h

/-- In dimension five the extension by the last row realizes 57. -/
theorem lower_five_thirteen : 57 ∈ contactCounts 5 13 := by
  have h := exception_spec (f := id) Function.injective_id
  rw [raw_thirteen] at h
  exact ⟨_, h⟩

#print axioms exceptional_spec
#print axioms lower_five_thirteen

end ContactProofs.PaperA
