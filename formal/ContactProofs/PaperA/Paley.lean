/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PaleyCharacter
import ContactProofs.PaperA.SignTables

/-! # Paley's orthogonal sign array for order q+1 -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def paleyEntry (x t : F) : ℤ := quadraticChar F (x-t) - (if t = x then 1 else 0)

def paleyArray : Option F → Option F → ℤ
  | none, _ => 1
  | some _, none => 1
  | some x, some t => paleyEntry x t

theorem paley_sum (hF : ringChar F ≠ 2) (x : F) : ∑ t, paleyEntry x t = -1 := by
  have h := char_translate hF x
  simp only [paleyEntry,sum_sub_distrib,h]
  simp

theorem paley_dot (hF : ringChar F ≠ 2) (hq : Fintype.card F % 4 = 3)
    {x y : F} (hxy : x ≠ y) :
    (∑ t, paleyEntry x t * paleyEntry y t) = -1 := by
  have hns : ¬ IsSquare (-1 : F) := by
    intro h
    exact (FiniteField.isSquare_neg_one_iff.mp h) hq
  have hneg : quadraticChar F (y-x) = -quadraticChar F (x-y) := by
    rw [show y-x = (-1)*(x-y) by ring,map_mul,quadraticChar_neg_one_iff_not_isSquare.mpr hns,
      neg_one_mul]
  have he (t : F) : paleyEntry x t * paleyEntry y t =
      quadraticChar F (x-t) * quadraticChar F (y-t) -
      (if t = y then quadraticChar F (x-y) else 0) -
      (if t = x then quadraticChar F (y-x) else 0) := by
    by_cases ha : t = x
    · subst t
      simp [paleyEntry,hxy]
    by_cases hb : t = y
    · subst t
      simp [paleyEntry,Ne.symm hxy]
    simp [paleyEntry,ha,hb]
  rw [sum_congr rfl (fun i _ => he i),sum_sub_distrib,sum_sub_distrib,
    Fintype.sum_ite_eq',Fintype.sum_ite_eq',char_correlation hF hxy,hneg]
  ring

theorem paley_rows (hF : ringChar F ≠ 2) (hq : Fintype.card F % 4 = 3) :
    SignRows (paleyArray (F := F)) := by
  constructor
  · rintro ( _ | x) ( _ | y)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · by_cases he : x = y
      · subst y
        simp [paleyArray,paleyEntry]
      · simpa [paleyArray,paleyEntry,Ne.symm he] using quadraticChar_dichotomy (sub_ne_zero.mpr he)
  · rintro ( _ | x) ( _ | y) hne
    · exact (hne rfl).elim
    · simp [Fintype.sum_option,paleyArray,paley_sum hF]
    · simp [Fintype.sum_option,paleyArray,paley_sum hF]
    · have hn : x ≠ y := fun he => hne (congrArg some he)
      rw [Fintype.sum_option]
      simp only [paleyArray,one_mul,paley_dot hF hq hn]
      norm_num

theorem ternary_signs (r : ℕ) : SignOrder (3^(2*r+1)+1) (3^(2*r+1)+1) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let F := GaloisField 3 (2*r+1)
  letI : Fintype F := Fintype.ofFinite F
  have hc : Fintype.card F = 3^(2*r+1) := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (2*r+1) (by omega)
  have hF : ringChar F ≠ 2 := by
    rw [ringChar.eq F 3]
    decide
  have hq : Fintype.card F % 4 = 3 := by
    rw [hc,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  exact (paley_rows hF hq).order (by simp [hc]) (by simp [hc])

#print axioms paley_rows
#print axioms ternary_signs

end ContactProofs.PaperA
