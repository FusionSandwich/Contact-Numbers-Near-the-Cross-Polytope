/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SignLengths
import ContactProofs.PaperA.Paley

/-! # Concatenating the two square sign arrays -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

theorem sign_order (n k : ℕ) (hk : 2*n^2 ≤ k) : SignOrder n (4*k) := by
  by_cases hn : n ≤ 4
  · have h4 : SignOrder n 4 := (binary_signs 2).restrict hn
    rw [mul_comm]
    exact h4.multiple k
  have h5 : 5 ≤ n := by omega
  obtain ⟨u,hua,hub⟩ := binary_length h5
  obtain ⟨v,hva,hvb⟩ := ternary_length h5
  obtain ⟨b,he,hb⟩ := ternary_odd v
  rw [he] at hva hvb
  have ht := ternary_signs v
  rw [he] at ht
  have h₂ := binary_signs (2+u)
  rw [pow_add,show (2:ℕ)^2 = 4 by decide] at h₂
  have hc : Nat.Coprime (2^u) b := (Nat.coprime_two_left.mpr hb).pow_left u
  have hfit : 2^u*b ≤ k := by
    have h := Nat.mul_le_mul hub hvb
    nlinarith
  exact sign_concatenate (h₂.restrict hua) (ht.restrict hva) (by omega) (by omega) hc hfit

#print axioms sign_order

end ContactProofs.PaperA
