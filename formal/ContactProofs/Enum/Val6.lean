/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.NineLower
import ContactProofs.Enum.S6_16

/-! # Sixteen points in dimension six -/

namespace ContactProofs.Enum

theorem six_sixteen : IsMaxContacts 6 16 89 := by
  refine ⟨Next.lower6_16, fun e he => ?_⟩
  have := upper_of_nil (d := 6) (n := 16) (K := 30) (fun k hk => by
    rcases Nat.lt_or_ge k 30 with h | h
    · exact listed_nil (m := 90) (Values.deletion_proof 6 16 79 (by decide)
        fun _ he => by
          have := (PaperA.three_all 6 (by decide)).2 he
          simpa [Values.twoDPlusThreeValue, no_odd] using this) (by simp [Nat.choose]; omega)
    · obtain rfl : k = 30 := by omega
      exact S6_16.t16_30_15) e he
  simp [Nat.choose] at this; omega

#print axioms six_sixteen

end ContactProofs.Enum
