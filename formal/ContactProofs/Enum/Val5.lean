/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.NineLower
import ContactProofs.Enum.S5_14
import ContactProofs.Enum.Last5

/-! # Fourteen points in dimension five -/

namespace ContactProofs.Enum

theorem five_fourteen : IsMaxContacts 5 14 64 := by
  refine ⟨Next.lower5_14, fun e he => ?_⟩
  have := upper_of_nil (d := 5) (n := 14) (K := 26) (fun k hk => by
    rcases Nat.lt_or_ge k 25 with h | h
    · exact listed_nil (m := 66) (Values.deletion_proof 5 14 57 (by decide)
        fun _ he => by
          have := (PaperA.three_all 5 (by decide)).2 he
          simpa [Values.twoDPlusThreeValue] using this) (by simp [Nat.choose]; omega)
    · interval_cases k
      · exact S5_14.t14_25_13
      · exact dead_all S5_14.t14_26_13 (by
          intro G hG
          simp only [S5_14.l14_26_13, List.flatten_cons, List.flatten_nil, List.append_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hG
          rcases hG with rfl | rfl | rfl | rfl | rfl
          · exact dead_g5_0
          · exact dead_g5_1
          · exact dead_g5_2
          · exact dead_g5_3
          · exact dead_g5_4)) e he
  simp [Nat.choose] at this; omega

#print axioms five_fourteen

end ContactProofs.Enum
