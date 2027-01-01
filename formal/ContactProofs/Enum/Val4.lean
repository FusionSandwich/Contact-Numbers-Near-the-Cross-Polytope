/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.NineLower
import ContactProofs.Enum.S4_12

/-! # Twelve points in dimension four -/

namespace ContactProofs.Enum

theorem four_twelve : IsMaxContacts 4 12 42 := by
  refine ⟨Next.lower4_12, fun e he => ?_⟩
  have := upper_of_nil (d := 4) (n := 12) (K := 23) (fun k hk => by
    rcases Nat.lt_or_ge k 22 with h | h
    · exact listed_nil (m := 44) (Values.deletion_proof 4 12 37 (by decide)
        fun _ he => PaperA.four_eleven.2 he) (by simp [Nat.choose]; omega)
    · interval_cases k
      · exact S4_12.t12_22_11
      · exact dead_all S4_12.t12_23_11 (by
          intro G hG
          simp only [S4_12.l12_23_11, List.flatten_cons, List.flatten_nil, List.append_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hG
          subst hG
          exact dead_g4)) e he
  simp [Nat.choose] at this; omega

#print axioms four_twelve

end ContactProofs.Enum
