/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S3_8
import ContactProofs.Enum.Dead3
import ContactProofs.Values.Checker

/-! # Eight points in dimension three -/

namespace ContactProofs.Enum

theorem three_eight : IsMaxContacts 3 8 18 := by
  refine ⟨Values.Cert.sound ⟨[2,2,2], 2, [[(0,1),(0,0),(0,0)],[(0,-1),(0,0),(0,0)],[(0,0),(0,1),(0,0)],
    [(0,0),(0,-1),(0,0)],[(0,0),(0,0),(0,1)],[(0,0),(0,0),(0,-1)],[(0,1),(0,1),(0,1)],
    [(0,1),(0,1),(0,-1)]]⟩ 3 8 18 (by decide +kernel), fun e he => ?_⟩
  have := upper_of_nil (d := 3) (n := 8) (K := 9) (fun k hk => by
    rcases Nat.lt_or_ge k 8 with h | h
    · exact listed_nil (m := 20) (Values.deletion_proof 3 8 15 (by decide)
        fun _ he => (PaperA.first_value (d := 3) (by decide)).2 he) (by simp [Nat.choose]; omega)
    · interval_cases k
      · exact S3_8.t8_8_7
      · exact dead_all S3_8.t8_9_7 (by
          intro G hG; simp [S3_8.m8_9_7] at hG
          subst hG; exact dead_8)) e he
  simp [Nat.choose] at this; omega

theorem low3_8 {k c : ℕ} (h : k < 10) : Listed 3 8 k c [] :=
  listed_nil (fun _ he => three_eight.2 he) (by simp [Nat.choose]; omega)

#print axioms three_eight

end ContactProofs.Enum
