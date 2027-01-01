/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S3_10
import ContactProofs.Enum.Dead3
import ContactProofs.Values.Checker

/-! # Ten points in dimension three -/

namespace ContactProofs.Enum

theorem three_ten : IsMaxContacts 3 10 25 := by
  refine ⟨Values.Cert.sound ⟨[2,2,2], 2, [[(0,1),(0,0),(0,0)],[(0,-1),(0,0),(0,0)],[(0,0),(0,1),(0,0)],
    [(0,0),(0,-1),(0,0)],[(0,0),(0,0),(0,1)],[(0,0),(0,0),(0,-1)],[(0,1),(0,1),(0,1)],
    [(0,1),(0,1),(0,-1)],[(0,2),(0,1),(0,0)],[(0,1),(0,2),(0,0)]]⟩ 3 10 25 (by decide +kernel), fun e he => ?_⟩
  have := upper_of_nil (d := 3) (n := 10) (K := 19) (fun k hk => by
    rcases Nat.lt_or_ge k 19 with h | h
    · exact listed_nil (m := 26) (Values.deletion_proof 3 10 21 (by decide)
        fun _ he => three_nine.2 he) (by simp [Nat.choose]; omega)
    · interval_cases k
      · exact dead_all S3_10.t10_19_9 (by
          intro G hG; simp [S3_10.m10_19_9] at hG
          subst hG; exact dead_10)) e he
  simp [Nat.choose] at this; omega

#print axioms three_ten

end ContactProofs.Enum
