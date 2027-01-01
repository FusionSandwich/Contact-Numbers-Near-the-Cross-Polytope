/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S3_9
import ContactProofs.Enum.Dead3
import ContactProofs.Values.Checker

/-! # Nine points in dimension three -/

namespace ContactProofs.Enum

theorem three_nine : IsMaxContacts 3 9 21 := by
  refine ⟨Values.Cert.sound ⟨[2,2,2], 2, [[(0,1),(0,0),(0,0)],[(0,-1),(0,0),(0,0)],[(0,0),(0,1),(0,0)],
    [(0,0),(0,-1),(0,0)],[(0,0),(0,0),(0,1)],[(0,0),(0,0),(0,-1)],[(0,1),(0,1),(0,1)],
    [(0,1),(0,1),(0,-1)],[(0,2),(0,1),(0,0)]]⟩ 3 9 21 (by decide +kernel), fun e he => ?_⟩
  have := upper_of_nil (d := 3) (n := 9) (K := 14) (fun k hk => by
    rcases Nat.lt_or_ge k 13 with h | h
    · exact listed_nil (m := 23) (Values.deletion_proof 3 9 18 (by decide)
        fun _ he => three_eight.2 he) (by simp [Nat.choose]; omega)
    · interval_cases k
      · exact S3_9.t9_13_8
      · exact dead_all S3_9.t9_14_8 (by
          intro G hG; simp [S3_9.m9_14_8] at hG
          rcases hG with rfl | rfl | rfl
          · exact dead_9a
          · exact dead_9b
          · exact dead_9c)) e he
  simp [Nat.choose] at this; omega

theorem low3_9 {k c : ℕ} (h : k < 15) : Listed 3 9 k c [] :=
  listed_nil (fun _ he => three_nine.2 he) (by simp [Nat.choose]; omega)

#print axioms three_nine

end ContactProofs.Enum
