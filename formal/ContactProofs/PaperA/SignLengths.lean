/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SignTables

/-! # Admissible coprime block lengths for the sign-word lemma -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {n a b k : ℕ}

theorem binary_length (hn : 5 ≤ n) :
    ∃ u : ℕ, n ≤ 4*2^u ∧ 4*2^u ≤ 2*n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1,by decide,by decide⟩
  | succ n hn ih =>
    obtain ⟨u,hl,hu⟩ := ih
    by_cases h : n = 4*2^u
    · exact ⟨u+1,by rw [pow_succ]; omega,by rw [pow_succ]; omega⟩
    · exact ⟨u,by omega,by omega⟩

theorem ternary_length (hn : 5 ≤ n) :
    ∃ v : ℕ, n ≤ 3^(2*v+1)+1 ∧ 3^(2*v+1)+1 ≤ 9*n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1,by decide,by decide⟩
  | succ n hn ih =>
    obtain ⟨v,hl,hu⟩ := ih
    by_cases h : n = 3^(2*v+1)+1
    · have he : 3^(2*(v+1)+1) = 3^(2*v+1)*9 := by
        rw [show 2*(v+1)+1 = 2*v+1+2 by omega,pow_add]
        norm_num
      exact ⟨v+1,by rw [he]; omega,by rw [he]; omega⟩
    · exact ⟨v,by omega,by omega⟩

theorem ternary_odd (v : ℕ) : ∃ b : ℕ, 3^(2*v+1)+1 = 4*b ∧ Odd b := by
  have he : 3^(2*v+1) % 8 = 3 := by
    rw [pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  exact ⟨2*(3^(2*v+1)/8)+1,by omega,⟨_,rfl⟩⟩

theorem SignOrder.restrict {m : ℕ} (h : SignOrder m k) (hn : n ≤ m) : SignOrder n k := by
  obtain ⟨A,hA⟩ := h
  exact hA.order (by simpa using hn) (by simp)

/-- Concatenation realizes every length in the additive monoid spanned by
the two block orders. Apply the two-generator Frobenius formula. -/
theorem sign_concatenate (ha : SignOrder n (4*a)) (hb : SignOrder n (4*b))
    (ha' : 1 < a) (hb' : 1 < b) (hc : Nat.Coprime a b) (hk : a*b ≤ k) :
    SignOrder n (4*k) := by
  have hp : 0 < a*b := Nat.mul_pos (by omega) (by omega)
  have hm := (frobeniusNumber_iff.mp (frobeniusNumber_pair hc ha' hb')).2 k (by omega)
  let M : AddSubmonoid ℕ := {
    carrier := {l | SignOrder n (4*l)}
    zero_mem' := by change SignOrder n (4*0); rw [mul_zero]; exact SignOrder.zero _
    add_mem' := by
      intro i j hi hj
      change SignOrder n (4*i) at hi
      change SignOrder n (4*j) at hj
      change SignOrder n (4*(i+j))
      rw [Nat.mul_add]
      exact hi.add hj }
  have hsub : ({a,b} : Set ℕ) ⊆ M := by
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  exact (AddSubmonoid.closure_le.mpr hsub) hm

#print axioms sign_concatenate
#print axioms ternary_odd

end ContactProofs.PaperA
