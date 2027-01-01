/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.AllStatement
open ContactProofs ContactProofs.PaperA Classical

namespace V6Referee
noncomputable section

def previous (d k : ℕ) : ℕ :=
  match k with
  | 1 => if d = 1 then 2 else if d = 2 then 7 else 2*d^2-d
  | 2 => if d = 1 then 3 else if d = 2 then 9 else 2*d^2+(if Values.OddSquare d then 1 else 0)
  | 3 => if d = 1 then 4 else if d = 2 then 12 else if d = 3 then 21
    else if d = 4 then 37 else if d = 5 then 57 else 2*d^2+d+1+(if Values.OddSquare d then 2 else 0)
  | 4 => if d = 1 then 5 else if d = 2 then 14 else if d = 3 then 25
    else if d = 4 then 42 else if d = 5 then 64 else if d = 6 then 89
    else if d = 7 then 117 else if d = 8 then 150 else 2*d^2+2*d+2+(if Values.OddSquare d then 4 else 0)
  | _ => 0

theorem odd_small {d : ℕ} (hd : 1 ≤ d) (h : d ≤ 10) : Values.OddSquare d ↔ d = 8 := by
  constructor
  · rintro ⟨m,hm,rfl⟩
    have : m < 2 := by nlinarith
    have : m = 1 := by omega
    subst m
    norm_num
  · rintro rfl
    exact ⟨1,le_rfl,rfl⟩

theorem same_table (d k : ℕ) (hd : 1 ≤ d) (hk : 1 ≤ k) (hk4 : k ≤ 4) :
    allValue d k = previous d k := by
  by_cases h : d ≤ 8
  · have he := odd_small hd (show d ≤ 10 by omega)
    interval_cases d <;> interval_cases k <;> norm_num [allValue, previous, ind, he]
  · have h1 : d ≠ 1 := by omega
    have h2 : d ≠ 2 := by omega
    have h3 : d ≠ 3 := by omega
    have h4 : d ≠ 4 := by omega
    have h5 : d ≠ 5 := by omega
    have h6 : d ≠ 6 := by omega
    have h7 : d ≠ 7 := by omega
    have h8 : d ≠ 8 := by omega
    interval_cases k <;> by_cases ho : Values.OddSquare d <;>
      simp [previous, allValue, ind, ho, h1,h2,h3,h4,h5,h6,h7,h8]

def Raw : Prop :=
  ∀ d k : ℕ, 1 ≤ d → 1 ≤ k → k ≤ 4 →
    IsGreatest {e : ℕ | ∃ X : Finset (EuclideanSpace ℝ (Fin d)), X.card = 2*d+k ∧
      (X : Set (EuclideanSpace ℝ (Fin d))).Pairwise (fun x y => 1 ≤ dist x y) ∧
      (X.offDiag.filter fun p => dist p.1 p.2 = 1).card / 2 = e} (previous d k)

theorem scope_iff : AllDimensions ↔ Raw := by
  constructor
  · intro h d k hd hk hk4
    rw [← same_table d k hd hk hk4]
    exact h d k hd hk hk4
  · intro h d k hd hk hk4
    rw [same_table d k hd hk hk4]
    exact h d k hd hk hk4

theorem tables :
    allValue 3 2 = 18 ∧ allValue 9 4 = 182 ∧ allValue 10 4 = 222 := by
  norm_num [allValue, ind, odd_small (d:=3) (by decide) (by decide),
    odd_small (d:=9) (by decide) (by decide), odd_small (d:=10) (by decide) (by decide)]

#print axioms same_table
#print axioms scope_iff
#print axioms tables
end
end V6Referee
