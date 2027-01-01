/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Hybrid
import ContactProofs.PaperA.HybridWindow
import ContactProofs.PaperA.CapCriterion

/-! # Recovering the two hybrid equations from contact with a cap -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {e : Fin d} {s : Finset (Fin d)} {a u : ℝ}

/-- Unknown height and exceptional coordinate, in the scaled frame of
the hybrid calculation in the section on completions. -/
def profile (e : Fin d) (a u : ℝ) (i : Fin d) := if i = e then u else a

theorem profile_sum (e : Fin d) (a u : ℝ) :
    (∑ i, profile e a u i ^ 2) = ((d : ℝ) - 1) * a ^ 2 + u ^ 2 := by
  calc
    _ = ∑ i : Fin d, (a^2 + if i = e then u^2 - a^2 else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = e <;> simp [profile,hi] <;> ring
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Fintype.sum_ite_eq']
      ring

theorem profile_dot (he : e ∉ s) (a u : ℝ) :
    (∑ i, profile e a u i * capVector s i) =
      capUnit d * (u + ((d : ℝ) - 1 - 2 * s.card) * a) := by
  let c := capUnit d
  calc
    _ = ∑ i : Fin d, (a*c + (if i = e then (u-a)*c else 0) -
                       (if i ∈ s then 2*a*c else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = e
      · subst i
        simp [profile,capVector,he,c] <;> ring
      · by_cases hs : i ∈ s <;> simp [profile,capVector,hi,hs,c] <;> ring
    _ = _ := by
      rw [sum_sub_distrib,sum_add_distrib,Fintype.sum_ite_eq',
        Finset.sum_ite_mem_eq s (fun _ => 2*a*c),sum_const,sum_const,
        card_univ,Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul]
      unfold c
      ring

/-- Necessity of equation (hybrid) from the squared distance to the cap. -/
theorem profile_equations (hd : 1 ≤ d) (he : e ∉ s)
    (hn : (∑ i, profile e a u i ^ 2) = 1 + 2 * a)
    (ht : dist (site (profile e a u)) (cap s) = 1) :
    ((d : ℝ) - 1) * a ^ 2 + u ^ 2 = 1 + 2*a ∧
      u = 1 + (1 - delta d s.card) * a := by
  rw [contact_sq,cap,site_distance,hn,cap_norm hd,profile_dot he] at ht
  refine ⟨(profile_sum e a u).symm.trans hn,?_⟩
  have h : capUnit d * (u + ((d : ℝ) - 1 - 2 * s.card) * a) = a + capUnit d := by
    linarith only [ht]
  have hu := congrArg (fun z : ℝ => (capRoot d - 1) * z) h
  rw [← mul_assoc,mul_comm (capRoot d - 1) (capUnit d),unit_mul hd,one_mul,
    mul_add,mul_comm (capRoot d - 1) (capUnit d),unit_mul hd] at hu
  unfold delta
  linarith only [hu]

/-- Strict inequality on the exceptional coordinate forces the floor
and the nonzero root of equation (hybrid-sol). -/
theorem profile_unique (hd : 5 ≤ d) (he : e ∉ s) (ha : 0 < a) (hu : |u| < a)
    (hn : (∑ i, profile e a u i ^ 2) = 1 + 2 * a)
    (ht : dist (site (profile e a u)) (cap s) = 1) :
    ¬ Values.OddSquare d ∧ s.card = ⌊threshold d⌋₊ ∧
      site (profile e a u) = hybrid e s.card := by
  obtain ⟨heq,hlin⟩ := profile_equations (by omega) he hn ht
  obtain ⟨rfl,rfl⟩ := hybrid_unique (by omega) ha heq hlin
  obtain ⟨ho,hk⟩ := (hybrid_sign_count hd).mp ⟨ha,hu⟩
  exact ⟨ho,hk,rfl⟩

#print axioms profile_equations
#print axioms profile_unique

end ContactProofs.PaperA
