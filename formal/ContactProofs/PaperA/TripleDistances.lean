/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TripleProjection
import ContactProofs.PaperA.ProjectionDimension
import ContactProofs.PaperA.Scaled

/-! # Realizing the two distances in the counterexamples -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} {q : ℝ}
namespace TripleScheme
variable (h : TripleScheme H q)
include h

theorem proj_distance {i j : ι} (hn : i ≠ j) :
    (∑ k, (tripleProj H q k i - tripleProj H q k j)^2) = (q-2+H i j)/q := by
  have hq : q ≠ 0 := by linarith [h.lower]
  let P := tripleProj H q
  have he : (∑ k, (P k i - P k j)^2) =
      ∑ k, (P i k * P i k + P j k * P j k - 2 * (P i k * P j k)) := by
    apply sum_congr rfl
    intro k _
    unfold P
    rw [h.proj_symm k i,h.proj_symm k j]
    ring
  unfold P at he
  rw [he,sum_sub_distrib,sum_add_distrib,← mul_sum,h.proj_gram,h.proj_gram,h.proj_gram]
  simp only [tripleProj,Matrix.of_apply,if_true,if_neg (Ne.symm hn),shiftH,h.diag]
  field_simp
  <;> ring

/-- The negative eigenspace realizes the paper's metric in any ambient
dimension at least q(q−1)²/2. -/
theorem realize {d : ℕ} (hd : q*(q-1)^2/2 ≤ d) :
    ∃ x : ι → E d, ∀ i j, i ≠ j → dist (x i) (x j)^2 = 1+H i j/(q-2) := by
  have hq : 0 < q := by linarith [h.lower]
  have hq' : 0 < q-2 := by linarith [h.lower]
  obtain ⟨x,hx⟩ := projection_realization (tripleProj H q) h.proj_idempotent
    (h.proj_trace.trans_le hd)
  refine ⟨fun i => Real.sqrt (q/(q-2)) • x i,fun i j hij => ?_⟩
  rw [dist_eq_norm,← smul_sub,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (by positivity),← dist_eq_norm,hx,h.proj_distance hij]
  field_simp
  <;> ring

theorem two_distances {d : ℕ} (x : ι → E d)
    (hx : ∀ i j, i ≠ j → dist (x i) (x j)^2 = 1+H i j/(q-2))
    (i j : ι) (hij : i ≠ j) :
    1 ≤ dist (x i) (x j) ∧ dist (x i) (x j)^2 < 2 ∧
      (dist (x i) (x j) = 1 ↔ H i j = 0) := by
  have hp : 0 < q-2 := by linarith [h.lower]
  have ha : 0 ≤ H i j := by rcases h.off i j hij with h' | h' <;> linarith
  have hb : H i j ≤ 1 := by rcases h.off i j hij with h' | h' <;> linarith
  have ht : H i j/(q-2) < 1 := (div_lt_one hp).mpr (by linarith [h.lower])
  rw [sep_sq,contact_sq,hx i j hij]
  refine ⟨by linarith [div_nonneg ha hp.le],by linarith,?_⟩
  constructor
  · intro he
    have hz : H i j/(q-2) = 0 := by linarith
    exact (div_eq_zero_iff.mp hz).resolve_right hp.ne'
  · intro he
    rw [he,zero_div,add_zero]

end TripleScheme
#print axioms TripleScheme.realize
#print axioms TripleScheme.two_distances

end ContactProofs.PaperA
