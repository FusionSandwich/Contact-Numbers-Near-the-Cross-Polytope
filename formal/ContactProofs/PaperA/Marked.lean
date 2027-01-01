/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Caps

/-! # Scaled words with a single marked position -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- An ordinary sign word with one exceptional coordinate. -/
def markedWord (e : Fin d) (s : Finset (Fin d)) (t u : ℝ) (i : Fin d) :=
  if i = e then u else if i ∈ s then -t else t


variable {d : ℕ}

/-- Sum of squares and number of saturated coordinates. -/
theorem marked_sum (e : Fin d) (s : Finset (Fin d)) (t u : ℝ) :
    (∑ i, markedWord e s t u i ^ 2) = ((d:ℝ)-1)*t^2 + u^2 := by
  calc
    _ = ∑ i : Fin d, (t^2 + if i = e then u^2-t^2 else 0) := by
      apply sum_congr rfl
      intro i _
      by_cases h : i = e <;> by_cases h' : i ∈ s <;> simp [markedWord,h,h'] <;> ring
    _ = _ := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Fintype.sum_ite_eq']
      ring

/-- The last j positions carry distinct marks. All signs in those positions
are positive, so the two corrections have the same cost. -/
theorem distinct_marks {e f : Fin d} (hne : e ≠ f) {s r : Finset (Fin d)}
    (hes : e ∉ s) (her : e ∉ r) (hfs : f ∉ s) (hfr : f ∉ r) (t u : ℝ) :
    (∑ i, (markedWord e s t u i - markedWord f r t u i)^2) =
      4*(hamming s r:ℝ)*t^2 + 2*(u-t)^2 := by
  let D := (s \ r) ∪ (r \ s)
  calc
    _ = ∑ i : Fin d, ((if i ∈ D then 4*t^2 else 0) + (if i = e then (u-t)^2 else 0)
        + (if i = f then (u-t)^2 else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases hi : i = e
      · subst i; simp [D,markedWord,hes,her,hne]
      by_cases hj : i = f
      · subst i; simp [D,markedWord,hfs,hfr,Ne.symm hne] <;> ring
      by_cases ha : i ∈ s <;> by_cases hb : i ∈ r <;>
        simp [D,markedWord,hi,hj,ha,hb] <;> ring
    _ = _ := by
      rw [sum_add_distrib,sum_add_distrib,Fintype.sum_ite_eq',Fintype.sum_ite_eq',← sum_filter]
      have he : univ.filter (fun i => i ∈ D) = D := by ext; simp
      rw [he,sum_const,nsmul_eq_mul]
      change (D.card:ℝ) * (4*t^2) + (u-t)^2 + (u-t)^2 =
        4*(D.card:ℝ)*t^2 + 2*(u-t)^2
      ring

#print axioms distinct_marks

end ContactProofs.PaperA
