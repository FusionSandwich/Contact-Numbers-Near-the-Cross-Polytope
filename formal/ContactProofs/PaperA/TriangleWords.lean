/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TriangleOrientation

/-! # Counting disagreements away from the two exceptional positions -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

theorem ordinary_cost {x y t : ℝ} (hx : x = -t ∨ x = t) (hy : y = -t ∨ y = t) :
    (x-y)^2 = if x ≠ y then 4*t^2 else 0 := by
  by_cases he : x = y
  · rw [he]; simp
  rw [if_pos he]
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact (he rfl).elim | ring

theorem word_cost (e f : Fin d) (s r : Finset (Fin d)) (t u : ℝ) :
    let x := markedWord e s t u
    let y := markedWord f r t u
    ∃ k : ℕ, (∑ i, (x i-y i)^2) = 4*(k:ℝ)*t^2 + (u-y e)^2 + (x f-u)^2 := by
  let x := markedWord e s t u
  let y := markedWord f r t u
  let D := univ.filter (fun i => i ≠ e ∧ i ≠ f ∧ x i ≠ y i)
  have hx : x e = u := by simp [x,markedWord]
  have hy : y f = u := by simp [y,markedWord]
  have h (i : Fin d) : (x i-y i)^2 =
      (if i ∈ D then 4*t^2 else 0) + (if i = e then (u-y e)^2 else 0) +
        (if i = f then (x f-u)^2 else 0) := by
    by_cases hi : i = e
    · subst i
      by_cases he : e = f
      · subst f; simp [D,hx,hy]
      · simp [D,hx,he]
    by_cases hj : i = f
    · subst i; simp [D,hy,hi]
    have ha : x i = -t ∨ x i = t := by
      unfold x markedWord
      rw [if_neg hi]
      split <;> simp
    have hb : y i = -t ∨ y i = t := by
      unfold y markedWord
      rw [if_neg hj]
      split <;> simp
    simpa [D,hi,hj] using ordinary_cost ha hb
  refine ⟨D.card,?_⟩
  change (∑ i, (x i-y i)^2) = 4*(D.card:ℝ)*t^2 + (u-y e)^2 + (x f-u)^2
  rw [sum_congr rfl (fun i _ => h i),sum_add_distrib,sum_add_distrib,
    Fintype.sum_ite_eq',Fintype.sum_ite_eq',← sum_filter]
  have hD : univ.filter (fun i => i ∈ D) = D := by ext; simp
  rw [hD,sum_const,nsmul_eq_mul]
  ring

/-- The two exceptional positions contribute according to the number
of negative facing signs, which can be 0, 1 or 2. -/
theorem marked_cost (e f : Fin d) (s r : Finset (Fin d)) (t u : ℝ) :
    ∃ k : ℕ,
      let a := ∑ i, (markedWord e s t u i-markedWord f r t u i)^2
      a = 4*(k:ℝ)*t^2 ∨ ∃ z : ℕ, z ≤ 2 ∧
        a = 4*(k:ℝ)*t^2 + 2*(u-t)^2 + 4*(z:ℝ)*t*u := by
  obtain ⟨k,hk⟩ := word_cost e f s r t u
  refine ⟨k,?_⟩
  by_cases he : e = f
  · subst f
    left
    simpa [markedWord] using hk
  · right
    refine ⟨(if e ∈ r then 1 else 0) + (if f ∈ s then 1 else 0),?_,?_⟩
    · split <;> split <;> omega
    · change (∑ i, (markedWord e s t u i-markedWord f r t u i)^2) = _
      rw [hk]
      by_cases ha : e ∈ r <;> by_cases hb : f ∈ s <;>
        simp [markedWord,he,Ne.symm he,ha,hb] <;> ring

#print axioms word_cost
#print axioms marked_cost

end ContactProofs.PaperA
