/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TriangleParameters

/-! # Eliminating the conjugate square root in the triangle obstruction -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d m k : ℕ} {b : ℝ}

/-- Rational coefficients in a linear expression in √(d+1). Squaring
it can give a rational number only if the root is rational, provided
both coefficients are nonzero. -/
theorem rational_of_linear_square (a c z : ℚ) (ha : (a:ℝ) ≠ 0) (hc : (c:ℝ) ≠ 0)
    (he : ((a:ℝ) - (c:ℝ)*capRoot d)^2 = (z:ℝ)) : ¬ Irrational (capRoot d) := by
  intro hi
  apply hi
  refine ⟨(a^2+c^2*(d+1)-z)/(2*a*c),?_⟩
  push_cast
  apply (div_eq_iff (by exact mul_ne_zero (mul_ne_zero (by norm_num) ha) hc : (2:ℝ)*a*c ≠ 0)).mpr
  linear_combination he - (c:ℝ)^2 * root_sq d

/-- A polynomial form of the conjugation calculation. Write G=A²-d-1.
After multiplication by 2G the expression R−1 is linear in r. -/
theorem triangle_linear {a r D G b n : ℝ}
    (hD : D = a-r) (hr : r^2 = n+1) (hG : G = a^2-n-1)
    (hb : 2*b*D = n-D^2) :
    2*G*(D+b-1) = (a-2)*G + n*a - (G-n)*r := by
  have he : G = D*(a+r) := by rw [hG,hD]; linear_combination hr
  rw [he]
  rw [hD] at hb ⊢
  linear_combination (a+r)*hb

namespace TriangleData
variable (h : TriangleData d m b)
include h

/-- When the exceptional axes agree, the nonconstant part of the
conjugate does not vanish since A² > 2d+1. -/
theorem rational_same (he : (delta d m + b - 1)^2 = 2*(k : ℝ)) :
    ¬ Irrational (capRoot d) := by
  let a : ℚ := (d:ℚ)+1-2*(m:ℚ)
  let g : ℚ := a^2-d-1
  let p : ℚ := (a-2)*g + d*a
  let c : ℚ := g-d
  have ha : (a:ℝ) = (d:ℝ)+1-2*m := by simp [a]
  have hg : (g:ℝ) = (a:ℝ)^2-d-1 := by simp [g]
  have hp : (p:ℝ) = ((a:ℝ)-2)*g + (d:ℝ)*a := by simp [p]
  have hc : (c:ℝ) = (g:ℝ)-d := by simp [c]
  have hd : delta d m = (a:ℝ)-capRoot d := by rw [ha,delta]; ring
  have hl : 2*capRoot d-1 < (a:ℝ) := by linarith [h.window.1]
  have hr := h.root_large
  have ht : (d:ℝ) < g := by
    have hs : (2*capRoot d-1)^2 ≤ (a:ℝ)^2 :=
      pow_le_pow_left₀ (by linarith) hl.le 2
    nlinarith [root_sq d]
  have hpos : 0 < (p:ℝ) := by
    rw [hp]
    have ha' : 0 < (a:ℝ)-2 := by linarith
    have hg' : 0 < (g:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have ha'' : 0 < (a:ℝ) := by linarith
    positivity
  apply rational_of_linear_square p c (8*(k:ℚ)*g^2) hpos.ne' (by linarith)
  have heq := triangle_linear hd (root_sq d) hg h.relation
  rw [hp,hc,← heq,mul_pow,he]
  push_cast
  ring

/-- With two negative facing signs, the contact equation gives
d/Δ=d/2-k. Thus r itself is rational. -/
theorem rational_two (he : (k:ℝ) + (threshold d-m) + 2*b = m) :
    ¬ Irrational (capRoot d) := by
  have ht : ((d:ℝ)/2-k)*delta d m = d := by
    have hb := h.relation
    rw [threshold_eq] at he
    unfold delta at hb ⊢
    linear_combination hb - ((d:ℝ)+1-capRoot d-2*m)*he
  have hpos : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d by have := h.large; omega)
  have hn : (d:ℝ)/2-k ≠ 0 := by
    intro hz
    rw [hz,zero_mul] at ht
    exact hpos.ne ht
  intro hi
  apply hi
  refine ⟨(d:ℚ)+1-2*m-d/((d:ℚ)/2-k),?_⟩
  push_cast
  have hq : (d:ℝ)/((d:ℝ)/2-k) = delta d m := (div_eq_iff hn).mpr (by rw [mul_comm,ht])
  rw [hq,delta]
  ring

end TriangleData
#print axioms TriangleData.rational_same
#print axioms TriangleData.rational_two

end ContactProofs.PaperA
