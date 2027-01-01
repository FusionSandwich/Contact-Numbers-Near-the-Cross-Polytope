/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TripleDistances
import ContactProofs.PaperA.ExceptionalCore
import ContactProofs.PaperA.GraphDegrees

/-! # Counting the counterexample's noncontacts and excluding a core -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℝ} {q : ℝ} {d : ℕ}

theorem no_core_of_short (hd : 1 ≤ d) {X : Finset (E d)}
    (h : ∀ x ∈ X, ∀ y ∈ X, dist x y ^ 2 < 2) : ¬ ContainsCross X := by
  rintro ⟨f,hf⟩
  let i : Fin d := ⟨0,hd⟩
  have hi : axis i ∈ cross d := mem_cross.mpr ⟨i,Or.inl rfl⟩
  obtain ⟨y,hy,he⟩ := cross_opposite hi
  have ht := h _ (hf (mem_image_of_mem f hi)) _ (hf (mem_image_of_mem f hy))
  rw [f.isometry.dist_eq,he] at ht
  exact lt_irrefl _ ht

namespace TripleScheme
variable (h : TripleScheme H q)
include h

theorem noncontact_row (x : ι → E d)
    (hx : ∀ i j, i ≠ j → dist (x i) (x j)^2 = 1+H i j/(q-2))
    (hi : Function.Injective x) (i : ι) :
    ((neighbors (univ.image x) (x i)).card : ℝ) = q^2+q-2 := by
  have he (j : ι) : (if 1 < dist (x i) (x j) then (1 : ℝ) else 0) =
      H i j - (if j = i then 2 else 0) := by
    by_cases hij : i = j
    · subst j
      simp [h.diag]
    rw [if_neg (Ne.symm hij),sub_zero]
    obtain ⟨hl,_,hc⟩ := h.two_distances x hx i j hij
    rcases h.off _ _ hij with hz | ho
    · rw [hc.mpr hz,hz,if_neg (lt_irrefl _)]
    · have hne : dist (x i) (x j) ≠ 1 := fun ht => one_ne_zero (ho.symm.trans (hc.mp ht))
      rw [if_pos (hl.lt_of_ne (Ne.symm hne)),ho]
  calc
    _ = ∑ y ∈ univ.image x, if 1 < dist (x i) y then (1 : ℝ) else 0 := by
      simp [neighbors]
    _ = _ := by
      rw [sum_image hi.injOn]
      simp only [he,sum_sub_distrib,h.row,Fintype.sum_ite_eq']

/-- The two distances give exactly the predicted number of noncontacts. -/
theorem packing (hd : q*(q-1)^2/2 ≤ d) (hd1 : 1 ≤ d) :
    ∃ X : Finset (E d), (X.card : ℝ) = q^3 ∧ Separated X ∧
      2 * (noncontacts X : ℝ) = q^3*(q^2+q-2) ∧ ¬ ContainsCross X := by
  obtain ⟨x,hx⟩ := h.realize hd
  obtain ⟨hi,hs⟩ := image_packing (p := x) (fun i j hij => (h.two_distances x hx i j hij).1)
  let X := univ.image x
  have hn : (X.card : ℝ) = q^3 := by
    unfold X
    rw [card_image_of_injective _ hi,card_univ,h.size]
  refine ⟨X,hn,hs,?_,no_core_of_short hd1 ?_⟩
  · have he := congrArg (fun n : ℕ => (n : ℝ)) (degree_handshake hs)
    push_cast at he
    rw [← he,sum_image hi.injOn]
    simp only [h.noncontact_row x hx hi,sum_const,nsmul_eq_mul,card_univ,h.size]
  · intro u hu v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    by_cases he : i = j
    · subst j; norm_num
    · exact (h.two_distances x hx i j he).2.1

end TripleScheme
#print axioms no_core_of_short
#print axioms TripleScheme.packing

end ContactProofs.PaperA
