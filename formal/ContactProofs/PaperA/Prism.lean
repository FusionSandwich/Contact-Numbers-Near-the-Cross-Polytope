/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PrismReflection
import ContactProofs.PaperA.PrismGram

/-! # Lemma `lem:prism` -/

open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

/-- Matching edges are indexed by Fin 3. The same-triangle and matching
products are 1/3, so only the other cross products need upper bounds. -/
def PrismLemma : Prop :=
  ∀ a b : Fin 3 → E 3,
    (∀ i, ‖a i‖ = 1) → (∀ i, ‖b i‖ = 1) →
    (∀ i j, i ≠ j → ⟪a i,a j⟫ = 1/3) →
    (∀ i j, i ≠ j → ⟪b i,b j⟫ = 1/3) →
    (∀ i, ⟪a i,b i⟫ = 1/3) → (∀ i j, ⟪a i,b j⟫ ≤ 1/3) → False

/-- The face equations make the three differences of matched chords
parallel to the corresponding pair sums. Independence makes all three
chords equal and perpendicular to a basis. -/
theorem prism_lemma : PrismLemma := by
  intro a b ha hb haa hbb hab hle
  let s := fun i => a i + b i
  let t := fun i => a i - b i
  have h1 (i) : ⟪a i,a i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,ha,one_pow]
  have h2 (i) : ⟪b i,b i⟫ = 1 := by rw [real_inner_self_eq_norm_sq,hb,one_pow]
  have hs (i) : ⟪s i,s i⟫ = 8/3 := by
    simp only [s,inner_add_left,inner_add_right,h1,h2,real_inner_comm (a i) (b i),hab]
    norm_num
  have ht (i) : ⟪t i,s i⟫ = 0 := by
    simp only [s,t,inner_sub_left,inner_add_right,h1,h2,real_inner_comm (a i) (b i)]
    ring
  have face (i j : Fin 3) (hne : i ≠ j) :
      0 ≤ ⟪s i,s j⟫ ∧ ⟪s i,s j⟫ < 4/3 ∧
      ∃ r : ℝ, t i - t j = r • (s i + s j) :=
    prism_face _ _ _ _ (h1 i) (h2 i) (h1 j) (h2 j) (hab i) (hab j)
      (haa i j hne) (hbb i j hne) (hle i j) (hle j i)
  obtain ⟨h01,h01',r,hr⟩ := face 0 1 (by decide)
  obtain ⟨h12,h12',q,hq⟩ := face 1 2 (by decide)
  obtain ⟨h20,h20',u,hu⟩ := face 2 0 (by decide)
  have hi := prism_independent _ _ _ (hs 0) (hs 1) (hs 2) h01 h01' h12 h12' h20 h20'
  have he : (r+u) • s 0 + (q+r) • s 1 + (u+q) • s 2 = 0 := by
    calc
      _ = r • (s 0+s 1) + q • (s 1+s 2) + u • (s 2+s 0) := by module
      _ = _ := by rw [← hr,← hq,← hu]; abel
  obtain ⟨h₁,h₂,h₃⟩ := hi _ _ _ he
  have h01t : t 0 = t 1 := sub_eq_zero.mp (by rw [hr,show r = 0 by linarith,zero_smul])
  have h20t : t 2 = t 0 := sub_eq_zero.mp (by rw [hu,show u = 0 by linarith,zero_smul])
  have hz := prism_perp hi (ht 0) (by rw [h01t]; exact ht 1) (by rw [← h20t]; exact ht 2)
  have heq : a 0 = b 0 := sub_eq_zero.mp hz
  have h := hab 0
  rw [heq,h2] at h
  norm_num at h

#print axioms prism_lemma
end ContactProofs.PaperA
