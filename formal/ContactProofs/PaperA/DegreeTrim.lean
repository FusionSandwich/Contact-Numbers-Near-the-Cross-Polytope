/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.GraphDegrees

/-! # Trimming the original high-degree vertices -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d L j : ℕ} {X Y : Finset (E d)}

/-- Both cutoffs in the general proof refer to degrees in X. -/
def trimDegree (X : Finset (E d)) (D : ℝ) :=
  X.filter fun x => ((neighbors X x).card : ℝ) ≤ D

theorem trim_subset (X : Finset (E d)) (D : ℝ) : trimDegree X D ⊆ X :=
  filter_subset _ _

theorem trim_mono (X : Finset (E d)) {a b : ℝ} (h : a ≤ b) : trimDegree X a ⊆ trimDegree X b :=
  fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans h⟩

theorem original_degree_sum (hX : Separated X) (hn : X.card = 2*d+j)
    (he : noncontacts X < L*(d-1)) :
    (∑ x ∈ X, ((neighbors X x).card : ℝ)) ≤ X.card*(L:ℝ) := by
  have hl : 2*(d-1) ≤ X.card := by omega
  have h : (∑ x ∈ X, (neighbors X x).card) ≤ X.card*L := by
    rw [degree_handshake hX]
    nlinarith [Nat.mul_le_mul_right L hl]
  exact_mod_cast h

theorem trim_loss (hX : Separated X) (hn : X.card = 2*d+j)
    (he : noncontacts X < L*(d-1)) (D : ℝ) :
    ((X \ trimDegree X D).card:ℝ)*D ≤ X.card*(L:ℝ) := by
  refine le_trans ?_ (original_degree_sum hX hn he)
  calc
    _ = ∑ _x ∈ X \ trimDegree X D, D := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ X \ trimDegree X D, ((neighbors X x).card:ℝ) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hx
      exact (lt_of_not_ge (fun h => hb (mem_filter.mpr ⟨ha,h⟩))).le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)

theorem retained_degree_sum (hX : Separated X) (hn : X.card = 2*d+j)
    (he : noncontacts X < L*(d-1)) (hy : Y ⊆ X) :
    (∑ i : Y, ((neighbors X i.val).card:ℝ)) ≤ X.card*(L:ℝ) := by
  have hh : (∑ x ∈ Y, ((neighbors X x).card:ℝ)) ≤ X.card*(L:ℝ) :=
    (sum_le_sum_of_subset_of_nonneg hy (fun _ _ _ => by positivity)).trans
      (original_degree_sum hX hn he)
  rw [← Finset.sum_attach] at hh
  exact hh

theorem retained_support (hy : Y ⊆ X) (hs : Separated Y) (i : Y) :
    ∃ S : Finset Y, (S.card:ℝ) ≤ (neighbors X i.val).card ∧ ∀ j ∉ S, N Y i j = 0 := by
  let S := univ.filter (fun j : Y => 0 < N Y i j)
  have hsub : S.image Subtype.val ⊆ neighbors X i.val := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact neighbor_mem.mpr ⟨hy j.property,(N_pos_iff Y i j).mp (mem_filter.mp hj).2⟩
  have h := card_le_card hsub
  rw [card_image_of_injective _ Subtype.val_injective] at h
  refine ⟨S,by exact_mod_cast h,fun j hj => ?_⟩
  exact le_antisymm (le_of_not_gt fun hp => hj (mem_filter.mpr ⟨mem_univ _,hp⟩))
    (N_nonneg Y hs i j)

#print axioms trim_loss
#print axioms retained_support

end ContactProofs.PaperA
