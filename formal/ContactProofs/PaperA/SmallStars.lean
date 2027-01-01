/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.DegreeTrim
import ContactProofs.PaperA.ManyLocal
import ContactProofs.PaperA.CenterColumn

/-! # Positive energy on stars of vertices below the second cutoff -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {d K : ℕ} {X W S : Finset (E d)}

theorem star_card (hX : Separated X) (hs : S ⊆ X)
    (hK : ∀ x ∈ S, (neighbors X x).card ≤ K) :
    (closedStar X S).card ≤ S.card*(K+1) := by
  let f := fun x => insert x (neighbors X x)
  have he : closedStar X S ⊆ S.biUnion f := by
    intro y hy
    obtain ⟨hy,x,hx,hn⟩ := mem_filter.mp hy
    refine mem_biUnion.mpr ⟨x,hx,?_⟩
    by_cases h : y = x
    · exact mem_insert.mpr (Or.inl h)
    · refine mem_insert_of_mem (neighbor_mem.mpr ⟨hy,?_⟩)
      rw [dist_comm]
      exact lt_of_le_of_ne (hX hy (hs hx) h) (Ne.symm hn)
  refine (card_le_card he).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _x ∈ S, (K+1) := by
      apply sum_le_sum
      intro x hx
      exact (card_insert_le _ _).trans (Nat.add_le_add_right (hK x hx) _)
    _ = _ := by rw [sum_const,smul_eq_mul]

/-- A column of I−N has no support outside the closed star. This is also
true with a plus sign, which gives the desired estimate of the row norm. -/
theorem star_row_bound (hs : Separated W) (i : W) (ht : S ⊆ W)
    (hp : (1-N S).PosDef) (hi : ∀ j : W, dist j.val i.val ≠ 1 → j.val ∈ S) :
    rowSq (N W) i < 1 := by
  let v : W → ℝ := Pi.single i 1 + (N W).col i
  have hv (j : W) (hj : j.val ∉ S) : v j = 0 := by
    have hd : dist j.val i.val = 1 := by
      by_contra hn
      exact hj (hi j hn)
    have hn : j ≠ i := by
      intro h
      rw [h,dist_self] at hd
      norm_num at hd
    change (Pi.single i (1:ℝ) : W → ℝ) j + N W j i = 0
    simp [Pi.single_eq_of_ne hn,N,hn,hd]
  have hiS := hi i (by simp)
  have hne : v ∘ incl ht ≠ 0 := by
    intro h
    have hh := congrFun h (⟨i.val,hiS⟩ : S)
    change (Pi.single i (1:ℝ) : W → ℝ) i + N W i i = 0 at hh
    simp at hh
  have he : 0 < energy (N W) v := by
    rw [← restrict_energy ht hv]
    simpa [energy] using hp.dotProduct_mulVec_pos hne
  exact sub_pos.mp (he.trans_le (column_energy (N_hermitian W) (N_nonneg W hs) (N_diag W) i))

theorem low_row_norm {j : ℕ} (hX : Separated X) (hn : X.card = 2*d+j)
    (hb : noncontacts X < (j+2)*(d-1)) (hc : ¬ ContainsCross X)
    (hw : W ⊆ X) (hk : ∀ x ∈ W, (neighbors X x).card ≤ K) (hd : (K+1)^2+2 ≤ d)
    (i : W) : rowSq (N W) i < 1 := by
  let S := W.filter fun x => dist x i.val ≠ 1
  have hs : S ⊆ W := filter_subset _ _
  have hu : S ⊆ closedStar X {i.val} := by
    intro y hy
    exact mem_filter.mpr ⟨hw (hs hy),i.val,mem_singleton_self _,(mem_filter.mp hy).2⟩
  have hsize : S.card ≤ K+1 := by
    have hsingle : ({i.val} : Finset (E d)) ⊆ W := singleton_subset_iff.mpr i.property
    have hh := star_card hX (hsingle.trans hw) (fun x hx => hk x (hsingle hx))
    rw [card_singleton,one_mul] at hh
    exact (card_le_card hu).trans hh
  have hl := star_card hX (hs.trans hw) (fun x hx => hk x (hs hx))
  have hcard : (closedStar X S).card + 2 ≤ d := by
    have ha := hl.trans (Nat.mul_le_mul_right _ hsize)
    rw [sq] at hd
    omega
  have hp := many_local hX hn hb hc (hs.trans hw) hcard
  exact star_row_bound (separated_subset hX hw) i hs hp
    (fun a h => mem_filter.mpr ⟨a.property,h⟩)

#print axioms low_row_norm

end ContactProofs.PaperA
