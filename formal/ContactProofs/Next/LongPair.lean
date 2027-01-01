/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Heavy
import ContactProofs.Next.Reflection

/-! # Eleven §§1 and 5, long edges in a four-point component -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {S U P : Points}

def LongEdge (P : Points) : Prop := ∃ x ∈ P, ∃ y ∈ P, 2 < sqd x y

theorem heavy_pair_long (hs : Separated P) (hn : P.card = 2)
    (hh : Supercritical (N P) univ) : LongEdge P := by
  obtain ⟨x,y,hne,hp⟩ := card_eq_two.mp hn
  obtain ⟨u,_,hu⟩ := hh
  let f := atPoint u
  have he : (∑ z ∈ P, f z * row P f z) < 0 := by
    rw [← P.sum_attach,attach_eq_univ]
    have h : (fun i : P => f i.val) = u := funext (atPoint_val u)
    simp only [row_matrix]
    change energy (N P) (fun i : P => f i.val) < 0
    rwa [h]
  have hd : 1 ≤ dist x y := hs (by rw [hp]; simp) (by rw [hp]; simp) hne
  refine ⟨x,by rw [hp]; simp,y,by rw [hp]; simp,?_⟩
  by_contra! hle
  unfold sqd at hle
  rw [hp] at he
  simp only [row,sum_insert (show x ∉ ({y} : Points) by simp [hne]),sum_singleton,
    dist_self,dist_comm y x] at he
  have h1 : 0 ≤ (dist x y ^ 2 - 1) * (f x - f y)^2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  have h2 : 0 ≤ (2 - dist x y ^ 2) * ((f x)^2 + (f y)^2) :=
    mul_nonneg (by linarith) (by positivity)
  linarith only [he,h1,h2]

/-- Eleven §5. Four vertices in the heavy part force disjoint long
pairs, directly from the two signs, without ordering a circle. -/
theorem four_long (hs : Separated S) (hn : 7 ≤ S.card) (hu : HeavyPart S U)
    (hc : U.card = 4) :
    ∃ P Q : Points, P ⊆ U ∧ Q ⊆ U ∧ Disjoint P Q ∧ LongEdge P ∧ LongEdge Q := by
  obtain ⟨P,Q,h⟩ := heavy_option hs hn hu
  have sub := union_subset h.left h.right
  have he := card_le_card sub
  rw [card_union_of_disjoint h.disj] at he
  have hl := h.sizeLeft
  have hr := h.sizeRight
  have hall : P ∪ Q = U :=
    eq_of_subset_of_card_le sub (by rw [card_union_of_disjoint h.disj]; omega)
  have hx : Crosses P Q := by
    obtain ⟨a,ha⟩ := h.connectedLeft.1
    obtain ⟨b,hb⟩ := h.connectedRight.1
    have hnot : ¬ U ⊆ Q := fun hh => disjoint_left.mp h.disj ha (hh (h.left ha))
    obtain ⟨x,hx,hxq,y,_,hy,hxy⟩ := hu.linked.2 Q ⟨b,h.right hb,hb⟩ hnot
    exact ⟨x,(mem_union.mp (hall.symm ▸ hx : x ∈ P ∪ Q)).resolve_right hxq,y,hy,hxy⟩
  obtain ⟨_,hp,hq⟩ := h.spectral.resolve_right (fun k => k.1 hx)
  exact ⟨P,Q,h.left,h.right,h.disj,
    heavy_pair_long (Values.sep_sub hs (h.left.trans hu.subset)) (by omega) hp,
    heavy_pair_long (Values.sep_sub hs (h.right.trans hu.subset)) (by omega) hq⟩

#print axioms four_long

end ContactProofs.Next
