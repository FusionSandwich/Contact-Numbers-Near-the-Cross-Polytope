/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Axes
import ContactProofs.Values.Near

/-! NEAR, Theorem A. Incrementally insert negative poles. -/

open Classical Finset
noncomputable section
namespace ContactProofs.Values

variable {d : ℕ}

theorem bipyramid_proof : Values.bipyramid := by
  intro d hd
  refine ⟨bipyramid_lower hd, ?_⟩
  rintro m ⟨X,hX,_,rfl⟩
  have := cover_bound X
  have h := deficit_eq X
  rw [hX] at h
  omega

def cross (I : Finset (Fin d)) := base d ∪ I.image (fun i => -axis i)

lemma opp_dist (i : Fin d) : 1 < dist (-axis i) (axis i) := by
  have h : dist (-axis i) (axis i) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_neg, inner_neg_left,
      real_inner_self_eq_norm_sq, axis_sq]
    norm_num
  nlinarith [dist_nonneg (x := -axis i) (y := axis i)]

lemma cross_dist {i j : Fin d} (h : i ≠ j) : dist (-axis i) (axis j) = 1 := by
  apply dist_one_of_sq
  rw [dist_eq_norm, norm_sub_sq_real, norm_neg, inner_neg_left,
    other_axis h, axis_sq, axis_sq]
  norm_num

lemma cross_row {i : Fin d} {I : Finset (Fin d)} (hi : i ∉ I)
    {x : E d} (hx : x ∈ cross I) (hne : x ≠ axis i) : dist (-axis i) x = 1 := by
  rcases mem_union.mp hx with hx | hx
  · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact cross_dist (by rintro rfl; contradiction)
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rw [dist_neg_neg]
    exact axis_dist (by rintro rfl; contradiction)

lemma cross_stats (I : Finset (Fin d)) :
    Separated (cross I) ∧ (cross I).card = d + I.card ∧ deficit (cross I) = I.card := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [cross, image_empty, union_empty, card_empty, add_zero]
    exact ⟨clique_sep (clique_base d),card_base d,by
      rw [deficit,clique_count (clique_base d),Nat.sub_self]⟩
  | @insert i I hi ih =>
    obtain ⟨hs,hc,hm⟩ := ih
    have he : cross (insert i I) = insert (-axis i) (cross I) := by
      ext x
      simp only [cross, image_insert, mem_union, mem_insert]
      tauto
    have hx : ∀ x ∈ cross I, 1 ≤ dist (-axis i) x := by
      intro x hx
      by_cases h : x = axis i
      · subst x; exact (opp_dist i).le
      · exact (cross_row hi hx h).ge
    have hf := fresh hx
    have hm' : far (insert (-axis i) (cross I)) (-axis i) = {axis i} := by
      unfold far
      rw [erase_insert hf]
      ext x
      rw [mem_filter,mem_singleton]
      constructor
      · rintro ⟨hx,hne⟩
        by_contra hn
        exact hne (cross_row hi hx hn)
      · rintro rfl
        exact ⟨mem_union_left _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩),ne_of_gt (opp_dist i)⟩
    rw [he, card_insert_of_notMem hi, card_insert_of_notMem hf, hc,
      deficit_erase (mem_insert_self (-axis i) (cross I)), erase_insert hf, hm', hm,
      card_singleton, Nat.add_assoc]
    exact ⟨sep_insert hs hx,rfl,rfl⟩

/-- The truncated cross-polytope misses precisely the k opposite pairs. -/
theorem strip_proof : Values.strip := by
  intro d k hd hk hkd
  obtain ⟨I,_,hI⟩ := take_sites (univ : Finset (Fin d)) (n := k) (by simpa using hkd)
  obtain ⟨hs,hc,hm⟩ := cross_stats I
  rw [hI] at hc hm
  refine ⟨⟨_,hc,hs,?_⟩, ?_⟩
  · have h := deficit_eq (cross I)
    rw [hm,hc] at h
    omega
  · rintro m ⟨X,hX,hsep,rfl⟩
    have := nearClique_proof d (d+k) (by omega) (by omega) X hX hsep
    omega

end ContactProofs.Values
