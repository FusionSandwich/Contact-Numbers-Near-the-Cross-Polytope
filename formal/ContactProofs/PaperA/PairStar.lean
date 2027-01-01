/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairStarCard

/-! # Completing the star under the matching -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d K : ℕ} {X W : Finset (E d)}

/-- The closed star of the block, enlarged by mates of its vertices.
For a genuine pair, the two endpoints occur in both sets. Every point
of their union has a neighbor there, so the weaker bound |S| K already
suffices for the constant in Corollary `cor:j`. -/
theorem completed_star (hX : Separated X) (hw : W ⊆ X)
    (hk : ∀ z ∈ W, (neighbors X z).card ≤ K) (hK : 3 ≤ K) (hd : 4*K^2 ≤ d)
    (f : E d → E d) (hf : ∀ x ∈ W, f x ∈ W)
    (hi : ∀ x ∈ W, f (f x) = x) (he : ∀ x ∈ W, dist x (f x) ≠ 1)
    {x : E d} (hx : x ∈ W) :
    ∃ S ⊆ W, closedStar W {x,f x} ⊆ S ∧ (∀ z ∈ S, f z ∈ S) ∧
      (closedStar X S).card + 2 ≤ d := by
  let L := closedStar W {x,f x}
  let S := L ∪ L.image f
  have hl : L ⊆ W := filter_subset _ _
  have hl' : L ⊆ S := subset_union_left
  have hs : S ⊆ W := by
    intro z hz
    rcases mem_union.mp hz with h|h
    · exact hl h
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact hf u (hl hu)
  have hc (z) (hz : z ∈ S) : f z ∈ S := by
    rcases mem_union.mp hz with h|h
    · exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      rw [hi u (hl hu)]
      exact hl' hu
  refine ⟨S,hs,hl',hc,?_⟩
  have hk' (z) (hz : z ∈ S) := hk z (hs hz)
  have hb : (L.image f).card ≤ L.card := card_image_le
  by_cases hn : x = f x
  · have hlK : L.card ≤ K+1 := by
      have h := star_card hX (S := {x}) (singleton_subset_iff.mpr (hw hx))
        (K := K) (by intro z hz; rw [mem_singleton.mp hz]; exact hk x hx)
      simp only [card_singleton,one_mul] at h
      have hsub : L ⊆ closedStar X {x} := by
        intro z hz
        obtain ⟨hz,u,hu,hu'⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨hw hz,u,by simpa [← hn] using hu,hu'⟩
      exact (card_le_card hsub).trans h
    have hlS : S.card ≤ 2*(K+1) := by
      have h : S.card ≤ L.card + (L.image f).card := card_union_le _ _
      omega
    have h := (star_card hX (hs.trans hw) hk').trans (Nat.mul_le_mul_right _ hlS)
    nlinarith [Nat.mul_le_mul_left K hK]
  have hy := hf x hx
  have hxL : x ∈ L := mem_filter.mpr ⟨hx,x,by simp,by simp⟩
  have hyL : f x ∈ L := mem_filter.mpr ⟨hy,f x,by simp,by simp⟩
  have hsize : S.card + 2 ≤ 4*K := by
    have hov : S.card + 2 ≤ L.card + (L.image f).card :=
      two_overlap _ _ hn hxL hyL (mem_image.mpr ⟨f x,hyL,hi x hx⟩)
        (mem_image_of_mem _ hxL)
    have hL : L.card ≤ 2*K := star_two_card hX hw hk hx hy hn (he x hx)
    omega
  have hh (z) (hz : z ∈ S) : ∃ u ∈ S, z ≠ u ∧ dist z u ≠ 1 := by
    by_cases h : z = x
    · subst z; exact ⟨f x,hl' hyL,hn,he x hx⟩
    by_cases h' : z = f x
    · subst z; exact ⟨x,hl' hxL,Ne.symm hn,by rw [dist_comm]; exact he x hx⟩
    by_cases hlz : z ∈ L
    · obtain ⟨_,u,hu,hzu⟩ := mem_filter.mp hlz
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with hh|hh
      · subst u; exact ⟨_,hl' hxL,h,hzu⟩
      · subst u; exact ⟨_,hl' hyL,h',hzu⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ((mem_union.mp hz).resolve_left hlz)
    exact ⟨u,hl' hu,fun eq => hlz (by rw [eq]; exact hu),by rw [dist_comm]; exact he u (hl hu)⟩
  have h := covered_star hX (hs.trans hw) hk' hh
  have hmul := Nat.mul_le_mul_right K hsize
  nlinarith only [hmul,h,hK,hd]

#print axioms completed_star

end ContactProofs.PaperA
