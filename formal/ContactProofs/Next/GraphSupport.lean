/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Support

/-! # Next values §2, the neighbourhood formulation of the support lemma -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {d : ℕ} {X Y S P Q : Finset (E d)} {x y : E d}

/-- In a separated set a row coefficient is nonzero precisely on the
closed noncontact neighbourhood. -/
theorem closed_mem (hs : Separated X) (hx : x ∈ X) (hy : y ∈ X) :
    y ∈ insert x (neighbors X x) ↔ dist x y ≠ 1 := by
  rw [mem_insert, neighbor_mem]
  constructor
  · rintro (rfl | ⟨_,h⟩)
    · norm_num
    · exact h.ne'
  · intro hn
    by_cases he : y = x
    · exact Or.inl he
    · exact Or.inr ⟨hy,lt_of_le_of_ne (hs hx hy (Ne.symm he)) (Ne.symm hn)⟩

/-- This is exactly the singleton test, even when the row index is in S. -/
theorem forcedZero_iff (hs : Separated X) (h : S ⊆ X) (hx : x ∈ X) :
    ForcedZero S x y ↔ S ∩ insert x (neighbors X x) = {y} := by
  constructor
  · rintro ⟨hy,hn,hu⟩
    ext z
    rw [mem_inter, mem_singleton]
    constructor
    · exact fun hz => hu z hz.1 ((closed_mem hs hx (h hz.1)).mp hz.2)
    · rintro rfl
      exact ⟨hy,(closed_mem hs hx (h hy)).mpr hn⟩
  · intro he
    have hm : y ∈ S ∩ insert x (neighbors X x) := he.symm ▸ mem_singleton_self y
    obtain ⟨hy,hn⟩ := mem_inter.mp hm
    refine ⟨hy,(closed_mem hs hx (h hy)).mp hn,?_⟩
    intro z hz hne
    have hz' := mem_inter.mpr ⟨hz,(closed_mem hs hx (h hz)).mpr hne⟩
    rwa [he, mem_singleton] at hz'

/-- A step in any graph stripping sequence is allowed by the row formulation. -/
theorem Strips.singleton (a : Strips X Y S) (hs : Separated X) (hy : Y ⊆ X)
    (hx : x ∈ X) (he : S ∩ insert x (neighbors X x) = {y}) :
    Strips X Y (S.erase y) :=
  .step a hx ((forcedZero_iff hs (a.subset.trans hy) hx).mpr he)

/-- The open neighbourhood A(P) in the full graph. -/
def adjacentSet (X P : Finset (E d)) : Finset (E d) :=
  P.biUnion (neighbors X)

theorem adjacentSet_mem : x ∈ adjacentSet X P ↔ x ∈ X ∧ Hits x P := by
  rw [adjacentSet, mem_biUnion]
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨hx,hd⟩ := neighbor_mem.mp h
    exact ⟨hx,y,hy,by rwa [dist_comm]⟩
  · rintro ⟨hx,y,hy,hd⟩
    exact ⟨y,hy,neighbor_mem.mpr ⟨hx,by rwa [dist_comm]⟩⟩

/-- The exterior equality in the support lemma, for either sign alternative. -/
theorem PairOption.exterior_eq (h : PairOption X S P Q) :
    adjacentSet X P \ (P ∪ Q) = adjacentSet X Q \ (P ∪ Q) := by
  ext x
  simp only [mem_sdiff, adjacentSet_mem, mem_union]
  constructor
  · rintro ⟨⟨hx,hp⟩,hn⟩
    exact ⟨⟨hx,(h.same x hx (fun e => hn (.inl e)) (fun e => hn (.inr e))).mp hp⟩,hn⟩
  · rintro ⟨⟨hx,hq⟩,hn⟩
    exact ⟨⟨hx,(h.same x hx (fun e => hn (.inl e)) (fun e => hn (.inr e))).mpr hq⟩,hn⟩

#print axioms Strips.singleton
#print axioms PairOption.exterior_eq

end ContactProofs.Next
