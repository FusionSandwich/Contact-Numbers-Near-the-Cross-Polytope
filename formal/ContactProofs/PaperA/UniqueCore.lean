/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CapCost

/-! # Uniqueness of the core for many additions -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d j : ℕ} {X : Finset (E d)}

theorem cross_vertex_degree (f : E d ≃ᵢ E d) {z : E d} (hz : z ∈ (cross d).image f) :
    degree ((cross d).image f) z = 2*(d-1) := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨a,_,rfl⟩ := mem_image.mp hx
  rw [degree_isometry,vertex_degree]

/-- Every added point misses at least d vertices of the displayed
core. Even counting all additions towards its degree it has too few
contacts to be a core vertex when j+3 ≤ d. -/
theorem core_unique (hd : j+3 ≤ d) (hX : Separated X) (hn : X.card = 2*d+j)
    (f g : E d ≃ᵢ E d) (hf : (cross d).image f ⊆ X) (hg : (cross d).image g ⊆ X) :
    (cross d).image f = (cross d).image g := by
  apply eq_of_subset_of_card_le
  · intro x hx
    by_contra h
    have h1 := (ext_degree (by omega) hX g hg (mem_sdiff.mpr ⟨hf hx,h⟩)).1
    have h2 := degree_add_misses ((cross d).image g) x
    rw [card_image_of_injective _ g.injective,cross_card] at h2
    have h3 := misses_mono hg x
    have h4 := degree_add_misses X x
    have h5 : degree ((cross d).image f) x ≤ degree X x := by
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨hf (mem_filter.mp hy).1,(mem_filter.mp hy).2⟩
    rw [cross_vertex_degree f hx] at h5
    omega
  · rw [card_image_of_injective _ g.injective,card_image_of_injective _ f.injective]

theorem unique_core_of (hcontain : QuadraticContainment) (hj : 1 ≤ j)
    (hd : 900*(j+2)^2 ≤ d) (hn : X.card = 2*d+j) (hX : Separated X)
    (hc : manyValue d j ≤ contacts X) :
    ∃! S : Finset (E d), S ⊆ X ∧ Congruent (cross d) S := by
  have hdim := (many_range hj hd).2
  obtain ⟨f,hf⟩ := hcontain j d hj hd X hn hX (few_of_many hn hdim hc)
  refine ⟨_,⟨hf,f,rfl⟩,?_⟩
  rintro _ ⟨hg,g,rfl⟩
  exact core_unique (by omega) hX hn g f hg hf

#print axioms core_unique
#print axioms unique_core_of

end ContactProofs.PaperA
