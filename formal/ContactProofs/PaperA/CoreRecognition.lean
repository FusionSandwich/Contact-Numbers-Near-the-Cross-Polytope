/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Congruences

/-! # Intrinsic recovery of the displayed core -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {x y z : E d}

/-- A separated extension by two distinct exterior points. -/
structure TwoExterior (x y : E d) : Prop where
  left : ∀ z ∈ cross d, 1 ≤ dist x z
  right : ∀ z ∈ cross d, 1 ≤ dist y z
  apart : 1 ≤ dist x y

theorem TwoExterior.ne (h : TwoExterior x y) : x ≠ y := by
  intro he
  have ha := h.apart
  rw [he,dist_self] at ha
  norm_num at ha

theorem TwoExterior.rev (h : TwoExterior x y) : TwoExterior y x :=
  ⟨h.right,h.left,by rw [dist_comm]; exact h.apart⟩

theorem TwoExterior.fresh_right (h : TwoExterior x y) : y ∉ insert x (cross d) :=
  fun hm => (mem_insert.mp hm).elim (Ne.symm h.ne) (fresh h.right)

theorem TwoExterior.right_degree (h : TwoExterior x y) (hd : 1 ≤ d) :
    degree (completion x y) y ≤ d+1 := by
  have hl := (cross_bound hd h.right).1
  rw [completion,degree_insert h.fresh_right,degree_insert (fresh h.left),dist_self,
    if_neg (by norm_num : (0 : ℝ) ≠ 1)]
  split <;> omega

theorem TwoExterior.left_degree (h : TwoExterior x y) (hd : 1 ≤ d) :
    degree (completion x y) x ≤ d+1 := by
  rw [completion_swap]
  exact h.rev.right_degree hd

/-- A cross vertex has 2(d−1) contacts even before the two additions.
In dimension at least five this recognizes the entire core intrinsically. -/
theorem TwoExterior.recognize (h : TwoExterior x y) (hd : 5 ≤ d)
    (hz : z ∈ completion x y) :
    z ∈ cross d ↔ 2*(d-1) ≤ degree (completion x y) z := by
  constructor
  · intro hm
    obtain ⟨a,_,rfl⟩ := mem_image.mp hm
    rw [completion,degree_insert h.fresh_right,degree_insert (fresh h.left),vertex_degree]
    omega
  · intro hh
    have hd1 : 1 ≤ d := by omega
    rcases mem_insert.mp hz with rfl | hz'
    · have hl := h.right_degree hd1
      omega
    rcases mem_insert.mp hz' with rfl | hz''
    · have hl := h.left_degree hd1
      omega
    · exact hz''

/-- Any ambient congruence carries the displayed cross onto the displayed cross. -/
theorem core_preserved {u v : E d} (hd : 5 ≤ d) (h : TwoExterior x y)
    (g : TwoExterior u v) (f : E d ≃ᵢ E d)
    (hf : (completion x y).image f = completion u v) :
    (cross d).image f = cross d := by
  apply eq_of_subset_of_card_le
  · intro w hw
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    have ha' : a ∈ completion x y := mem_insert_of_mem (mem_insert_of_mem ha)
    have hb : f a ∈ completion u v := by rw [← hf]; exact mem_image_of_mem _ ha'
    apply (g.recognize hd hb).mpr
    rw [← hf,degree_isometry]
    exact (h.recognize hd ha').mp ha
  · rw [card_image_of_injective _ f.injective]

/-- The exterior distance is therefore intrinsic even for unlabelled sets. -/
theorem exterior_distance {u v : E d} (hd : 5 ≤ d) (h : TwoExterior x y)
    (g : TwoExterior u v) (he : Congruent (completion x y) (completion u v)) :
    dist x y = dist u v := by
  obtain ⟨f,hf⟩ := he
  have hc := core_preserved hd h g f hf
  have outside (z : E d) (hz : z ∈ completion x y) (hn : z ∉ cross d) :
      f z = u ∨ f z = v := by
    have hm : f z ∈ completion u v := by rw [← hf]; exact mem_image_of_mem _ hz
    rcases mem_insert.mp hm with hv | hm'
    · exact Or.inr hv
    rcases mem_insert.mp hm' with hu | hcore
    · exact Or.inl hu
    rw [← hc] at hcore
    obtain ⟨a,ha,he⟩ := mem_image.mp hcore
    exact (hn ((f.injective he) ▸ ha)).elim
  have hx := outside x (mem_insert_of_mem (mem_insert_self _ _)) (fresh h.left)
  have hy := outside y (mem_insert_self _ _) (fresh h.right)
  have hn := f.injective.ne h.ne
  rw [← f.isometry.dist_eq x y]
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hn (hx.trans hy.symm)).elim
  · rw [hx,hy]
  · rw [hx,hy,dist_comm]
  · exact (hn (hx.trans hy.symm)).elim

#print axioms TwoExterior.recognize
#print axioms core_preserved
#print axioms exterior_distance

end ContactProofs.PaperA
