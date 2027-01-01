/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Segment
import ContactProofs.PaperA.FourOrthogonal

/-! # The possible five-point component at the first offset in dimension three -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.SegmentSphere

variable {U : Finset (E 3)} {p : E 3 → E 3} {n x a b : E 3}
variable (H : SegmentSphere U p n)
include H

/-- The two chords of unit length through a point on the perpendicular
circle are reflections of one another in its radius. -/
theorem circle_step (hx : x ∈ U) (ha : a ∈ U) (hb : b ∈ U) (hne : a ≠ b)
    (hxa : dist x a = 1) (hxb : dist x b = 1) :
    p a + p b = (2/3 : ℝ) • p x := by
  let u := p a - p b
  let v := p a + p b - (2/3 : ℝ) • p x
  have h1 := H.contact hx ha hxa
  have h2 := H.contact hx hb hxb
  have hnx := H.perp _ hx
  have hnu : ⟪n,u⟫ = 0 := by rw [show u = p a - p b from rfl,inner_sub_right,
    H.perp _ ha,H.perp _ hb,sub_self]
  have hxu : ⟪p x,u⟫ = 0 := by simp [u,inner_sub_right,h1,h2]
  have hnv : ⟪n,v⟫ = 0 := by
    simp [v,inner_sub_right,inner_add_right,real_inner_smul_right,hnx,H.perp _ ha,H.perp _ hb]
  have hxv : ⟪p x,v⟫ = 0 := by
    rw [show v = p a + p b - (2/3 : ℝ) • p x from rfl,inner_sub_right,inner_add_right,
      real_inner_smul_right,H.self _ hx,h1,h2]
    norm_num
  have huv : ⟪u,v⟫ = 0 := by
    have ht : ⟪u,p a+p b⟫ = 0 := by
      simp only [u,inner_sub_left,inner_add_right,H.self _ ha,H.self _ hb,real_inner_comm (p a) (p b)]
      ring
    dsimp only [v]
    rw [inner_sub_right,ht,real_inner_smul_right,real_inner_comm (p x) u,hxu,mul_zero,sub_self]
  have hu : u ≠ 0 := by dsimp only [u]; rw [H.diff]; exact sub_ne_zero.mpr hne
  have hpx : p x ≠ 0 := by
    intro he
    rw [he,inner_zero_left] at h1
    norm_num at h1
  apply sub_eq_zero.mp
  change v = 0
  by_contra hv
  have rev {s t : E 3} (h : ⟪s,t⟫ = 0) : ⟪t,s⟫ = 0 := (real_inner_comm _ _).trans h
  have h := orthogonal_limit ![n,p x,u,v] (by
    intro i
    fin_cases i <;> simp [H.normal,hpx,hu,hv]) (by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [hnx,hnu,hnv,hxu,hxv,huv,rev hnx,rev hnu,rev hnv,rev hxu,rev hxv,rev huv] at hij ⊢)
  omega

/-- Continue along unit chords. The first six projections on the
initial radius are distinct, which is impossible on five points. -/
theorem no_pentagon (hn : U.card = 5) (hdeg : ∀ x ∈ U, degree U x = 2) : False := by
  have step (a b : E 3) (ha : a ∈ U) (hb : b ∈ U) (hab : dist a b = 1) :
      ∃ z ∈ U, dist b z = 1 ∧ p a + p z = (2/3 : ℝ) • p b := by
    let L := U.filter fun y => dist b y = 1
    have hl : a ∈ L := mem_filter.mpr ⟨ha,by rwa [dist_comm]⟩
    have hc : L.card = 2 := hdeg b hb
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (L.erase a).card by rw [card_erase_of_mem hl,hc]; decide)
    obtain ⟨hne,hz⟩ := mem_erase.mp hz
    obtain ⟨hz,hbz⟩ := mem_filter.mp hz
    exact ⟨z,hz,hbz,H.circle_step hb ha hz (Ne.symm hne) (by rwa [dist_comm]) hbz⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨b,hb⟩ := card_pos.mp
    (show 0 < (U.filter (fun z => dist a z = 1)).card by change 0 < degree U a; rw [hdeg a ha]; decide)
  obtain ⟨hb,hab⟩ := mem_filter.mp hb
  obtain ⟨c,hc,hbc,h₁⟩ := step a b ha hb hab
  obtain ⟨d,hd,hcd,h₂⟩ := step b c hb hc hbc
  obtain ⟨e,he,hde,h₃⟩ := step c d hc hd hcd
  obtain ⟨f,hf,_,h₄⟩ := step d e hd he hde
  let g := fun y => ⟪p a,p y⟫
  have advance (u v w : E 3) (h : p u + p w = (2/3 : ℝ) • p v) :
      g u + g w = (2/3 : ℝ) * g v := by
    dsimp only [g]
    rw [← inner_add_right,h,real_inner_smul_right]
  have h₀ : g a = 3/4 := H.self _ ha
  have h₅ : g b = 1/4 := H.contact ha hb hab
  have h₆ : g c = -7/12 := by linarith only [h₀,h₅,advance _ _ _ h₁]
  have h₇ : g d = -23/36 := by linarith only [h₅,h₆,advance _ _ _ h₂]
  have h₈ : g e = 17/108 := by linarith only [h₆,h₇,advance _ _ _ h₃]
  have h₉ : g f = 241/324 := by linarith only [h₇,h₈,advance _ _ _ h₄]
  let T : Finset ℝ := {3/4,1/4,-7/12,-23/36,17/108,241/324}
  have hs : T ⊆ U.image g := by
    simp only [T,insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_image.mpr ⟨a,ha,h₀⟩,mem_image.mpr ⟨b,hb,h₅⟩,mem_image.mpr ⟨c,hc,h₆⟩,
      mem_image.mpr ⟨d,hd,h₇⟩,mem_image.mpr ⟨e,he,h₈⟩,mem_image.mpr ⟨f,hf,h₉⟩⟩
  have ht : T.card = 6 := by
    unfold T
    rw [card_insert_of_notMem (by norm_num),card_insert_of_notMem (by norm_num),
      card_insert_of_notMem (by norm_num),card_insert_of_notMem (by norm_num),
      card_insert_of_notMem (by norm_num),card_singleton]
  have h := (card_le_card hs).trans card_image_le
  omega

#print axioms no_pentagon
end ContactProofs.PaperA.SegmentSphere
