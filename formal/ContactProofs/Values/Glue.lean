/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Basics

/-! Translation and gluing across parallel supporting hyperplanes. -/

open scoped RealInnerProductSpace
open Finset Classical
namespace ContactProofs.Values

variable {d : ℕ} {X Y : Finset (E d)}

lemma coord_dist_sq (x y : E d) :
    dist x y ^ 2 = ∑ i : Fin d, (x i - y i)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Real.dist_eq, sq_abs]

lemma coordinate_le (x y : E d) (i : Fin d) : y i - x i ≤ dist x y := by
  have h : (x i - y i)^2 ≤ dist x y ^ 2 := by
    rw [coord_dist_sq]
    exact single_le_sum (f := fun j => (x j-y j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  by_contra! hn
  have ha : 0 ≤ dist x y := dist_nonneg
  have hb := (sq_lt_sq₀ ha (ha.trans hn.le)).mpr hn
  linarith

lemma translate_contact (Y : Finset (E d)) (t : E d) :
    contacts (Y.image (fun y => y+t)) = contacts Y := by
  induction Y using Finset.induction_on with
  | empty => simp
  | @insert y Y hy ih =>
    have hi : Function.Injective (fun z : E d => z+t) := fun _ _ => add_right_cancel
    have hn : y+t ∉ Y.image (fun z => z+t) := by
      rintro hm
      obtain ⟨z,hz,h⟩ := mem_image.mp hm
      exact hy (hi h ▸ hz)
    rw [image_insert, edge_add hn, edge_add hy, ih, deg_indicator, deg_indicator,
      sum_image hi.injOn]
    simp only [dist_add_right]

lemma translate_sep (hs : Separated Y) (t : E d) :
    Separated (Y.image (fun y => y+t)) := by
  intro a ha b hb hn
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  rw [dist_add_right]
  exact hs hu hv (by rintro rfl; contradiction)

lemma union_more (h : Disjoint X Y) {x y : E d} (hx : x ∈ X) (hy : y ∈ Y)
    (he : dist x y = 1) : contacts X + contacts Y + 1 ≤ contacts (X ∪ Y) := by
  have hy' : y ∉ X := fun hm => disjoint_left.mp h hm hy
  have b : 1 + degree X x ≤ degree (X ∪ Y) x := by
    have hs : insert y X ⊆ X ∪ Y := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz'
      · exact mem_union_right _ hy
      · exact mem_union_left _ hz'
    have := deg_mono hs x
    rwa [deg_add hy',ite_eq_left he] at this
  have g : 1 + ∑ z ∈ X, degree X z ≤ ∑ z ∈ X, degree (X ∪ Y) z := by
    rw [← add_sum_erase _ (degree X) hx, ← add_sum_erase _ (degree (X ∪ Y)) hx, ← add_assoc]
    exact Nat.add_le_add b (sum_le_sum fun z _ => deg_mono subset_union_left z)
  have k : ∑ z ∈ Y, degree Y z ≤ ∑ z ∈ Y, degree (X ∪ Y) z :=
    sum_le_sum fun z _ => deg_mono subset_union_right z
  have hh := handshake (X ∪ Y)
  rw [sum_union h] at hh
  rw [handshake] at g k
  omega

lemma joined (ha : Separated X) (hb : Separated Y)
    (hc : ∀ x ∈ X, ∀ y ∈ Y, 1 ≤ dist x y) : Separated (X ∪ Y) := by
  intro x hx y hy hn
  rcases mem_union.mp hx with hx' | hx' <;> rcases mem_union.mp hy with hy' | hy'
  · exact ha hx' hy' hn
  · exact hc x hx' y hy'
  · rw [dist_comm]; exact hc y hy' x hx'
  · exact hb hx' hy' hn

/-- Gluing lemma. Choose extremizers of one coordinate and align them
by translation with a gap of exactly one. -/
theorem glue_proof : Values.glue := by
  rintro d a b p q hd ha hb ⟨X,hX,hsX,rfl⟩ ⟨Y,hY,hsY,rfl⟩
  let i : Fin d := ⟨0,hd⟩
  obtain ⟨x,hx,hmax⟩ := X.exists_max_image (fun z => z i) (card_pos.mp (by omega))
  obtain ⟨y,hy,hmin⟩ := Y.exists_min_image (fun z => z i) (card_pos.mp (by omega))
  let u : E d := WithLp.toLp 2 (fun j => if j = i then (1 : ℝ) else 0)
  let t := x + u - y
  let Z := Y.image (fun z => z+t)
  have hi : Function.Injective (fun z : E d => z+t) := fun _ _ => add_right_cancel
  have hZ : Z.card = b := by unfold Z; rw [card_image_of_injective _ hi,hY]
  have hcross : ∀ v ∈ X, ∀ w ∈ Z, 1 ≤ dist v w := by
    intro v hv w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    apply le_trans _ (coordinate_le v (z+t) i)
    have h1 := hmax v hv
    have h2 := hmin z hz
    change v i ≤ x i at h1
    change y i ≤ z i at h2
    simp [t,u]
    linarith
  have hdis : Disjoint X Z := by
    apply disjoint_left.mpr
    intro z hz hw
    exact fresh (hcross z hz) hw
  have he : dist x (y+t) = 1 := by
    have ht : y+t = x+u := by unfold t; abel
    rw [ht]
    have h : dist x (x+u)^2 = 1 := by
      rw [coord_dist_sq, sum_eq_single_of_mem i (mem_univ i)]
      · simp [u]
      · intro j _ hji
        simp [u,hji]
    nlinarith [dist_nonneg (x := x) (y := x+u)]
  refine ⟨contacts (X ∪ Z), ⟨X ∪ Z,by rw [card_union_of_disjoint hdis,hX,hZ],
    joined hsX (translate_sep hsY t) hcross,rfl⟩,?_⟩
  have h := union_more hdis hx (mem_image_of_mem (fun z => z+t) hy) he
  change contacts X + contacts (Y.image (fun z => z+t)) + 1 ≤ _ at h
  rwa [translate_contact] at h

end ContactProofs.Values
