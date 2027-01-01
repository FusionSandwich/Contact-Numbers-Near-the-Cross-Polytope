/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Motif
import ContactProofs.PaperA.NearHybrid
import ContactProofs.PaperA.Stability

/-! # Theorem `th:motif` in terms of a congruent copy, and counting short pairs -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {δ : ℝ}

theorem vertex_true (i : Fin d) : vertex (i,true) = axis i := rfl
theorem vertex_false (i : Fin d) : vertex (i,false) = -axis i := rfl

/-- The points of a motif lie near the corresponding vertices of a congruent copy of `V_d`. -/
theorem motif_frame (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : δ ≤ 1 / (2*d)) (p : Fin d → Bool → E d)
    (hp : Motif δ p) :
    ∃ F : E d ≃ᵢ E d, ∀ i b, dist (p i b) (F (vertex (i,b))) ≤ 3 * Real.sqrt d * δ := by
  obtain ⟨c,u,h⟩ := motif hd h0 hδ p hp
  let U : E d ≃ₗᵢ[ℝ] E d := (EuclideanSpace.basisFun (Fin d) ℝ).equiv u (Equiv.refl _)
  have hU : ∀ i, U (axis i) = (1 / Real.sqrt 2) • u i := by
    intro i
    have h1 : axis i = (1 / Real.sqrt 2) • EuclideanSpace.basisFun (Fin d) ℝ i := by
      ext j
      simp [axis, PiLp.single_apply]
    have h2 : ∀ v : OrthonormalBasis (Fin d) ℝ (E d), v.equiv u (Equiv.refl _) (v i) = u i :=
      fun v => by simp
    rw [h1, map_smul, h2]
  refine ⟨U.toIsometryEquiv.trans (IsometryEquiv.addLeft c),fun i b => ?_⟩
  cases b
  · have : (U.toIsometryEquiv.trans (IsometryEquiv.addLeft c)) (vertex (i,false)) =
        c - (1 / Real.sqrt 2) • u i := by
      simp [vertex, hU, sub_eq_add_neg]
    rw [this]
    exact (h i).2
  · have : (U.toIsometryEquiv.trans (IsometryEquiv.addLeft c)) (vertex (i,true)) =
        c + (1 / Real.sqrt 2) • u i := by
      simp [vertex, hU]
    rw [this]
    exact (h i).1

/-- The set `P` of a motif. -/
def points (p : Fin d → Bool → E d) : Finset (E d) := univ.image fun a : Fin d × Bool => p a.1 a.2

theorem mem_points {p : Fin d → Bool → E d} {x : E d} : x ∈ points p ↔ ∃ i b, x = p i b := by
  simp [points, eq_comm]

theorem Motif.injective {p : Fin d → Bool → E d} (hp : Motif δ p) :
    Function.Injective fun a : Fin d × Bool => p a.1 a.2 := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  by_cases hij : i = j
  · subst hij
    have := hp.1 i
    have h2 : p i b = p i c := h
    cases b <;> cases c
    · rfl
    · rw [h2, dist_self] at this; norm_num at this
    · rw [← h2, dist_self] at this; norm_num at this
    · rfl
  · have h1 := (hp.2 i j b c hij).1
    have h2 : p i b = p j c := h
    rw [h2, dist_self] at h1
    norm_num at h1

/-- The points of `Y` short to `w`. -/
def shortTo (δ : ℝ) (Y : Finset (E d)) (w : E d) : Finset (E d) :=
  Y.filter fun y => dist w y ^ 2 ≤ 1 + δ

theorem shortPairs_insert (Y : Finset (E d)) {w : E d} (hw : w ∉ Y) :
    shortPairs δ (insert w Y) = shortPairs δ Y + (shortTo δ Y w).card := by
  have h1 : (insert w Y).offDiag.filter (fun a => dist a.1 a.2 ^ 2 ≤ 1 + δ) =
      (Y.offDiag.filter fun a => dist a.1 a.2 ^ 2 ≤ 1 + δ) ∪
      ((shortTo δ Y w).image (fun y => (w,y)) ∪ (shortTo δ Y w).image (fun y => (y,w))) := by
    ext ⟨a,b⟩
    simp only [shortTo, mem_filter, mem_offDiag, mem_insert, mem_union, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨rfl | ha, rfl | hb, hab⟩, h⟩
      · exact absurd rfl hab
      · exact Or.inr (Or.inl ⟨b,⟨hb,h⟩,rfl,rfl⟩)
      · exact Or.inr (Or.inr ⟨a,⟨ha,by rwa [dist_comm]⟩,rfl,rfl⟩)
      · exact Or.inl ⟨⟨ha,hb,hab⟩,h⟩
    · rintro (⟨⟨ha,hb,hab⟩,h⟩ | ⟨y,⟨hy,h⟩,rfl,rfl⟩ | ⟨y,⟨hy,h⟩,rfl,rfl⟩)
      · exact ⟨⟨Or.inr ha,Or.inr hb,hab⟩,h⟩
      · exact ⟨⟨Or.inl rfl,Or.inr hy,fun he => hw (he ▸ hy)⟩,h⟩
      · exact ⟨⟨Or.inr hy,Or.inl rfl,fun he => hw (he ▸ hy)⟩,by rwa [dist_comm]⟩
  have hsub : shortTo δ Y w ⊆ Y := filter_subset _ _
  rw [shortPairs, h1, card_union_of_disjoint, card_union_of_disjoint,
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
    card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), ← two_mul,
    Nat.add_mul_div_left _ _ (by norm_num), shortPairs]
  · rw [disjoint_left]
    rintro ⟨a,b⟩ h2 h3
    obtain ⟨y,hy,he⟩ := mem_image.mp h2
    obtain ⟨z,hz,he'⟩ := mem_image.mp h3
    simp only [Prod.mk.injEq] at he he'
    exact hw (he.1 ▸ he'.1 ▸ hsub hz)
  · rw [disjoint_left]
    rintro ⟨a,b⟩ h2 h3
    have h4 := mem_offDiag.mp (mem_filter.mp h2).1
    rcases mem_union.mp h3 with h3 | h3
    · obtain ⟨y,hy,he⟩ := mem_image.mp h3
      simp only [Prod.mk.injEq] at he
      exact hw (he.1 ▸ h4.1)
    · obtain ⟨y,hy,he⟩ := mem_image.mp h3
      simp only [Prod.mk.injEq] at he
      exact hw (he.2 ▸ h4.2.1)

theorem motif_far (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : δ * d * d ≤ 1/1000) {p : Fin d → Bool → E d}
    (hp : Motif δ p) (i : Fin d) : 1 + δ < dist (p i true) (p i false) ^ 2 := by
  have hd' : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h1 : δ * d ≤ 1/3000 := by nlinarith [mul_nonneg h0 (show (0:ℝ) ≤ d by linarith)]
  have h2 : δ ≤ 1/9000 := by nlinarith
  obtain ⟨F,hF⟩ := motif_frame hd h0 (by
    rw [le_div_iff₀ (by positivity)]
    linarith) p hp
  have hs : Real.sqrt d ≤ d := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hη : 3 * Real.sqrt d * δ ≤ 1/1000 := by
    calc _ ≤ 3 * d * δ := by gcongr
      _ ≤ _ := by linarith
  have h3 := hF i true
  have h4 := hF i false
  have h5 : dist (F (vertex (i,true))) (F (vertex (i,false))) ^ 2 = 2 := by
    rw [F.isometry.dist_eq]
    rw [vertex_true, vertex_false, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, mul_pow, axis_norm]
    norm_num
  have h6 : 7/5 ≤ dist (F (vertex (i,true))) (F (vertex (i,false))) := by
    nlinarith [dist_nonneg (x := F (vertex (i,true))) (y := F (vertex (i,false)))]
  have h7 := dist_triangle4 (F (vertex (i,true))) (p i true) (p i false) (F (vertex (i,false)))
  rw [dist_comm _ (p i true)] at h7
  have h8 : 13/10 ≤ dist (p i true) (p i false) := by linarith
  nlinarith

theorem shortPairs_motif (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : δ * d * d ≤ 1/1000)
    {p : Fin d → Bool → E d} (hp : Motif δ p) : shortPairs δ (points p) ≤ 2*d*(d-1) := by
  have h1 : (points p).offDiag.filter (fun a => dist a.1 a.2 ^ 2 ≤ 1 + δ) ⊆
      (univ : Finset (Bool × Bool × {a : Fin d × Fin d // a.1 ≠ a.2})).image
        (fun a => (p a.2.2.val.1 a.1, p a.2.2.val.2 a.2.1)) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨h2,h3⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy,hne⟩ := mem_offDiag.mp h2
    obtain ⟨i,b,rfl⟩ := mem_points.mp hx
    obtain ⟨j,c,rfl⟩ := mem_points.mp hy
    have hij : i ≠ j := by
      rintro rfl
      have := motif_far hd h0 hδ hp i
      cases b <;> cases c
      · exact hne rfl
      · rw [dist_comm] at this; exact absurd h3 (not_le.mpr this)
      · exact absurd h3 (not_le.mpr this)
      · exact hne rfl
    exact mem_image.mpr ⟨(b,c,⟨(i,j),hij⟩),mem_univ _,rfl⟩
  have h2 := (card_le_card h1).trans card_image_le
  have h3 : Fintype.card {a : Fin d × Fin d // a.1 ≠ a.2} = d*d - d := by
    have := offDiag_card (univ : Finset (Fin d))
    rw [card_univ, Fintype.card_fin] at this
    rw [← this, Fintype.card_subtype]
    congr 1
    ext a
    simp [mem_offDiag]
  rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, h3] at h2
  have h4 : d*(d-1) = d*d - d := Nat.mul_sub_one d d
  unfold shortPairs
  rw [mul_assoc, h4]
  omega

#print axioms motif_frame
#print axioms shortPairs_motif

end ContactProofs.PaperA
