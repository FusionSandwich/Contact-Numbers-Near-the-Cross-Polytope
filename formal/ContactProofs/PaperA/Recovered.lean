/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.MotifFrame

/-! # Reading off an exact packing from labelled points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {δ C : ℝ}

/-- The `δ`-short pairs of `X` are exactly the contacts of a separated set containing a congruent
copy of `V_d`, reached by moving every point by at most `C`. -/
def Recovered (δ C : ℝ) (X : Finset (E d)) : Prop :=
  ∃ φ : E d → E d, Set.InjOn φ X ∧ Separated (X.image φ) ∧ ContainsCross (X.image φ) ∧
    contacts (X.image φ) = shortPairs δ X ∧ (∀ x ∈ X, dist x (φ x) ≤ C) ∧
    ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (dist x y ^ 2 ≤ 1 + δ ↔ dist (φ x) (φ y) = 1)

theorem contacts_moved {X : Finset (E d)} {φ : E d → E d} (hφ : Set.InjOn φ X)
    (h : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (dist x y ^ 2 ≤ 1 + δ ↔ dist (φ x) (φ y) = 1)) :
    contacts (X.image φ) = shortPairs δ X := by
  unfold contacts shortPairs
  congr 1
  have : (X.image φ).offDiag.filter (fun a => dist a.1 a.2 = 1) =
      (X.offDiag.filter fun a => dist a.1 a.2 ^ 2 ≤ 1 + δ).image fun a => (φ a.1, φ a.2) := by
    ext ⟨a,b⟩
    simp only [mem_filter, mem_offDiag, mem_image, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,hne⟩,h1⟩
      have hxy : x ≠ y := fun he => hne (he ▸ rfl)
      exact ⟨x,y,⟨⟨hx,hy,hxy⟩,(h x hx y hy hxy).mpr h1⟩,rfl,rfl⟩
    · rintro ⟨x,y,⟨⟨hx,hy,hxy⟩,h1⟩,rfl,rfl⟩
      exact ⟨⟨⟨x,hx,rfl⟩,⟨y,hy,rfl⟩,fun he => hxy (hφ hx hy he)⟩,(h x hx y hy hxy).mp h1⟩
  rw [this, card_image_of_injOn]
  rintro ⟨a,b⟩ hab ⟨a',b'⟩ hab' he
  have h1 := mem_offDiag.mp (mem_filter.mp hab).1
  have h2 := mem_offDiag.mp (mem_filter.mp hab').1
  simp only [Prod.mk.injEq] at he ⊢
  exact ⟨hφ h1.1 h2.1 he.1,hφ h1.2.1 h2.2.1 he.2⟩

theorem recovered_of_labels {ι : Type*} [Fintype ι] (x q : ι → E d) {X : Finset (E d)}
    (hX : univ.image x = X) (hx : Function.Injective x)
    (h : ∀ a b, a ≠ b → 1 ≤ dist (q a) (q b) ∧ (dist (x a) (x b) ^ 2 ≤ 1 + δ ↔ dist (q a) (q b) = 1))
    (hC : ∀ a, dist (x a) (q a) ≤ C) (hcore : ContainsCross (univ.image q)) : Recovered δ C X := by
  by_cases hι : IsEmpty ι
  · subst hX
    refine ⟨id,Set.injOn_id _,?_,?_,?_,?_,?_⟩ <;> simp [Separated, shortPairs, contacts] at hcore ⊢
    exact hcore
  have : Nonempty ι := not_isEmpty_iff.mp hι
  let φ : E d → E d := fun y => q (Function.invFun x y)
  have hφ : ∀ i, φ (x i) = q i := fun i => by
    simp only [φ]
    rw [Function.leftInverse_invFun hx i]
  have hq : Function.Injective q := fun a b hab => by
    by_contra hne
    have := (h a b hne).1
    rw [hab, dist_self] at this
    norm_num at this
  have himg : X.image φ = univ.image q := by
    rw [← hX, image_image]
    exact image_congr fun i _ => hφ i
  have hinj : Set.InjOn φ X := by
    rw [← hX]
    intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [hφ, hφ] at hab
    rw [hq hab]
  have hrel : ∀ a ∈ X, ∀ b ∈ X, a ≠ b → (dist a b ^ 2 ≤ 1 + δ ↔ dist (φ a) (φ b) = 1) := by
    rw [← hX]
    intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    rw [hφ, hφ]
    exact (h i j fun he => hab (congrArg x he)).2
  refine ⟨φ,hinj,?_,by rwa [himg],contacts_moved hinj hrel,?_,hrel⟩
  · rw [himg]
    intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact (h i j fun he => hab (congrArg q he)).1
  · rw [← hX]
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    rw [hφ]
    exact hC i

theorem vertex_touch {i j : Fin d} (hij : i ≠ j) (b c : Bool) :
    dist (vertex (i,b)) (vertex (j,c)) = 1 := by
  have h : ∀ x y : E d, ‖x‖^2 = 1/2 → ‖y‖^2 = 1/2 → inner ℝ x y = 0 → dist x y = 1 := by
    intro x y hx hy hxy
    rw [contact_sq, dist_eq_norm, norm_sub_sq_real, hx, hy, hxy]
    norm_num
  have h1 : inner ℝ (axis i) (axis j) = 0 := by
    rw [axis_inner, axis_apply, if_neg (Ne.symm hij), mul_zero]
  cases b <;> cases c <;> refine h _ _ ?_ ?_ ?_ <;>
    simp [vertex_true, vertex_false, axis_norm, h1, inner_neg_left, inner_neg_right]

theorem vertex_opposite (i : Fin d) {b c : Bool} (h : b ≠ c) :
    1 < dist (vertex (i,b)) (vertex (i,c)) := by
  have key : 1 < dist (axis i) (-axis i) := by
    have : dist (axis i) (-axis i) ^ 2 = 2 := by
      rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul, mul_pow, axis_norm]
      norm_num
    nlinarith [dist_nonneg (x := axis i) (y := -axis i)]
  cases b <;> cases c
  · exact absurd rfl h
  · rw [vertex_false, vertex_true, dist_comm]; exact key
  · exact key
  · exact absurd rfl h

/-- A motif and further points, with their targets beside the regular cross-polytope. -/
theorem recovered_beside (hd : 3 ≤ d) (h0 : 0 ≤ δ) (hδ : δ * d * d ≤ 1/1000)
    {p : Fin d → Bool → E d} (hp : Motif δ p) (F : E d ≃ᵢ E d) {κ : Type*} [Fintype κ]
    (w t : κ → E d) {X : Finset (E d)} (hX : points p ∪ univ.image w = X)
    (h1 : ∀ k i b, 1 ≤ dist (w k) (p i b)) (h2 : ∀ k l, k ≠ l → 1 ≤ dist (w k) (w l))
    (g1 : ∀ k i b, 1 ≤ dist (t k) (vertex (i,b)) ∧
      (dist (w k) (p i b) ^ 2 ≤ 1 + δ ↔ dist (t k) (vertex (i,b)) = 1))
    (g2 : ∀ k l, k ≠ l → 1 ≤ dist (t k) (t l) ∧
      (dist (w k) (w l) ^ 2 ≤ 1 + δ ↔ dist (t k) (t l) = 1))
    (c1 : ∀ i b, dist (p i b) (F (vertex (i,b))) ≤ C) (c2 : ∀ k, dist (w k) (F (t k)) ≤ C) :
    Recovered δ C X := by
  let x : (Fin d × Bool) ⊕ κ → E d := Sum.elim (fun a => p a.1 a.2) w
  let q : (Fin d × Bool) ⊕ κ → E d := Sum.elim (fun a => F (vertex a)) fun k => F (t k)
  have hx : ∀ a b, a ≠ b → 0 < dist (x a) (x b) := by
    rintro (⟨i,b⟩ | k) (⟨j,c⟩ | l) hne
    · exact dist_pos.mpr fun he => hne (congrArg Sum.inl (hp.injective he))
    · rw [dist_comm]; exact lt_of_lt_of_le one_pos (h1 l i b)
    · exact lt_of_lt_of_le one_pos (h1 k j c)
    · exact lt_of_lt_of_le one_pos (h2 k l fun he => hne (congrArg _ he))
  refine recovered_of_labels x q ?_ ?_ ?_ ?_ ?_
  · rw [← hX]
    ext y
    simp only [mem_image, mem_univ, true_and, mem_union, mem_points, Sum.exists, Prod.exists, x,
      Sum.elim_inl, Sum.elim_inr, eq_comm]
  · intro a b hab
    by_contra hne
    have := hx a b hne
    rw [hab, dist_self] at this
    exact lt_irrefl _ this
  · rintro (⟨i,b⟩ | k) (⟨j,c⟩ | l) hne
    · simp only [x, q, Sum.elim_inl]
      rw [F.isometry.dist_eq]
      by_cases hij : i = j
      · subst hij
        have hbc : b ≠ c := fun he => hne (by rw [he])
        have h3 := vertex_opposite i hbc
        have h4 := motif_far hd h0 hδ hp i
        refine ⟨h3.le,iff_of_false ?_ h3.ne'⟩
        rw [not_le]
        cases b <;> cases c
        · exact absurd rfl hbc
        · rwa [dist_comm]
        · exact h4
        · exact absurd rfl hbc
      · have h3 := vertex_touch hij b c
        exact ⟨h3.ge,iff_of_true (hp.2 i j b c hij).2 h3⟩
    · simp only [x, q, Sum.elim_inl, Sum.elim_inr]
      rw [F.isometry.dist_eq, dist_comm (p i b), dist_comm (vertex (i,b))]
      exact g1 l i b
    · simp only [x, q, Sum.elim_inl, Sum.elim_inr]
      rw [F.isometry.dist_eq]
      exact g1 k j c
    · simp only [x, q, Sum.elim_inr]
      rw [F.isometry.dist_eq]
      exact g2 k l fun he => hne (congrArg _ he)
  · rintro (⟨i,b⟩ | k)
    · exact c1 i b
    · exact c2 k
  · refine ⟨F,?_⟩
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨a,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨Sum.inl a,mem_univ _,rfl⟩

#print axioms recovered_beside

end ContactProofs.PaperA
