/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Counting contacts by rows and adding one point -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)} {x y : E d}

theorem degree_sum (X : Finset (E d)) (x : E d) :
    degree X x = ∑ y ∈ X, if dist x y = 1 then 1 else 0 := by
  simp [degree]

/-- The ordered pairs in the definition of contacts can be counted by rows. -/
theorem contacts_sum (X : Finset (E d)) :
    contacts X = (∑ x ∈ X, degree X x) / 2 := by
  have h : (X.offDiag.filter fun p => dist p.1 p.2 = 1) =
      ((X ×ˢ X).filter fun p => dist p.1 p.2 = 1) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag, mem_product]
    by_cases he : x = y
    · subst y
      simp
    · simp [he]
  rw [contacts, h]
  congr 1
  calc
    _ = ∑ p ∈ X ×ˢ X, if dist p.1 p.2 = 1 then 1 else 0 := by simp
    _ = _ := by rw [sum_product]; simp only [degree_sum]

theorem degree_insert (hx : x ∉ X) (y : E d) :
    degree (insert x X) y = (if dist y x = 1 then 1 else 0) + degree X y := by
  rw [degree_sum, sum_insert hx, degree_sum]

/-- Every old neighbor contributes one ordered pair in each direction. -/
theorem contacts_insert (hx : x ∉ X) :
    contacts (insert x X) = contacts X + degree X x := by
  have hs : (∑ y ∈ X, if dist y x = 1 then (1 : ℕ) else 0) = degree X x := by
    rw [degree_sum]
    exact sum_congr rfl fun y _ => by rw [dist_comm y x]
  rw [contacts_sum, sum_insert hx]
  simp_rw [degree_insert hx]
  rw [sum_add_distrib, hs, contacts_sum]
  simp only [dist_self, zero_ne_one, ite_false, zero_add]
  omega

lemma fresh (h : ∀ y ∈ X, 1 ≤ dist x y) : x ∉ X := by
  intro hx
  have hxx := h x hx
  rw [dist_self] at hxx
  exact (not_le_of_gt zero_lt_one) hxx

lemma sep_insert (hX : Separated X) (h : ∀ y ∈ X, 1 ≤ dist x y) :
    Separated (insert x X) := by
  intro a ha b hb hab
  rcases mem_insert.mp ha with hax | haX
  · rw [hax]
    rcases mem_insert.mp hb with hbx | hbX
    · exact (hab (hax.trans hbx.symm)).elim
    · exact h b hbX
  · rcases mem_insert.mp hb with hbx | hbX
    · rw [hbx, dist_comm]
      exact h a haX
    · exact hX haX hbX hab

/-- Read the three insertion identities together. -/
theorem add_point (hX : Separated X) (h : ∀ y ∈ X, 1 ≤ dist x y) :
    (insert x X).card = X.card + 1 ∧ Separated (insert x X) ∧
    contacts (insert x X) = contacts X + degree X x :=
  ⟨card_insert_of_notMem (fresh h), sep_insert hX h, contacts_insert (fresh h)⟩

variable {ι : Type*} [Fintype ι]

theorem image_packing {p : ι → E d} (hp : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)) :
    Function.Injective p ∧ Separated (univ.image p) := by
  constructor
  · intro i j he
    by_contra hn
    have h := hp i j hn
    rw [he, dist_self] at h
    norm_num at h
  · intro a ha b hb hab
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    exact hp i j fun he => hab (congrArg p he)

theorem contacts_image {p : ι → E d} (hp : Function.Injective p) :
    contacts (univ.image p) =
      (∑ i, ∑ j, if dist (p i) (p j) = 1 then 1 else 0) / 2 := by
  rw [contacts_sum, sum_image hp.injOn]
  simp_rw [degree_sum, sum_image hp.injOn]

#print axioms contacts_insert
#print axioms contacts_image

end ContactProofs.PaperA
