/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Caps

/-! # Pairs of sign masks up to permutation of the coordinates -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {s t s' t' : Finset (Fin d)}

/-- Two colorings with equal class sizes differ by a permutation. -/
theorem permute_colors {κ : Type*} [Fintype κ] (f g : Fin d → κ)
    (h : ∀ c, (univ.filter fun i => f i = c).card = (univ.filter fun i => g i = c).card) :
    ∃ p : Equiv.Perm (Fin d), ∀ i, g (p i) = f i := by
  have e : ∀ c, {i // f i = c} ≃ {i // g i = c} := fun c =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact h c)
  exact ⟨Equiv.ofFiberEquiv e,fun i => Equiv.ofFiberEquiv_map e i⟩

theorem hamming_inter (s t : Finset (Fin d)) :
    hamming s t + 2 * (s ∩ t).card = s.card + t.card := by
  have h1 : Disjoint (s \ t) (t \ s) := by
    rw [disjoint_left]
    intro x hx hy
    exact (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  have h2 := card_sdiff_add_card_inter s t
  have h3 := card_sdiff_add_card_inter t s
  rw [inter_comm] at h3
  rw [hamming, card_union_of_disjoint h1]
  omega

theorem color_count (e : Fin d) (he : e ∉ s) (hf : e ∉ t) (a b c : Prop) :
    (univ.filter fun i : Fin d => ((i = e) = a ∧ (i ∈ s) = b ∧ (i ∈ t) = c)).card =
      if a then (if b ∨ c then 0 else 1)
      else if b then (if c then (s ∩ t).card else s.card - (s ∩ t).card)
      else if c then t.card - (s ∩ t).card else d - (s.card + t.card - (s ∩ t).card) - 1 := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    simp only [ha, hb, hc, eq_iff_iff, iff_true, iff_false, if_true, if_false, or_true, true_or,
      or_false, or_self]
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro i _ ⟨rfl,h,_⟩
    exact he h
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro i _ ⟨rfl,h,_⟩
    exact he h
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro i _ ⟨rfl,_,h⟩
    exact hf h
  · rw [card_eq_one]
    refine ⟨e,?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl,he,hf⟩
  · congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_inter]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨fun hh => he (hh ▸ h.1),h⟩
  · have h2 := card_sdiff_add_card_inter s t
    have : (univ.filter fun i : Fin d => ¬ i = e ∧ i ∈ s ∧ ¬ i ∈ t) = s \ t := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · exact fun h => h.2
      · intro h
        exact ⟨fun hh => he (hh ▸ h.1),h⟩
    rw [this]
    omega
  · have h2 := card_sdiff_add_card_inter t s
    rw [inter_comm] at h2
    have : (univ.filter fun i : Fin d => ¬ i = e ∧ ¬ i ∈ s ∧ i ∈ t) = t \ s := by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_sdiff]
      constructor
      · exact fun h => ⟨h.2.2,h.2.1⟩
      · intro h
        exact ⟨fun hh => hf (hh ▸ h.1),h.2,h.1⟩
    rw [this]
    omega
  · have : (univ.filter fun i : Fin d => ¬ i = e ∧ ¬ i ∈ s ∧ ¬ i ∈ t) =
        (univ \ (s ∪ t)).erase e := by
      ext i
      simp [mem_erase, mem_sdiff, mem_union]
    have h2 := card_union_add_card_inter s t
    rw [this, card_erase_of_mem (by simp [he,hf]), card_sdiff_of_subset (subset_univ _),
      card_univ, Fintype.card_fin]
    omega

/-- Two pairs of masks avoiding a marked coordinate are equivalent as soon as the sizes and the
Hamming distances agree. -/
theorem permute_pair {e f : Fin d} (hes : e ∉ s) (het : e ∉ t) (hfs : f ∉ s') (hft : f ∉ t')
    (hs : s.card = s'.card) (ht : t.card = t'.card) (hh : hamming s t = hamming s' t') :
    ∃ p : Equiv.Perm (Fin d), p e = f ∧ (∀ i, p i ∈ s' ↔ i ∈ s) ∧ ∀ i, p i ∈ t' ↔ i ∈ t := by
  have hi : (s ∩ t).card = (s' ∩ t').card := by
    have := hamming_inter s t
    have := hamming_inter s' t'
    omega
  obtain ⟨p,hp⟩ := permute_colors (κ := Prop × Prop × Prop)
    (fun i => (i = e, i ∈ s, i ∈ t)) (fun i => (i = f, i ∈ s', i ∈ t')) (by
      rintro ⟨a,b,c⟩
      simp only [Prod.mk.injEq]
      rw [color_count e hes het, color_count f hfs hft, hs, ht, hi])
  simp only [Prod.mk.injEq, eq_iff_iff] at hp
  exact ⟨p,(hp e).1.mpr rfl,fun i => (hp i).2.1,fun i => (hp i).2.2⟩

/-- The same without a marked coordinate, when one is free on both sides. -/
theorem permute_two (hs : s.card = s'.card) (ht : t.card = t'.card)
    (hh : hamming s t = hamming s' t') (hf : s.card + t.card < d) :
    ∃ p : Equiv.Perm (Fin d), (∀ i, p i ∈ s' ↔ i ∈ s) ∧ ∀ i, p i ∈ t' ↔ i ∈ t := by
  have free : ∀ a b : Finset (Fin d), a.card + b.card < d → ∃ e, e ∉ a ∧ e ∉ b := by
    intro a b hab
    have : (a ∪ b).card < (univ : Finset (Fin d)).card := by
      rw [card_univ, Fintype.card_fin]
      exact (card_union_le a b).trans_lt hab
    obtain ⟨e,_,he⟩ := exists_mem_notMem_of_card_lt_card this
    simp only [mem_union, not_or] at he
    exact ⟨e,he⟩
  obtain ⟨e,h1,h2⟩ := free s t hf
  obtain ⟨f,h3,h4⟩ := free s' t' (by omega)
  obtain ⟨p,_,hp⟩ := permute_pair h1 h2 h3 h4 hs ht hh
  exact ⟨p,hp⟩

/-- Masks of equal size with a prescribed Hamming distance, avoiding one coordinate. -/
theorem mask_pair {h l : ℕ} (hl : l ≤ h) (hd : h + l < d) :
    ∃ (e : Fin d) (s t : Finset (Fin d)), e ∉ s ∧ e ∉ t ∧ s.card = h ∧ t.card = h ∧
      hamming s t = 2*l := by
  let m : (a b : ℕ) → Finset (Fin d) := fun a b => univ.filter fun i => a ≤ i.val ∧ i.val < b
  have hm : ∀ a b, a ≤ b → b ≤ d → (m a b).card = b - a := by
    intro a b hab hb
    have : (m a b).map Fin.valEmbedding = Ico a b := by
      ext x
      simp only [m, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact hi
      · intro hx
        exact ⟨⟨x,by omega⟩,hx,rfl⟩
    rw [← card_map Fin.valEmbedding, this, Nat.card_Ico]
  have hs := hm 0 h (by omega) (by omega)
  have ht := hm l (h+l) (by omega) (by omega)
  have hi : m 0 h ∩ m l (h+l) = m l h := by
    ext x
    simp only [m, mem_inter, mem_filter, mem_univ, true_and]
    omega
  have hii := hm l h hl (by omega)
  have hh := hamming_inter (m 0 h) (m l (h+l))
  rw [hi, hii, hs, ht] at hh
  refine ⟨⟨h+l,hd⟩,m 0 h,m l (h+l),?_,?_,by omega,by omega,by omega⟩
  · simp [m]
  · simp [m]

#print axioms permute_pair
#print axioms permute_two
#print axioms mask_pair

end ContactProofs.PaperA
