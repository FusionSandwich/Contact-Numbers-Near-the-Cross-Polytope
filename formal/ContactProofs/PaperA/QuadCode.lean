/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ThreeSigns
import ContactProofs.PaperA.Outside

/-! # Equidistant words of length four in the interior case -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
open TripleSign
abbrev FourWord := TripleSign × Bool

def fourFlips (s t : FourWord) : ℕ :=
  flips s.1 t.1 + if s.2 = t.2 then 0 else 1

/-- Forgetting the last bit and quotienting the first three by
simultaneous reversal is injective at Hamming distance two. -/
def fourClass (s : FourWord) : Bool × Bool :=
  (s.1.1 == s.1.2.1,s.1.1 == s.1.2.2)

set_option maxHeartbeats 1500000 in
theorem four_triangle : ∀ s t u : FourWord, 0 < fourFlips s t →
    fourFlips s t = fourFlips s u → fourFlips s t = fourFlips t u →
    fourClass s ≠ fourClass t := by
  decide +kernel

theorem four_code {α : Type*} {O : Finset α} (hn : 5 ≤ O.card)
    (w : α → FourWord) {k : ℕ} (hk : 0 < k)
    (hd : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → fourFlips (w x) (w y) = k) : False := by
  have hi : Set.InjOn (fun x => fourClass (w x)) (↑O : Set α) := by
    intro x hx y hy he
    change x ∈ O at hx
    change y ∈ O at hy
    by_contra hne
    have hm : y ∈ O.erase x := mem_erase.mpr ⟨fun e => hne e.symm,hy⟩
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((O.erase x).erase y).card by
      rw [card_erase_of_mem hm,card_erase_of_mem hx]; omega)
    obtain ⟨hzy,hz⟩ := mem_erase.mp hz
    obtain ⟨hzx,hz⟩ := mem_erase.mp hz
    have h := hd x hx y hy hne
    exact four_triangle (w x) (w y) (w z) (h.symm ▸ hk) (h.trans (hd _ hx _ hz hzx.symm).symm)
      (h.trans (hd _ hy _ hz hzy.symm).symm) he
  have h := card_le_univ (O.image fun x => fourClass (w x))
  rw [card_image_of_injOn hi,show Fintype.card (Bool × Bool) = 4 by decide] at h
  omega

theorem sign_inner (s t : TripleSign) :
    value s.1 * value t.1 + value s.2.1 * value t.2.1 + value s.2.2 * value t.2.2 =
      3 - 2 * (flips s t : ℝ) := by
  linarith only [TripleSign.distance s t,square s.1,square s.2.1,square s.2.2,
    square t.1,square t.2.1,square t.2.2]

/-- An exterior simplex with the indicated dot products would
give five equidistant words. -/
theorem not_four_words {d : ℕ} {O : Finset (E d)} {c : E d} (hn : 5 ≤ O.card)
    (ht : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → dist x y = 1)
    (hp : ∀ x ∈ O, 0 < excess c x) (w : E d → FourWord) (L : ℝ)
    (h : ∀ x ∈ O, ∀ y ∈ O, ⟪ray c x,ray c y⟫ = L - 2*(fourFlips (w x) (w y) : ℝ)) :
    False := by
  have hl (x) (hx : x ∈ O) : ‖ray c x‖^2 = L := by
    rw [← real_inner_self_eq_norm_sq,h x hx x hx]
    simp [fourFlips,flips]
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < O.card by omega)
  have hf (x) (hx : x ∈ O) (y) (hy : y ∈ O) (hne : x ≠ y) :
      4*(fourFlips (w x) (w y) : ℝ)*excess c a ^ 2 = 2 := by
    have hh : ‖ray c x - ray c y‖^2 = 4*(fourFlips (w x) (w y) : ℝ) := by
      rw [norm_sub_sq_real,hl x hx,hl y hy,h x hx y hy]
      ring
    rw [← same_excess (hp _ hx) (hp _ ha) ((hl _ hx).trans (hl _ ha).symm)]
    exact (repeated_signs (hp _ hx) (hp _ hy) ((hl _ hx).trans (hl _ hy).symm)
      (ht x hx y hy hne) hh).1
  have he := hf a ha b hb hab
  apply four_code hn w (k := fourFlips (w a) (w b))
  · by_contra! h0
    rw [show fourFlips (w a) (w b) = 0 by omega] at he
    norm_num at he
  · intro x hx y hy hne
    have hv := (hf x hx y hy hne).trans he.symm
    have hh := mul_right_cancel₀ (pow_ne_zero 2 (hp a ha).ne') hv
    exact_mod_cast (mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) hh)

#print axioms four_triangle
#print axioms not_four_words

end ContactProofs.PaperA
