/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The three free signs in the three-pair case of Theorem `th:contain` -/

open Finset
namespace ContactProofs.PaperA

abbrev TripleSign := Bool × Bool × Bool

namespace TripleSign

def origin : TripleSign := (true,true,true)
def first : TripleSign := (true,false,false)
def second : TripleSign := (false,true,false)
def third : TripleSign := (false,false,true)
def even : Finset TripleSign := {origin,first,second,third}

def flips (s t : TripleSign) : ℕ :=
  (if s.1 = t.1 then 0 else 1) + (if s.2.1 = t.2.1 then 0 else 1) +
    (if s.2.2 = t.2.2 then 0 else 1)

set_option maxHeartbeats 1000000 in
theorem triangle : ∀ s t u : TripleSign, 0 < flips s t →
    flips s t = flips s u → flips s t = flips t u → flips s t = 2 := by
  decide +kernel

theorem even_iff : ∀ s : TripleSign, s ∈ even ↔ s = origin ∨ flips origin s = 2 := by
  decide +kernel

theorem size : even.card = 4 := by decide +kernel

/-- Anchor the first word at +++. An equidistant family of at least
four triples has distance two and exhausts the even words. -/
theorem code {α : Type*} {O : Finset α} {a : α} (ha : a ∈ O) (hn : 4 ≤ O.card)
    (w : α → TripleSign) (hw : w a = origin) {k : ℕ} (hk : 0 < k)
    (hd : ∀ x ∈ O, ∀ y ∈ O, x ≠ y → flips (w x) (w y) = k) :
    k = 2 ∧ O.card = 4 ∧ O.image w = even := by
  classical
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := two_lt_card.mp (show 2 < O.card by omega)
  have hv := hd x hx y hy hxy
  have h2 : k = 2 := hv.symm.trans (triangle _ _ _ (hv.symm ▸ hk)
    (hv.trans (hd x hx z hz hxz).symm) (hv.trans (hd y hy z hz hyz).symm))
  have hi : Set.InjOn w (↑O : Set α) := by
    intro u hu v hv' he
    by_contra hne
    have h := hd u hu v hv' hne
    rw [he] at h
    simp [flips] at h
    omega
  have hs : O.image w ⊆ even := by
    intro t ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ht
    apply (even_iff _).mpr
    by_cases he : a = u
    · exact Or.inl (by rwa [← he])
    · exact Or.inr (by rw [← hw,hd _ ha _ hu he,h2])
  have hc := card_image_of_injOn hi
  have he := eq_of_subset_of_card_le hs (by rw [hc,size]; exact hn)
  exact ⟨h2,by rw [← hc,he,size],he⟩

noncomputable def value (b : Bool) : ℝ := if b then 1 else -1

theorem square (b : Bool) : value b ^ 2 = 1 := by cases b <;> norm_num [value]

theorem cost (b c : Bool) : (value b - value c)^2 =
    4 * ((if b = c then 0 else 1 : ℕ) : ℝ) := by
  cases b <;> cases c <;> norm_num [value]

theorem distance (s t : TripleSign) :
    (value s.1 - value t.1)^2 + (value s.2.1 - value t.2.1)^2 +
      (value s.2.2 - value t.2.2)^2 = 4 * (flips s t : ℝ) := by
  rw [cost,cost,cost,flips,Nat.cast_add,Nat.cast_add]
  ring

end TripleSign
#print axioms TripleSign.triangle
#print axioms TripleSign.code
end ContactProofs.PaperA
