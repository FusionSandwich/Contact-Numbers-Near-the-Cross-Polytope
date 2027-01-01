/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.StabilityCompact
import ContactProofs.PaperA.RigidityList

/-! # Theorem `th:stable`: rigidity and stability at the second offset -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d n : ℕ}

/-- Number of unordered pairs of different points with squared distance at most `1 + δ`. -/
def shortPairs (δ : ℝ) (X : Finset (E d)) : ℕ :=
  (X.offDiag.filter fun a => dist a.1 a.2 ^ 2 ≤ 1 + δ).card / 2

/-- Linear stability of the contact maximum `f` at `n` points in dimension `d`: every separated
set with at least `f` short pairs is within `C δ` of a set with `f` contacts, point by point,
and its short pairs are exactly the contacts of that set. -/
def Stable (d n f : ℕ) : Prop :=
  ∃ δ₀ > 0, ∃ C : ℝ, ∀ δ, 0 ≤ δ → δ ≤ δ₀ → ∀ X : Finset (E d), X.card = n → Separated X →
    f ≤ shortPairs δ X → ∃ φ : E d → E d, Set.InjOn φ X ∧ (X.image φ).card = n ∧
      Separated (X.image φ) ∧ contacts (X.image φ) = f ∧ (∀ x ∈ X, dist x (φ x) ≤ C * δ) ∧
      ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (dist x y ^ 2 ≤ 1 + δ ↔ dist (φ x) (φ y) = 1)

/-- Rigidity of all sets with `f` contacts, where `f` is the maximum, gives stability. -/
theorem stable_of_rigid {f : ℕ} (hmax : IsMaxContacts d (n+1) f)
    (hr : ∀ X : Finset (E d), X.card = n+1 → Separated X → contacts X = f → Rigid X) :
    Stable d (n+1) f := by
  have himg : ∀ p : Fin (n+1) → E d, SepL p → (univ.image p).card = n+1 := fun p hp => by
    rw [card_image_of_injective _ hp.injective, card_univ, Fintype.card_fin]
  obtain ⟨δ₀,hδ₀,C,h⟩ := stability_labelled (d := d) (n := n) (f := f)
    (fun p hp => hmax.2 ⟨univ.image p,himg p hp,(image_packing hp).2,hp.contacts⟩)
    (fun p hp hf => rigidL_of_rigid hp.injective
      (hr _ (himg p hp) (image_packing hp).2 (hp.contacts.trans hf)))
  refine ⟨δ₀,hδ₀,C,?_⟩
  intro δ h0 hδ X hn hX hf
  let e : Fin (n+1) ≃ X := (X.equivFinOfCardEq hn).symm
  let p : Fin (n+1) → E d := fun i => (e i).val
  have hpi : Function.Injective p := Subtype.val_injective.comp e.injective
  have hpX : univ.image p = X := by
    ext x
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    · intro hx
      exact ⟨e.symm ⟨x,hx⟩,by simp [p]⟩
  have hp : SepL p := fun i j hij => hX (e i).property (e j).property (hpi.ne hij)
  have hcount : shortPairs δ X = (pairsL δ p).card := by
    rw [shortPairs, ← hpX, half_offDiag hpi (fun x y => dist x y ^ 2 ≤ 1 + δ)
      (fun x y => by rw [dist_comm])]
    rfl
  obtain ⟨q,hq,hqf,heq,hd⟩ := h δ h0 hδ p hp (by rwa [← hcount])
  let φ : E d → E d := fun x => q (Function.invFun p x)
  have hφ : ∀ i, φ (p i) = q i := fun i => by
    simp only [φ]
    rw [Function.leftInverse_invFun hpi i]
  have hφX : X.image φ = univ.image q := by
    rw [← hpX, image_image]
    exact image_congr fun i _ => hφ i
  refine ⟨φ,?_,by rw [hφX]; exact himg q hq,by rw [hφX]; exact (image_packing hq).2,
    by rw [hφX]; exact hq.contacts.trans hqf,?_,?_⟩
  · rw [← hpX]
    intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [hφ, hφ] at hxy
    rw [hq.injective hxy]
  · rw [← hpX]
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [hφ]
    exact hd i
  · rw [← hpX]
    intro x hx y hy hxy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    rw [hφ, hφ]
    have hij : i ≠ j := fun he => hxy (congrArg p he)
    have key : ∀ a b : Fin (n+1), a < b →
        (dist (p a) (p b) ^ 2 ≤ 1 + δ ↔ dist (q a) (q b) = 1) := by
      intro a b hab
      rw [← hq.contact hab.ne]
      have h1 : (a,b) ∈ pairsL δ p ↔ (a,b) ∈ pairsL 0 q := by rw [heq]
      rw [mem_pairsL, mem_pairsL] at h1
      simpa [hab] using h1
    rcases lt_or_gt_of_ne hij with h1 | h1
    · exact key i j h1
    · rw [dist_comm (p i), dist_comm (q i)]
      exact key j i h1

/-- Theorem `th:stable`. -/
def RigidityStability : Prop := ∀ d : ℕ, 5 ≤ d →
  (∀ X : Finset (E d), MaximizesTwo X → Rigid X) ∧ Stable d (2*d+2) (twoMoreValue d)

theorem rigidity_stability : RigidityStability := by
  intro d hd
  refine ⟨two_rigid d hd,?_⟩
  exact stable_of_rigid (n := 2*d+1) (second_value (show 4 ≤ d by omega)) fun X hn hX hc =>
    two_rigid d hd X ((maximizesTwo_iff hd).mpr ⟨hn,hX,hc⟩)

#print axioms rigidity_stability

end ContactProofs.PaperA
