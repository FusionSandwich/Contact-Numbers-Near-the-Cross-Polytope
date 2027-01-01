/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Basic
import ContactProofs.PaperA.DepthCost
import ContactProofs.PaperA.WidthThree

/-! # Deletion endpoints in Lemma `j3:depth` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

/-- The endpoint after at most n−l deletions. -/
def Reaches (X : Finset (E d)) (l : ℕ) : Prop :=
  ∃ Y ⊆ X, l ≤ Y.card ∧ ∀ C ∈ components (N Y), ¬ Supercritical (N Y) C

theorem reaches_of_not_deep {t : ℕ} (h : ¬ Deep X t) : Reaches X (d+3+t) := by
  unfold Reaches
  by_contra! hn
  apply h
  intro Y hy hsize
  obtain ⟨C,hc,hs⟩ := hn Y hy hsize
  exact ⟨partPoints C,C,hc,hs,rfl⟩

theorem depth_two (hd : 5 ≤ d) (hn : X.card = 2*d+2) (hX : Separated X)
    (he : noncontacts X ≤ 3*d+1) : Reaches X (if d ≤ 6 then d+3 else d+4) := by
  by_cases h : d ≤ 6
  · rw [if_pos h]
    obtain ⟨C,hc,hs⟩ := exists_supercritical X hX (by omega) (by omega)
    have hU : HeavyPart X (partPoints C) := ⟨C,hc,hs,rfl⟩
    exact deletion_endpoint hd hX hn he hU (hU.width hX hd hn he)
  · rw [if_neg h]
    apply reaches_of_not_deep (t := 1)
    intro hp
    have := hp.cost hX (d-3) (by decide) (by omega)
    omega

theorem depth_small (hd : 6 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 4*d+1) : Reaches X (d+3) := by
  apply reaches_of_not_deep (t := 0)
  intro hp
  have := hp.cost hX (d-1) (by decide) (by omega)
  have h6 : d = 6 := by omega
  obtain ⟨U,D,H⟩ := (hp.robust (by omega)).data hX
  have hu := H.root.width_three hX (by omega) hn he
  have hh := six_depth_cost H hp (by omega) (by omega)
  omega

theorem depth_large (hd : 8 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 4*d+1) (h8 : d = 8 → noncontacts X ≤ 31) :
    Reaches X (d+4) := by
  apply reaches_of_not_deep (t := 1)
  intro hp
  have hmin := hp.cost hX (d-2) (by decide) (by omega)
  by_cases h : d = 8
  · have := h8 h; omega
  · omega

/-- All five rows of Lemma `j3:depth`. -/
def DepthLemma : Prop :=
  (∀ d : ℕ, 5 ≤ d → ∀ X : Finset (E d), X.card = 2*d+2 → Separated X →
    noncontacts X ≤ 3*d+1 → Reaches X (if d ≤ 6 then d+3 else d+4)) ∧
  (∀ d : ℕ, 6 ≤ d → ∀ X : Finset (E d), X.card = 2*d+3 → Separated X →
    noncontacts X ≤ 4*d+1 → (d = 8 → noncontacts X ≤ 31) →
    Reaches X (if d ≤ 7 then d+3 else d+4))

theorem depth_lemma : DepthLemma := by
  refine ⟨fun _ hd _ hn hX he => depth_two hd hn hX he,?_⟩
  intro d hd X hn hX he h8
  split
  · exact depth_small hd hn hX he
  · exact depth_large (by omega) hn hX he h8

#print axioms depth_two
#print axioms depth_small
#print axioms depth_large
#print axioms depth_lemma

end ContactProofs.PaperA
