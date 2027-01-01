/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.DepthStep

/-! # A uniform reverse form of the ceiling recurrence in Lemma `j3:depth` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- Three simultaneous lower bounds. In terms of c=e-b these are
c ≥ 2r+t, 3c+b ≥ 10r+5t and 2e ≥ 10r+5t. -/
def DepthCost (r t b e : ℕ) : Prop :=
  b+2*r+t ≤ e ∧ 10*r+5*t+2*b ≤ 3*e ∧ 10*r+5*t ≤ 2*e

theorem depth_step {r t b e b' e' k : ℕ} (hc : DepthCost r t b' e')
    (hb : b' < b) (hdrop : e'+b+k ≤ e+b'+1)
    (h3 : 3 ≤ k) (h4 : 3*b < 2*e → 4 ≤ k) (h5 : 4*b < 2*e → 5 ≤ k) :
    DepthCost (r+1) t b e := by
  obtain ⟨ha,hb',he'⟩ := hc
  have h₁ : b+2*(r+1)+t ≤ e := by omega
  have h₂ : 10*(r+1)+5*t+2*b ≤ 3*e := by
    by_cases h : 3*b < 2*e
    · have := h4 h; omega
    · omega
  refine ⟨h₁,h₂,?_⟩
  by_cases h : 4*b < 2*e
  · have := h5 h; omega
  · omega

variable {d t : ℕ} {X S U : Finset (E d)} {D : E d → Finset (E d)}

theorem depth_cost (r : ℕ) (ht : t ≤ 1) (h : Deletions S U D)
    (hp : Deep S t) (hn : d+4+t+r ≤ S.card) :
    DepthCost r t (central S D).card (noncontacts (central S D)) := by
  induction r generalizing S U D with
  | zero =>
    have he := h.base_excess ht (by omega)
    have hb := h.family.two_le
    unfold DepthCost
    omega
  | succ r ih =>
    obtain ⟨v,hv,h3,h4,h5⟩ := h.pick (by omega)
    obtain ⟨V,D',h',hb,he⟩ := h.child hp (by omega) hv
    have hn' : d+4+t+r ≤ (S.erase v).card := by
      rw [card_erase_of_mem (central_sub _ _ hv)]
      omega
    exact depth_step (ih h' (hp.subset (erase_subset v S)) hn') hb he h3 h4 h5

/-- No width hypothesis is needed in this estimate. -/
theorem Deep.cost (hp : Deep X t) (hX : Separated X) (r : ℕ) (ht : t ≤ 1)
    (hn : d+4+t+r ≤ X.card) : 10*r+5*t ≤ 2*noncontacts X := by
  obtain ⟨U,D,h⟩ := (hp.robust (by omega)).data hX
  have he := (depth_cost r ht h hp hn).2.2
  exact he.trans (Nat.mul_le_mul_left 2 (noncontacts_mono (central_sub _ _)))

/-- The small endpoint in dimension six needs one additional unit.
Equality forces the first child to have at most ten central vertices. -/
theorem six_depth_cost (h : Deletions S U D) (hp : Deep S 0)
    (hn : d+4+5 ≤ S.card) (hu : 12 ≤ U.card) : 26 ≤ noncontacts S := by
  have he := (depth_cost (t := 0) 5 (by decide) h hp (by omega)).2.2
  have hmono := h.root.linked.cycle_mono h.family.subset h.family.nonempty
  have hb := card_le_card h.family.subset
  have hx := noncontacts_mono h.root.subset
  by_contra! hl
  have hc : 12 ≤ (central S D).card := by omega
  have hsize := (depth_cost (t := 0) 5 (by decide) h hp (by omega)).2.1
  obtain ⟨v,hv,_,_,h5⟩ := h.pick (by omega)
  have hdeg := h5 (by omega)
  obtain ⟨V,D',h',hb',he'⟩ := h.child hp (by omega) hv
  have hn' : d+4+0+4 ≤ (S.erase v).card := by
    rw [card_erase_of_mem (central_sub _ _ hv)]
    omega
  obtain ⟨_,h₂,h₃⟩ := depth_cost (t := 0) 4 (by decide) h' (hp.subset (erase_subset v S)) hn'
  omega

#print axioms depth_cost
#print axioms Deep.cost
#print axioms six_depth_cost

end ContactProofs.PaperA
