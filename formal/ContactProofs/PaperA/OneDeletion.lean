/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Width
import ContactProofs.PaperA.Deletion
import ContactProofs.PaperA.SphereCases
import ContactProofs.PaperA.OneCore

/-! # The first offset via the block and sphere budgets -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X U : Finset (E d)}

/-- At offset one the lower budget has only one possible endpoint for a
section of at least d+3 points. -/
theorem first_sphere (hd : 3 ≤ d) (hX : Separated X) (hn : X.card = 2*d+1)
    (he : noncontacts X ≤ 2*d) (hp : ¬ Persists X) : ContainsCross X := by
  unfold Persists at hp
  push Not at hp
  obtain ⟨Y,hy,hsize,hno⟩ := hp
  have hh : ∀ C ∈ components (N Y), ¬ Supercritical (N Y) C := by
    intro C hc hs
    exact hno (partPoints C) ⟨C,hc,hs,rfl⟩
  obtain ⟨c,hc⟩ := extract_center hX hy (by omega) hh
  let Z := sphereSlice X c
  have hz : Z ⊆ X := slice_subset X c
  have hZ := separated_subset hX hz
  have hs : OnSphere Z c := slice_sphere X c
  have hhi := hs.size_le hZ
  have hlo : Y.card ≤ Z.card := card_le_card hc
  let i := X.card - Z.card
  let a := (criticalParts (N Z)).card
  have hb : (i+1)*a ≤ 2*d := (sphere_budget_simple hX c).trans he
  have ha : Z.card - d ≤ a := (hs.critical_bounds hZ).1
  have hi : i + Z.card = 2*d+1 := by unfold i; omega
  have h1 : 1 ≤ i := by omega
  have h2 : i + 2 ≤ d := by omega
  have h3 : d+1 ≤ a+i := by omega
  have h4 : i = 1 := by
    by_contra ht
    have h5 : 2 ≤ i := by omega
    have h6 : i*d+1 ≤ i^2+d := by nlinarith only [Nat.mul_le_mul_left (i+1) h3,hb]
    have h7 : (i-1) + 1 = i := by omega
    nlinarith only [h5,h6,h7,Nat.mul_le_mul_left (i-1) h2,
      Nat.mul_le_mul_right i h7.ge,Nat.mul_le_mul_right d h7.le]
  exact (containsCross_iff X).mpr ⟨Z,hz,hs.full_cross hZ (by omega)⟩

/-- The complement of a heavy component, even with one point added,
is independent. Thus at least d+1 points are in the heavy component. -/
theorem HeavyPart.first_min (h : HeavyPart X U) (hX : Separated X) (hn : X.card = 2*d+1) :
    d+1 ≤ U.card := by
  obtain ⟨x,hx⟩ := h.linked.1
  have hi := h.independent hX (insert_subset (h.subset hx) (sdiff_subset : X \ U ⊆ X))
    (x := x) (by
      intro z hz hm
      exact (mem_insert.mp hz).resolve_right (fun hh => (mem_sdiff.mp hh).2 hm))
  have hsize := affine_size hi
  rw [card_insert_of_notMem (fun hh => (mem_sdiff.mp hh).2 hx),card_sdiff_of_subset h.subset] at hsize
  omega

/-- If no large section is available, the initial heavy component has
at most six vertices. The bound improves to five if one edge is saved. -/
theorem first_small (hd : 3 ≤ d) (hX : Separated X) (hn : X.card = 2*d+1)
    (hp : Persists X) :
    ∃ U, HeavyPart X U ∧ d+1 ≤ U.card ∧ noncontacts U + 6 ≥ U.card + 2*d := by
  obtain ⟨U,D,h⟩ := (hp.robust (by omega)).data hX
  have hb := cycle_chain (d-3) h hp (by omega)
  have ht := h.root.linked.cycle_mono h.family.subset h.family.nonempty
  exact ⟨U,h.root,h.root.first_min hX hn,by omega⟩

/-- In dimensions at least four the small component would lie on the
circle of Lemma `lem:geometry`, contradicting its size. -/
theorem first_contains (hd : 4 ≤ d) (hX : Separated X) (hn : X.card = 2*d+1)
    (he : noncontacts X ≤ 2*d) : ContainsCross X := by
  apply first_sphere (by omega) hX hn he
  intro hp
  obtain ⟨U,hu,hl,hb⟩ := first_small (by omega) hX hn hp
  have hi := hu.independent hX (sdiff_subset : X \ U ⊆ X)
    (x := 0) (fun _ hz hm => ((mem_sdiff.mp hz).2 hm).elim)
  have hc := (noncontacts_mono hu.subset).trans he
  have hw := card_sdiff_of_subset hu.subset
  have hm := common_plane hd (separated_subset hX sdiff_subset) hi (by omega)
    (separated_subset hX hu.subset) (fun _ hx _ hy => hu.touches hX hx hy)
  omega

theorem first_value_upper (hd : 4 ≤ d) (hX : Separated X) (hn : X.card = 2*d+1)
    (he : 2*d^2-d ≤ contacts X) :
    contacts X = 2*d^2-d ∧
      ∃ s : Finset (Fin d), Congruent (insert (cap s) (cross d)) X := by
  have h : noncontacts X ≤ 2*d := by
    rw [noncontacts,hn,choose_one_offset]
    omega
  obtain ⟨hu,hc⟩ := one_core (by omega) hX hn (first_contains hd hX hn h)
  exact ⟨hu.antisymm he,hc (hu.antisymm he)⟩

#print axioms first_small
#print axioms first_value_upper
end ContactProofs.PaperA
