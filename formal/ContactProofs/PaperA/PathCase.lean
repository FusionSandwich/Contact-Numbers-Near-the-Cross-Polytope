/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PathRepeat

/-! # Excluding the path in Theorem `th:contain` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z O : Finset (E d)} {c : E d}

theorem PathFrame.impossible (F : PathFrame Z c) (H : SectionData Z O c) : False := by
  let a := -(1+F.v)/F.u
  let b := -(1+F.u)/F.v
  have ha : a < -1 := path_ratio F.up F.vp F.eqn
  have hb : b < -1 := path_ratio F.vp F.up (by linarith [F.eqn])
  have hdim := H.dim
  have ho := H.outside
  have hd : (d : ℝ) ≤ 6 := by exact_mod_cast (show d ≤ 6 by omega)
  have hs : O ⊆ F.group O 1 1 ∪ F.group O a 1 ∪ F.group O 1 b := by
    intro x hx
    rcases F.alternatives H hx with h|h|h
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,h⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  have h0 : (F.group O 1 1).card ≤ 1 := by
    by_contra! h
    linarith [F.group_repeat H h]
  have hrep : ¬ (1 < (F.group O a 1).card ∧ 1 < (F.group O 1 b).card) := by
    rintro ⟨h,h'⟩
    have h1 : (d : ℝ) - 1 + a^2 = 8 := by linarith [F.group_repeat H h]
    have h2 : (d : ℝ) - 1 + b^2 = 8 := by linarith [F.group_repeat H h']
    exact incompatible_repeats H.dim F.up F.vp F.eqn h1 h2
  obtain ⟨h4,hz,hh⟩ := three_choices (show 4 ≤ O.card by omega) hs h0
    (F.group_size H a 1) (F.group_size H 1 b) hrep
  have h5 : d = 5 := by omega
  have hr : (d : ℝ) = 5 := by exact_mod_cast h5
  rcases hh with h|h
  · have hu := F.group_repeat H h
    have he : a = -2 := by nlinarith only [hu,ha,hr]
    exact F.no_default H h5 (by rw [he]; norm_num : a + 1 = -1) h hz
  · have hu := F.group_repeat H h
    have he : b = -2 := by nlinarith only [hu,hb,hr]
    exact F.no_default H h5 (by rw [he]; norm_num : 1 + b = -1) h hz

theorem no_path (H : SectionData Z O c) {C : Finset Z}
    (hc : C ∈ criticalParts (N Z)) (hn : C.card = 3)
    (hp : ∀ D ∈ criticalParts (N Z), D ≠ C → D.card = 2) : False := by
  obtain ⟨F⟩ := PathFrame.make H hc hn hp
  exact F.impossible H

#print axioms no_path
end ContactProofs.PaperA
