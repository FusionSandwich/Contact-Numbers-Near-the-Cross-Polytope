/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Glue

open Classical Finset
namespace ContactProofs.Values

lemma line_upper (X : Finset (E 1)) : contacts X ≤ X.card - 1 := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨x,hx,hmin⟩ := X.exists_min_image (fun z => z 0) hn
    have right : ∀ y ∈ X, dist x y = 1 → y 0 = x 0 + 1 := by
      intro y hy he
      have h := coord_dist_sq x y
      rw [he, Fin.sum_univ_one] at h
      have : x 0 ≤ y 0 := hmin y hy
      nlinarith
    have hd : degree X x ≤ 1 := by
      apply card_le_one.mpr
      intro y hy z hz
      obtain ⟨hy,hey⟩ := mem_filter.mp hy
      obtain ⟨hz,hez⟩ := mem_filter.mp hz
      ext i
      fin_cases i
      exact (right y hy hey).trans (right z hz hez).symm
    have h := ih (X.erase x) (erase_ssubset hx)
    rw [card_erase_of_mem hx] at h
    by_cases hc : X.card = 1
    · have hz : X.erase x = ∅ := card_eq_zero.mp (by rw [card_erase_of_mem hx,hc])
      rw [← insert_erase hx, hz]
      simp
    · have := card_pos.mpr hn
      rw [edge_remove hx]
      omega

/-- Consecutive sites on a line, built by gluing on one point. -/
theorem line_proof : Values.line := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    have hu : ∀ e ∈ contactCounts 1 (n+1), e ≤ n+1-1 := by
      rintro e ⟨X,hX,_,rfl⟩
      rw [← hX]
      exact line_upper X
    have one : 0 ∈ contactCounts 1 1 :=
      ⟨{0},by simp,by simp [Separated],edge_one _⟩
    refine ⟨?_,hu⟩
    by_cases h : n = 0
    · subst n; exact one
    obtain ⟨e,he,hg⟩ := glue_proof 1 n 1 (n-1) 0 (by decide) (by omega)
      (by decide) (ih (by omega)).1 one
    have := hu e he
    rwa [show n+1-1 = e by omega]

end ContactProofs.Values
