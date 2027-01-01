/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FreeCoordinate
import ContactProofs.PaperA.HybridConverse
import ContactProofs.PaperA.CapOrbits

/-! # Normal form of every maximizing hybrid -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

/-- Flip precisely the negative saturated coordinates. On the one remaining
coordinate use the sign of the cap. -/
theorem orient_hybrid (v : Fin d → ℝ) (s : Finset (Fin d)) (e : Fin d)
    (hl : |v e| < height v) (hh : ∀ i, i ≠ e → |v i| = height v) :
    ∃ (m : Finset (Fin d)) (u : ℝ), e ∉ ((m \ s) ∪ (s \ m)) ∧ |u| < height v ∧
      signed (Equiv.refl _) m (site v) = site (profile e (height v) u) ∧
      (∑ i, profile e (height v) u i ^ 2) = 1 + 2 * height v := by
  let m := univ.filter (fun i => if i = e then i ∈ s else v i < 0)
  let u := if e ∈ s then -v e else v e
  have hm : e ∈ m ↔ e ∈ s := by simp [m]
  have he : e ∉ ((m \ s) ∪ (s \ m)) := by simp [hm]
  have hu : |u| = |v e| := by unfold u; split <;> simp
  refine ⟨m,u,he,hu.trans_lt hl,?_,?_⟩
  · rw [signed_site]
    apply congrArg site
    funext i
    change (if i ∈ m then -v i else v i) = profile e (height v) u i
    by_cases hi : i = e
    · subst i
      simp [profile,u,hm]
    · have hm' : i ∈ m ↔ v i < 0 := by simp [m,hi]
      rw [profile,if_neg hi,← hh i hi]
      by_cases h : v i < 0
      · rw [if_pos (hm'.mpr h),abs_of_neg h]
      · rw [if_neg (mt hm'.mp h),abs_of_nonneg (le_of_not_gt h)]
  · rw [← height_equation v]
    apply sum_congr rfl
    intro i _
    by_cases hi : i = e
    · subst i
      rw [profile,if_pos rfl,← sq_abs u,hu,sq_abs]
    · rw [profile,if_neg hi,← hh i hi,sq_abs]

/-- The hybrid case in the section on completions. -/
theorem hybrid_normal (hd : 5 ≤ d) (s : Finset (Fin d)) (y : E d)
    (hy : ∀ z ∈ cross d, 1 ≤ dist y z) (hc : degree (cross d) y = d-1)
    (ht : dist y (cap s) = 1) :
    ¬ Values.OddSquare d ∧ ∃ (e : Fin d) (t : Finset (Fin d)),
      e ∉ t ∧ t.card = ⌊threshold d⌋₊ ∧
      Congruent (completion (cap t) (hybrid e t.card)) (completion (cap s) y) := by
  obtain ⟨v,rfl⟩ := site_surjective y
  have hv := (site_separated_iff v).mp hy
  have ha := height_pos (by omega) hv
  obtain ⟨e,hl,hh⟩ := free_coordinate (by omega) hv hc
  obtain ⟨m,u,he,hu,hz,hn⟩ := orient_hybrid v s e hl hh
  let g := signed (Equiv.refl (Fin d)) m
  have hg := g.isometry.dist_eq (site v) (cap s)
  unfold g at hg
  rw [hz,flip_cap,ht] at hg
  obtain ⟨ho,hk,hform⟩ := profile_unique hd he ha hu hn hg
  have h := completion_map _ (signed_cross (Equiv.refl _) m) (cap s) (site v)
  rw [flip_cap,hz,hform] at h
  exact ⟨ho,e,_,he,hk,h.symm⟩

#print axioms hybrid_normal

end ContactProofs.PaperA
