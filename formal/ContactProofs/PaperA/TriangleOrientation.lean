/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManyTriangle
import ContactProofs.PaperA.HybridNormal
import ContactProofs.PaperA.Marked

/-! # Orienting one-axis misses against a common cap -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {x : E d}

theorem flip_twice (s : Finset (Fin d)) (x : E d) :
    signed (Equiv.refl _) s (signed (Equiv.refl _) s x) = x := by
  ext i
  by_cases hi : i ∈ s <;> simp [signed_apply,hi]

theorem OneMiss.flip (h : OneMiss x) (s : Finset (Fin d)) :
    OneMiss (signed (Equiv.refl _) s x) := by
  let g := signed (Equiv.refl (Fin d)) s
  have hc : (cross d).image g = cross d := signed_cross _ _
  constructor
  · intro y hy
    rw [← hc] at hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    change 1 ≤ dist (g x) (g z)
    rw [g.isometry.dist_eq]
    exact h.1 z hz
  · have he := degree_isometry g (cross d) x
    rw [hc,h.2] at he
    exact he

theorem flip_hybrid {s : Finset (Fin d)} {e : Fin d} (he : e ∉ s) (m : ℕ) :
    signed (Equiv.refl _) s (hybrid e m) =
      site (markedWord e s (hybridT d m) (hybridU d m)) := by
  rw [hybrid,signed_site]
  apply congrArg site
  funext i
  by_cases hi : i = e
  · subst i
    simp [he,markedWord,hybridVector]
  · simp [hi,markedWord,hybridVector]

/-- In the frame in which the cap is positive, every one-axis miss
meeting it has the same two parameters. -/
theorem OneMiss.oriented (h : OneMiss x) (hd : 5 ≤ d) (ht : dist x (cap ∅) = 1) :
    ∃ (e : Fin d) (s : Finset (Fin d)),
      x = site (markedWord e s (hybridT d ⌊threshold d⌋₊) (hybridU d ⌊threshold d⌋₊)) := by
  obtain ⟨v,e,rfl,ha,hl,hh⟩ := h.coords (by omega)
  obtain ⟨s,u,he,hu,hz,hn⟩ := orient_hybrid v ∅ e hl hh
  have hs : e ∉ s := by simpa using he
  have hg := (signed (Equiv.refl (Fin d)) s).isometry.dist_eq (site v) (cap ∅)
  rw [hz,flip_cap,ht] at hg
  have hh' : dist (site (profile e (height v) u)) (cap s) = 1 := by simpa using hg
  obtain ⟨_,hm,hform⟩ := profile_unique hd hs ha hu hn hh'
  refine ⟨e,s,?_⟩
  calc
    _ = signed (Equiv.refl _) s (signed (Equiv.refl _) s (site v)) := (flip_twice s _).symm
    _ = _ := by rw [hz,hform,hm,flip_hybrid hs]

#print axioms OneMiss.oriented

end ContactProofs.PaperA
