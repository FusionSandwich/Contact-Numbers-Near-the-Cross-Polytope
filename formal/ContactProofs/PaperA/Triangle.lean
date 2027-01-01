/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.TriangleExclusion
import ContactProofs.PaperA.TriangleWords

/-! # Local estimate for the quadratic range -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

theorem positive_cap_triangle (hd : 8 ≤ d) (ho : ¬ Values.OddSquare d)
    (x y : E d) (hx : OneMiss x) (hy : OneMiss y)
    (hxc : dist x (cap ∅) = 1) (hyc : dist y (cap ∅) = 1) : dist x y ≠ 1 := by
  intro ht
  obtain ⟨e,s,rfl⟩ := hx.oriented (by omega) hxc
  obtain ⟨f,r,rfl⟩ := hy.oriented (by omega) hyc
  let m := ⌊threshold d⌋₊
  let t := hybridT d m
  let u := hybridU d m
  have hp : 0 < t := ((hybrid_sign_count (show 5 ≤ d by omega)).mpr ⟨ho,rfl⟩).1
  have hd' : TriangleData d m (u/t) := triangle_parameters hd ho rfl
  rw [contact_sq,site_dist_sq] at ht
  have he : (∑ i, (markedWord e s t u i-markedWord f r t u i)^2) = 2 := by
    change (∑ i, (markedWord e s t u i-markedWord f r t u i)^2) / 2 = 1 at ht
    linarith
  obtain ⟨k,hk⟩ := marked_cost e f s r t u
  have hno := hd'.disallowed_sums hp (div_mul_cancel₀ u hp.ne').symm rfl k
  rcases hk with h | ⟨z,hz,h⟩
  · exact hno.1 (h.symm.trans he)
  · exact hno.2 z hz (h.symm.trans he)

/-- Two one-axis misses meeting the same cap cannot be in contact when
the cap threshold is nonintegral. -/
theorem many_triangle : ManyTriangle := by
  intro d hd ho s x y hx hy hxc hyc ht
  let f := signed (Equiv.refl (Fin d)) s
  have hs : f (cap s) = cap ∅ := cap_to_positive s
  refine positive_cap_triangle hd ho (f x) (f y) (hx.flip s) (hy.flip s) ?_ ?_ ?_
  · rw [← hs,f.isometry.dist_eq,hxc]
  · rw [← hs,f.isometry.dist_eq,hyc]
  · rw [f.isometry.dist_eq,ht]

#print axioms positive_cap_triangle
#print axioms many_triangle

end ContactProofs.PaperA
