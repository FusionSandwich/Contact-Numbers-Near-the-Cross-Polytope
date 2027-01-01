/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourPaths

/-! # Incompatible chord lengths in the eight-point component -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {U : Finset (E 4)} {p : E 4 → E 4} {n x : E 4}

theorem RegularEight.no_chord (R : RegularEight U) (H : SegmentSphere U p n)
    (hx : x ∈ U) {a b : E 4} (ha : a ∈ link4 U x) (hb : b ∈ link4 U x) :
    dist a b ^ 2 ≠ 5/3 := by
  obtain ⟨u,v,w,z,he,h1,h2,h3,h4,h5,h6⟩ := R.path H hx
  have h1' : dist v u = 1 := by rwa [dist_comm]
  have h2' : dist w v = 1 := by rwa [dist_comm]
  have h3' : dist z w = 1 := by rwa [dist_comm]
  have h4' : dist w u ^ 2 = 5/2 := by rwa [dist_comm]
  have h5' : dist z v ^ 2 = 5/2 := by rwa [dist_comm]
  have h6' : dist z u ^ 2 = 9/4 := by rwa [dist_comm]
  simp only [he,mem_insert,mem_singleton] at ha hb
  rcases ha with ha|ha|ha|ha <;> rcases hb with hb|hb|hb|hb <;>
    rw [ha,hb] <;> norm_num [h1,h2,h3,h4,h5,h6,h1',h2',h3',h4',h5',h6']

/-- The long chord of one link has two common contacts. Their squared
distance would be 5/3, which is absent from every link. -/
theorem RegularEight.impossible (R : RegularEight U) (H : SegmentSphere U p n) : False := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < U.card by rw [R.size]; decide)
  obtain ⟨u,v,w,z,he,_,_,_,_,_,hd⟩ := R.path H hx
  have hu : u ∈ U := link_sub U x (by simp [he])
  have hz : z ∈ U := link_sub U x (by simp [he])
  have hne : u ≠ z := by rintro rfl; rw [dist_self] at hd; norm_num at hd
  have hnc : dist u z ≠ 1 := by intro h; rw [h] at hd; norm_num at hd
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (R.common hu hz hne hnc)
  have hh := (H.chord hu hz hne hab ha hb).2
  rw [hd] at hh
  exact R.no_chord H hu (mem_inter.mp ha).1 (mem_inter.mp hb).1 (by linarith)

#print axioms RegularEight.impossible
end ContactProofs.PaperA
