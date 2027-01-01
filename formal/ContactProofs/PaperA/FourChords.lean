/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourReflection

/-! # Four contacts of a point on the perpendicular sphere -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

def link4 (U : Finset (E 4)) (x : E 4) := U.filter (fun y => dist x y = 1)

theorem link_mem {U : Finset (E 4)} {x y : E 4} :
    y ∈ link4 U x ↔ y ∈ U ∧ dist x y = 1 := mem_filter

theorem link_ne {U : Finset (E 4)} {x y : E 4} (h : y ∈ link4 U x) : x ≠ y := by
  intro he
  have hl := (link_mem.mp h).2
  rw [he,dist_self] at hl
  norm_num at hl

namespace SegmentSphere
variable {U : Finset (E 4)} {p : E 4 → E 4} {n x y a b t : E 4}
variable (H : SegmentSphere U p n)
include H

theorem chord (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y) (hab : a ≠ b)
    (ha : a ∈ link4 U x ∩ link4 U y) (hb : b ∈ link4 U x ∩ link4 U y) :
    (3 - dist x y ^ 2) • (p a + p b) = p x + p y ∧
    (3 - dist x y ^ 2) * (3 - dist a b ^ 2) = 1 := by
  obtain ⟨hxa,hya⟩ := mem_inter.mp ha
  obtain ⟨hxb,hyb⟩ := mem_inter.mp hb
  obtain ⟨ha',h₁⟩ := link_mem.mp hxa
  obtain ⟨hb',h₂⟩ := link_mem.mp hxb
  have h₃ := (link_mem.mp hya).2
  have h₄ := (link_mem.mp hyb).2
  have hr := H.reflection hx hy ha' hb' hxy hab h₁ h₂ h₃ h₄
  refine ⟨hr,?_⟩
  rw [← H.sum_sq ha' hb',← real_inner_smul_left,hr]
  simp only [inner_add_left,inner_add_right,H.contact hx ha' h₁,H.contact hx hb' h₂,
    H.contact hy ha' h₃,H.contact hy hb' h₄]
  norm_num

theorem common_le (hx : x ∈ U) (hy : y ∈ U) (hne : x ≠ y) :
    (link4 U x ∩ link4 U y).card ≤ 2 := by
  by_contra! h
  obtain ⟨a,ha,b,hb,t,ht,hab,hat,hbt⟩ := two_lt_card.mp h
  obtain ⟨he,hpr⟩ := H.chord hx hy hne hab ha hb
  have he' := (H.chord hx hy hne hat ha ht).1
  have h0 : 3 - dist x y ^ 2 ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at hpr
    norm_num at hpr
  have eq := he.trans he'.symm
  rw [smul_add,smul_add,add_right_inj,← sub_eq_zero,← smul_sub,H.diff] at eq
  exact hbt (sub_eq_zero.mp ((smul_eq_zero.mp eq).resolve_left h0))

/-- In the circular link of x, two points joined to y subtend the
two-step chord of squared length 5/2. -/
theorem two_step (hx : x ∈ U) (hy : y ∈ link4 U x) (ha : a ∈ link4 U x)
    (hb : b ∈ link4 U x) (hab : a ≠ b) (hya : dist y a = 1) (hyb : dist y b = 1) :
    (2 : ℝ) • (p a + p b) = p x + p y ∧ dist a b ^ 2 = 5/2 := by
  obtain ⟨hy',hxy⟩ := link_mem.mp hy
  obtain ⟨he,hr⟩ := H.chord hx hy' (link_ne hy) hab
    (mem_inter.mpr ⟨ha,link_mem.mpr ⟨(link_mem.mp ha).1,hya⟩⟩)
    (mem_inter.mpr ⟨hb,link_mem.mpr ⟨(link_mem.mp hb).1,hyb⟩⟩)
  rw [hxy,one_pow,show (3 : ℝ)-1 = 2 by norm_num] at he hr
  exact ⟨he,by linarith⟩

/-- The two endpoints of a three-step contact path in a circular link
have squared distance 9/4. -/
theorem three_step {u v w z : E 4} (hx : x ∈ U)
    (hu : u ∈ link4 U x) (hv : v ∈ link4 U x) (hw : w ∈ link4 U x) (hz : z ∈ link4 U x)
    (huw : u ≠ w) (hvz : v ≠ z)
    (huv : dist u v = 1) (hvw : dist v w = 1) (hwz : dist w z = 1) :
    dist u w ^ 2 = 5/2 ∧ dist v z ^ 2 = 5/2 ∧ dist u z ^ 2 = 9/4 := by
  obtain ⟨h₁,h₁'⟩ := H.two_step hx hv hu hw huw (by rwa [dist_comm]) hvw
  obtain ⟨h₂,h₂'⟩ := H.two_step hx hw hv hz hvz (by rwa [dist_comm]) hwz
  have h : p u - p z = (3/2 : ℝ) • (p v - p w) := by
    linear_combination (norm := module) (1/2 : ℝ) • h₁ - (1/2 : ℝ) • h₂
  rw [H.diff,H.diff] at h
  refine ⟨h₁',h₂',?_⟩
  rw [dist_eq_norm,h,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← dist_eq_norm,hvw]
  norm_num

end SegmentSphere
#print axioms SegmentSphere.common_le
#print axioms SegmentSphere.three_step
end ContactProofs.PaperA
