/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PathCoordinates
import ContactProofs.PaperA.PathArithmetic
import ContactProofs.PaperA.PathCount

/-! # Reversing both free signs in the path case -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA.PathFrame

variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}
variable (F : PathFrame Z c)

def group (O : Finset (E d)) (a b : ℝ) := O.filter fun z => F.l z = a ∧ F.r z = b

variable (H : SectionData Z O c)
include F H

theorem lower (hx : x ∈ O) : 5 ≤ ‖ray c x‖^2 := by
  have hd : (5 : ℝ) ≤ d := by exact_mod_cast (show 5 ≤ d by have := H.dim; omega)
  have hu := path_ratio F.up F.vp F.eqn
  have hv := path_ratio F.vp F.up (by linarith [F.eqn])
  rw [F.square H hx]
  rcases F.alternatives H hx with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] <;> nlinarith

theorem reversal (hx : x ∈ O) (hy : y ∈ O) (hne : x ≠ y)
    (hl : F.l x = F.l y) (hr : F.r x = F.r y) :
    ‖ray c x‖^2 = 8 ∧ F.s y = -F.s x ∧ F.t y = -F.t x ∧ F.s x ≠ F.s y := by
  have hlen : ‖ray c x‖^2 = ‖ray c y‖^2 := by
    rw [F.square H hx,F.square H hy,hl,hr]
  obtain ⟨h,hh,hcost,hs⟩ := two_sign_cost
    (a := F.s x) (b := F.t x) (c := F.s y) (e := F.t y)
    (H.sign F.a hx) (H.sign F.b hx) (H.sign F.a hy) (H.sign F.b hy)
  have hdiff : ‖ray c x - ray c y‖^2 = 4 * (h : ℝ) := by
    rw [norm_sub_sq_real,F.dot H hx hy,F.square H hx,F.square H hy,hl,hr,← hcost]
    ring
  obtain ⟨h2,_,h8⟩ := repeated_two (H.pos x hx) (H.pos y hy) hlen
    (H.touch x hx y hy hne) hdiff hh (F.lower H hx)
  exact ⟨h8,hs h2⟩

theorem group_size (a b : ℝ) : (F.group O a b).card ≤ 2 := by
  refine two_sign_bound F.s (fun _ hx => H.sign F.a (mem_filter.mp hx).1) ?_
  intro x hx y hy hne
  obtain ⟨hx,hl,hr⟩ := mem_filter.mp hx
  obtain ⟨hy,hl',hr'⟩ := mem_filter.mp hy
  exact (F.reversal H hx hy hne (hl.trans hl'.symm) (hr.trans hr'.symm)).2.2.2

theorem group_repeat {a b : ℝ} (hn : 1 < (F.group O a b).card) :
    (d : ℝ) - 2 + a^2 + b^2 = 8 := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hn
  obtain ⟨hx,hl,hr⟩ := mem_filter.mp hx
  obtain ⟨hy,hl',hr'⟩ := mem_filter.mp hy
  have h := (F.reversal H hx hy hne (hl.trans hl'.symm) (hr.trans hr'.symm)).1
  rwa [F.square H hx,hl,hr] at h

/-- In dimension five the repeated choice is (1,−2) up to order. Its
two rays sum to a vector perpendicular to any default ray. -/
theorem no_default (hd : d = 5) {a b : ℝ} (hab : a + b = -1)
    (hn : 1 < (F.group O a b).card) (hz : (F.group O 1 1).Nonempty) : False := by
  obtain ⟨x,hx,y,hy,hne⟩ := one_lt_card.mp hn
  obtain ⟨z,hz⟩ := hz
  obtain ⟨hx,hl,hr⟩ := mem_filter.mp hx
  obtain ⟨hy,hl',hr'⟩ := mem_filter.mp hy
  obtain ⟨hz,hzl,hzr⟩ := mem_filter.mp hz
  have hxz : x ≠ z := by rintro rfl; linarith
  have hyz : y ≠ z := by rintro rfl; linarith
  obtain ⟨_,hs,ht,_⟩ := F.reversal H hx hy hne (hl.trans hl'.symm) (hr.trans hr'.symm)
  have hp := ray_positive (H.pos _ hx) (H.pos _ hz) (H.touch _ hx _ hz hxz)
  have hq := ray_positive (H.pos _ hy) (H.pos _ hz) (H.touch _ hy _ hz hyz)
  rw [F.dot H hx hz,hl,hr,hzl,hzr] at hp
  rw [F.dot H hy hz,hl',hr',hzl,hzr,hs,ht] at hq
  have hd' : (d : ℝ) = 5 := by exact_mod_cast hd
  linarith only [hp,hq,hab,hd']

#print axioms reversal
#print axioms no_default
end ContactProofs.PaperA.PathFrame
