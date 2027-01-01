/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.DegreeTrim
import ContactProofs.PaperA.TrimmedRadius
import ContactProofs.PaperA.FourthMoment

/-! # The fourth moment after deleting high-degree vertices -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d L j : ℕ} {X : Finset (E d)}

def highTrim (X : Finset (E d)) (L : ℕ) :=
  trimDegree X (X.card/(13*Real.sqrt L))

theorem highTrim_loss (hX : Separated X) (hj : 1 ≤ j) (hn : X.card = 2*d+j)
    (hL : 3 ≤ L) (he : noncontacts X < L*(d-1)) :
    ((X \ highTrim X L).card:ℝ) ≤ 13*Real.sqrt L ^ 3 := by
  have hp : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < L by omega))
  have hx : (0:ℝ) < X.card := by exact_mod_cast (show 0 < X.card by omega)
  have hh := trim_loss hX hn he (X.card/(13*Real.sqrt L))
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  apply le_of_mul_le_mul_left _ hx
  unfold highTrim
  rw [show Real.sqrt L ^ 3 = (L:ℝ)*Real.sqrt L by rw [pow_succ,Real.sq_sqrt (by positivity)]]
  linarith only [hh]

theorem trim_size (hd : 900*L^2 ≤ d) (hn : X.card = 2*d+j) :
    1800*((Real.sqrt L)^2)^2 ≤ (X.card:ℝ) := by
  rw [Real.sq_sqrt (by positivity)]
  exact_mod_cast (show 1800*L^2 ≤ X.card by omega)

theorem highTrim_radius (hX : Separated X) (hj : 1 ≤ j) (hn : X.card = 2*d+j)
    (hL : 3 ≤ L) (hd : 900*L^2 ≤ d) (he : noncontacts X < L*(d-1)) :
    let Y := highTrim X L
    ∀ i, -(5/2*Real.sqrt L) ≤ (N_hermitian Y).eigenvalues i ∧
      (N_hermitian Y).eigenvalues i < 5/2*Real.sqrt L := by
  let Y := highTrim X L
  have hy : Y ⊆ X := trim_subset _ _
  have hY : Separated Y := by
    intro _ ha _ hb hn'
    exact hX (hy ha) (hy hb) hn'
  have hl : 3 ≤ (Real.sqrt L)^2 := by rw [Real.sq_sqrt (by positivity)]; exact_mod_cast hL
  have hx : (0:ℝ) < X.card := by exact_mod_cast (show 0 < X.card by omega)
  have hm : 99/100*(X.card:ℝ) ≤ Fintype.card Y := by
    have hh := trimmed_fraction hl (Real.sqrt_nonneg L) (trim_size hd hn)
      (highTrim_loss hX hj hn hL he)
    have hc : (X.card:ℝ) - ((X \ Y).card:ℝ) = Y.card := by
      rw [card_sdiff_of_subset hy,Nat.cast_sub (card_le_card hy)]
      ring
    rw [Fintype.card_coe]
    exact hh.trans_eq hc
  have ha : (∑ i : Y, ((neighbors X i.val).card:ℝ)) ≤ (X.card:ℝ)*Real.sqrt L ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact retained_degree_sum hX hn he hy
  exact trimmed_radius (centered Y) (N_hermitian Y) (N_nonneg Y hY) (N_diag Y) hx
    (Real.sqrt_nonneg L) hl hm (fun i => (neighbors X i.val).card)
    (fun _ => by positivity) (fun i => (mem_filter.mp i.property).2) ha (retained_support hy hY)

/-- Both inequalities in (many-four), with all geometric inputs supplied. -/
theorem trim_fourth (hX : Separated X) (hj : 1 ≤ j) (hn : X.card = 2*d+j)
    (hL : 3 ≤ L) (hd : 900*L^2 ≤ d) (he : noncontacts X < L*(d-1)) :
    let Y := highTrim X L
    (∑ i, ∑ k, ((1 - (N Y)^2 : Matrix Y Y ℝ) i k)^2) < 174*(L:ℝ)^2 := by
  let Y := highTrim X L
  have hy : Y ⊆ X := trim_subset _ _
  have hY : Separated Y := by
    intro _ ha _ hb hn'
    exact hX (hy ha) (hy hb) hn'
  have hl : 3 ≤ (Real.sqrt L)^2 := by rw [Real.sq_sqrt (by positivity)]; exact_mod_cast hL
  have hr : 1 ≤ 5/2*Real.sqrt L := by nlinarith [Real.sqrt_nonneg (L:ℝ)]
  have hm : 2*d ≤ Fintype.card Y + (X \ Y).card := by
    have := card_le_card hy
    rw [Fintype.card_coe,card_sdiff_of_subset hy]
    omega
  have hb := highTrim_radius hX hj hn hL hd he
  have hh := fourth_moment (N_hermitian Y) (N_diag Y) (N_nonneg Y hY) (centered Y) hm
    (by rw [Fintype.card_coe]; exact nullity Y) hr (fun i => ⟨(hb i).1,(hb i).2.le⟩)
  have hu := fourth_constant hl (Real.sqrt_nonneg L) (highTrim_loss hX hj hn hL he)
  have ht := hh.trans_lt hu
  rw [Real.sq_sqrt (by positivity)] at ht
  exact ht

#print axioms highTrim_radius
#print axioms trim_fourth

end ContactProofs.PaperA
