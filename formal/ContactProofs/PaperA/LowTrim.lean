/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SmallStars
import ContactProofs.PaperA.TrimFourth
import ContactProofs.PaperA.Unmatched

/-! # The low-degree set and the number of unmatched vertices -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d j L : ℕ} {X : Finset (E d)}

def lowTrim (X : Finset (E d)) (L : ℕ) := trimDegree X ((15*L : ℕ) : ℝ)

theorem lowTrim_subset (X : Finset (E d)) (L : ℕ) : lowTrim X L ⊆ X :=
  trim_subset _ _

theorem lowTrim_degree {x : E d} (hx : x ∈ lowTrim X L) : (neighbors X x).card ≤ 15*L := by
  have h : ((neighbors X x).card:ℝ) ≤ ((15*L:ℕ):ℝ) := (mem_filter.mp hx).2
  exact_mod_cast h

theorem lowTrim_size (hX : Separated X) (hn : X.card = 2*d+j)
    (hL : 3 ≤ L) (he : noncontacts X < L*(d-1)) :
    15*(X \ lowTrim X L).card ≤ X.card := by
  have h := trim_loss hX hn he ((15*L:ℕ):ℝ)
  have ht : (X \ lowTrim X L).card * (15*L) ≤ X.card*L := by exact_mod_cast h
  rw [← Nat.mul_assoc,mul_comm _ 15] at ht
  exact le_of_mul_le_mul_right ht (by omega)

theorem low_in_high (hn : X.card = 2*d+j) (hL : 3 ≤ L) (hd : 900*L^2 ≤ d) :
    lowTrim X L ⊆ highTrim X L := by
  have hl : 3 ≤ (Real.sqrt L)^2 := by rw [Real.sq_sqrt (by positivity)]; exact_mod_cast hL
  have hp : 0 < Real.sqrt L := by nlinarith [Real.sqrt_nonneg (L:ℝ)]
  apply trim_mono
  rw [le_div_iff₀ (by positivity)]
  have h := low_cutoff hl (Real.sqrt_nonneg L) (trim_size hd hn)
  rw [Real.sq_sqrt (by positivity)] at h
  push_cast
  exact h

theorem low_walk_bound (hX : Separated X) (hj : 1 ≤ j) (hn : X.card = 2*d+j)
    (hL : 3 ≤ L) (hd : 900*L^2 ≤ d) (he : noncontacts X < L*(d-1)) :
    (∑ v, walkWeight (N (lowTrim X L)) v) < 174*(L:ℝ)^2 := by
  have hy : highTrim X L ⊆ X := trim_subset _ _
  have hw := low_in_high hn hL hd
  have hh (i k : lowTrim X L) :
      N (lowTrim X L) i k = N (highTrim X L) (incl hw i) (incl hw k) := by
    by_cases h : i = k
    · subst k; simp
    · simp only [N,Matrix.of_apply,if_neg h,if_neg ((incl_injective hw).ne h)]
      rfl
  exact (walk_bound (incl_injective hw) (N_hermitian _) (N_nonneg _ (separated_subset hX hy)) hh).trans_lt
    (trim_fourth hX hj hn hL hd he)

/-- The low-degree set is almost entirely paired, in the precise
numerical form used in the last inequality of the proof. -/
theorem low_unmatched (hX : Separated X) (hj : 1 ≤ j) (hn : X.card = 2*d+j)
    (hd : 900*(j+2)^2 ≤ d) (he : noncontacts X < (j+2)*(d-1))
    (hc : ¬ ContainsCross X) :
    let W := lowTrim X (j+2)
    let b := (X \ W).card
    15*b ≤ X.card ∧ (∀ v, rowSq (N W) v ≤ 1) ∧
      (unmatched (N W)).card < 348*(j+2)^2 + 3*(2*b+8) := by
  let W := lowTrim X (j+2)
  have hw : W ⊆ X := lowTrim_subset _ _
  have hm : 2*d ≤ W.card + (X \ W).card := by
    rw [card_sdiff_of_subset hw]
    omega
  have ha : ∀ v, rowSq (N W) v ≤ 1 := fun v => (low_row_norm hX hn he hc hw
    (fun _ h => lowTrim_degree h) (star_budget (by omega) hd) v).le
  exact ⟨lowTrim_size hX hn (by omega) he,ha,
    unmatched_count _ ha (low_walk_bound hX hj hn (by omega) hd he) (noncontact_deficit W hm)⟩

#print axioms lowTrim_size
#print axioms low_unmatched

end ContactProofs.PaperA
