/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Basics

/-! The positive coordinate simplex and its two completions (NEAR, Lemma 1). -/

open Finset Classical
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.Values

variable {d : ℕ}

def rad : ℝ := √2 / 2
def axis (i : Fin d) : E d := WithLp.toLp 2 fun j => if j = i then rad else 0
def pole (d : ℕ) (t : ℝ) : E d := WithLp.toLp 2 fun _ => t
def base (d : ℕ) := (univ : Finset (Fin d)).image axis

lemma rad_sq : rad ^ 2 = 1/2 := by
  unfold rad
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma axis_inner (i : Fin d) (x : E d) : ⟪axis i,x⟫ = x i * rad := by
  rw [PiLp.inner_apply]
  simp only [Real.inner_apply]
  change (∑ j : Fin d, (if j = i then rad else 0) * x j) = x i * rad
  simp [ite_mul, mul_comm]

lemma axis_sq (i : Fin d) : ‖axis i‖ ^ 2 = 1/2 := by
  rw [← real_inner_self_eq_norm_sq, axis_inner]
  simpa [axis,pow_two] using rad_sq

lemma other_axis {i j : Fin d} (h : i ≠ j) : ⟪axis i,axis j⟫ = 0 := by
  rw [axis_inner]
  simp [axis,h]

lemma dist_one_of_sq {x y : E d} (h : dist x y ^ 2 = 1) : dist x y = 1 := by
  nlinarith [dist_nonneg (x := x) (y := y)]

lemma axis_dist {i j : Fin d} (h : i ≠ j) : dist (axis i) (axis j) = 1 := by
  apply dist_one_of_sq
  rw [dist_eq_norm, norm_sub_sq_real, axis_sq, axis_sq, other_axis h]
  norm_num

lemma axis_inj : Function.Injective (axis (d := d)) := by
  intro i j h
  by_contra hn
  have := axis_dist hn
  simp [h] at this

lemma card_base (d : ℕ) : (base d).card = d := by
  simp [base,card_image_of_injective _ axis_inj]

def UnitClique (X : Finset (E d)) := ∀ x ∈ X, ∀ y ∈ X, x ≠ y → dist x y = 1

lemma clique_base (d : ℕ) : UnitClique (base d) := by
  intro x hx y hy hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact axis_dist (by rintro rfl; exact hn rfl)

lemma clique_sep {X : Finset (E d)} (h : UnitClique X) : Separated X :=
  fun x hx y hy hn => (h x hx y hy hn).ge

lemma clique_count {X : Finset (E d)} (h : UnitClique X) :
    contacts X = X.card.choose 2 := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x X hx ih =>
    have hc : UnitClique X := fun a ha b hb =>
      h _ (mem_insert_of_mem ha) _ (mem_insert_of_mem hb)
    have hg : degree X x = X.card := by
      apply deg_all
      intro y hy
      exact h _ (mem_insert_self _ _) _ (mem_insert_of_mem hy) (by rintro rfl; contradiction)
    rw [edge_add hx, hg, ih hc, card_insert_of_notMem hx, Nat.choose_succ_succ]
    simp

lemma pole_sq (t : ℝ) : ‖pole d t‖ ^ 2 = (d : ℝ) * t^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ _ : Fin d, ‖t‖^2) = _
  simp [Real.norm_eq_abs, sq_abs]

lemma pole_dist (s t : ℝ) :
    dist (pole d s) (pole d t) ^ 2 = (d : ℝ) * (s-t)^2 := by
  rw [EuclideanSpace.dist_sq_eq]
  change (∑ _ : Fin d, dist s t ^ 2) = _
  simp [Real.dist_eq, sq_abs]

def apex (d : ℕ) (z : ℝ) := pole d ((rad+z)/d)

lemma apex_base (hd : 1 ≤ d) {z : ℝ} (hz : z^2 = (d+1 : ℝ)/2) :
    ∀ x ∈ base d, dist (apex d z) x = 1 := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  apply dist_one_of_sq
  rw [dist_comm, dist_eq_norm, norm_sub_sq_real, axis_sq, axis_inner, apex, pole_sq]
  change 1/2 - 2 * (((rad+z)/d) * rad) + (d : ℝ) * ((rad + z)/d)^2 = 1
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  field_simp
  nlinarith [rad_sq]

lemma apex_gap (hd : 1 ≤ d) {z : ℝ} (hz : z^2 = (d+1 : ℝ)/2) :
    1 < dist (apex d (-z)) (apex d z) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have h : (d : ℝ) * dist (apex d (-z)) (apex d z)^2 = 2*((d : ℝ)+1) := by
    unfold apex
    rw [pole_dist, ← sub_div, div_pow]
    field_simp
    nlinarith
  have h' : 1 < dist (apex d (-z)) (apex d z)^2 := by
    apply lt_of_mul_lt_mul_left _ hd'.le
    rw [h]
    linarith
  nlinarith [dist_nonneg (x := apex d (-z)) (y := apex d z)]

lemma full_clique (hd : 1 ≤ d) {z : ℝ} (hz : z^2 = (d+1 : ℝ)/2) :
    UnitClique (insert (apex d z) (base d)) ∧
      (insert (apex d z) (base d)).card = d+1 := by
  have h := apex_base hd hz
  refine ⟨?_, by rw [card_insert_of_notMem (fresh (fun x hx => (h x hx).ge)), card_base]⟩
  intro x hx y hy hn
  rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
  · exact (hn rfl).elim
  · exact h _ hy'
  · rw [dist_comm]; exact h _ hx'
  · exact clique_base d _ hx' _ hy' hn

lemma take_sites {α : Type} (s : Finset α) {n : ℕ} (hn : n ≤ s.card) :
    ∃ t ⊆ s, t.card = n := by
  induction n generalizing s with
  | zero => exact ⟨∅,empty_subset _,card_empty⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < s.card)
    obtain ⟨t,ht,hc⟩ := ih (s.erase a) (by rw [card_erase_of_mem ha]; omega)
    have hna : a ∉ t := fun h => notMem_erase a s (ht h)
    refine ⟨insert a t,?_,by rw [card_insert_of_notMem hna,hc]⟩
    intro b hb
    rcases mem_insert.mp hb with rfl | hb'
    · exact ha
    · exact (mem_erase.mp (ht hb')).2

/-- NEAR, Theorem A, simplex range. -/
theorem simplex_proof : Values.simplex := by
  intro d n hd _ hn
  obtain ⟨hc,hcard⟩ := full_clique hd (Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (d+1 : ℝ)/2))
  obtain ⟨X,hX,hN⟩ := take_sites (insert (apex d (√((d+1 : ℝ)/2))) (base d))
    (n := n) (by rw [hcard]; exact hn)
  have hk : UnitClique X := fun x hx y hy => hc _ (hX hx) _ (hX hy)
  refine ⟨⟨X,hN,clique_sep hk,by rw [clique_count hk,hN]⟩, ?_⟩
  rintro m ⟨Y,rfl,_,rfl⟩
  exact contacts_le_choose Y

/-- Reflect the extra point through the affine hull of the d axis points. -/
theorem bipyramid_lower (hd : 1 ≤ d) :
    (d+2).choose 2 - 1 ∈ contactCounts d (d+2) := by
  let z := √((d+1 : ℝ)/2)
  have hz : z^2 = (d+1 : ℝ)/2 := Real.sq_sqrt (by positivity)
  obtain ⟨hc,hcard⟩ := full_clique hd hz
  have hg := apex_gap hd hz
  have hb := apex_base hd (show (-z)^2 = (d+1 : ℝ)/2 by rwa [neg_sq])
  have hs : ∀ x ∈ insert (apex d z) (base d), 1 ≤ dist (apex d (-z)) x := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hg.le
    · exact (hb _ hx).ge
  refine ⟨insert (apex d (-z)) (insert (apex d z) (base d)),
    by rw [card_insert_of_notMem (fresh hs), hcard],
    sep_insert (clique_sep hc) hs, ?_⟩
  have hf := fresh (fun x hx => (apex_base hd hz x hx).ge)
  have total (e : ℕ) : 0 + d + e = d + 1 + e - 1 := by omega
  rw [edge_add (fresh hs), deg_add hf, ite_eq_right (ne_of_gt hg), deg_all hb,
    card_base, clique_count hc, hcard, Nat.choose_succ_succ (d+1) 1, Nat.choose_one_right]
  exact total ((d+1).choose 2)

end ContactProofs.Values
