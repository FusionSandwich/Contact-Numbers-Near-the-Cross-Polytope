/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Lemmas

/-! Double counting in the contact graph. -/

open Finset Classical

namespace ContactProofs.Values

variable {d : ℕ} {X Y : Finset (E d)} {x y : E d}

theorem sep_sub (h : Separated X) (hs : Y ⊆ X) : Separated Y :=
  fun _ ha _ hb hn => h (hs ha) (hs hb) hn

theorem sep_insert (h : Separated X) (hx : ∀ y ∈ X, 1 ≤ dist x y) :
    Separated (insert x X) := by
  intro a ha b hb hn
  rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
  · exact (hn rfl).elim
  · exact hx _ hb'
  · rw [dist_comm]
    exact hx _ ha'
  · exact h ha' hb' hn

theorem fresh (hx : ∀ y ∈ X, 1 ≤ dist x y) : x ∉ X := by
  intro h
  have hh := hx x h
  rw [dist_self] at hh
  exact (not_le_of_gt zero_lt_one) hh

theorem deg_add (hx : x ∉ X) (y : E d) :
    degree (insert x X) y = (if dist y x = 1 then 1 else 0) + degree X y := by
  unfold degree
  rw [filter_insert]
  split <;> simp [hx, Nat.add_comm]

theorem deg_indicator (X : Finset (E d)) (x : E d) :
    degree X x = ∑ y ∈ X, if dist x y = 1 then 1 else 0 := by
  simp [degree]

private theorem double_add (hx : x ∉ X) :
    ∑ y ∈ insert x X, degree (insert x X) y =
      2 * degree X x + ∑ y ∈ X, degree X y := by
  rw [sum_insert hx]
  simp_rw [deg_add hx]
  rw [sum_add_distrib]
  have h : (∑ y ∈ X, if dist y x = 1 then 1 else 0 : ℕ) = degree X x := by
    rw [deg_indicator]
    exact sum_congr rfl fun y _ => by rw [dist_comm]
  rw [h]
  simp only [dist_self, zero_ne_one, ite_false]
  omega

/-- The off-diagonal count has no rounding error. -/
theorem handshake (X : Finset (E d)) :
    ∑ y ∈ X, degree X y = 2 * contacts X := by
  have evenSum : ∃ m, ∑ y ∈ X, degree X y = 2 * m := by
    induction X using Finset.induction_on with
    | empty => exact ⟨0, by simp⟩
    | @insert x X hx ih =>
      obtain ⟨m,hm⟩ := ih
      exact ⟨degree X x + m, by rw [double_add hx, hm, Nat.mul_add]⟩
  have pairs : X.offDiag.filter (fun p => dist p.1 p.2 = 1) =
      (X ×ˢ X).filter (fun p => dist p.1 p.2 = 1) := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_offDiag, mem_product]
    by_cases e : x = y
    · simp [e]
    · simp [e]
  unfold contacts
  rw [pairs, card_eq_sum_ones, sum_filter, sum_product]
  simp only [← deg_indicator]
  obtain ⟨m,hm⟩ := evenSum
  omega

theorem edge_add (hx : x ∉ X) :
    contacts (insert x X) = degree X x + contacts X := by
  have h := double_add hx
  rw [handshake, handshake] at h
  omega

theorem edge_remove (hx : x ∈ X) :
    contacts X = degree X x + contacts (X.erase x) := by
  have h := edge_add (notMem_erase x X)
  have g := deg_add (notMem_erase x X) x
  rw [insert_erase hx] at h g
  simp at g
  omega

@[simp] theorem edge_empty : contacts (∅ : Finset (E d)) = 0 := by
  simp [contacts]

@[simp] theorem edge_one (x : E d) : contacts {x} = 0 := by
  simpa [degree] using edge_add (notMem_empty x)

theorem deg_all (h : ∀ y ∈ X, dist x y = 1) : degree X x = X.card := by
  unfold degree
  rw [filter_true_of_mem h]

theorem deg_mono (hs : X ⊆ Y) (x : E d) : degree X x ≤ degree Y x :=
  card_le_card (filter_subset_filter _ hs)

/-- Each contact survives all but two one-point deletions. -/
theorem deletion_proof : Values.deletion := by
  rintro d n U hn hU e ⟨X,hX,hsep,rfl⟩
  have h : (∑ x ∈ X, contacts X) ≤ ∑ x ∈ X, (degree X x + U) := by
    refine sum_le_sum fun x hx => ?_
    have b := hU _ ⟨X.erase x, by rw [card_erase_of_mem hx, hX],
      sep_sub hsep (erase_subset _ _), rfl⟩
    exact (edge_remove hx).le.trans (Nat.add_le_add le_rfl b)
  rw [sum_add_distrib, handshake, sum_const, sum_const, hX, smul_eq_mul, smul_eq_mul] at h
  apply (Nat.le_div_iff_mul_le (by omega : 0 < n - 2)).2
  rw [Nat.mul_comm, Nat.sub_mul]
  omega

end ContactProofs.Values
