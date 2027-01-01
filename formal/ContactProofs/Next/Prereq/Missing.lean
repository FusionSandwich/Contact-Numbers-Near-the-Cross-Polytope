/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Counting
import ContactProofs.PaperA.Distance
import ContactProofs.Lemmas

/-! # Adding vertices and counting noncontacts -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ} {S T X : Finset (E d)} {x : E d}

/-- The number of points in S missed by a point outside S. -/
def misses (S : Finset (E d)) (x : E d) := (S.filter fun y => dist x y ≠ 1).card

theorem degree_add_misses (S : Finset (E d)) (x : E d) :
    degree S x + misses S x = S.card :=
  card_filter_add_card_filter_not (s := S) (fun y => dist x y = 1)

theorem misses_mono (h : S ⊆ T) (x : E d) : misses S x ≤ misses T x := by
  apply card_le_card
  intro y hy
  exact mem_filter.mpr ⟨h (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩

theorem noncontacts_insert (hx : x ∉ S) :
    noncontacts (insert x S) = noncontacts S + misses S x := by
  unfold noncontacts
  rw [contacts_insert hx, card_insert_of_notMem hx, Nat.choose_succ_succ, Nat.choose_one_right]
  change S.card + S.card.choose 2 - (contacts S + degree S x) =
    S.card.choose 2 - contacts S + misses S x
  have he : S.card + S.card.choose 2 =
      (S.card.choose 2 - contacts S + misses S x) + (contacts S + degree S x) := by
    calc
      _ = (degree S x + misses S x) + (S.card.choose 2 - contacts S + contacts S) := by
        rw [degree_add_misses, Nat.sub_add_cancel (contacts_le_choose S)]
      _ = _ := by ac_rfl
  rw [he, Nat.add_sub_cancel]

theorem noncontacts_union (hd : Disjoint S T) {k : ℕ}
    (h : ∀ x ∈ T, k ≤ misses S x) :
    noncontacts S + T.card * k ≤ noncontacts (S ∪ T) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hx ih =>
    have hxs : x ∉ S := fun hxs => disjoint_left.mp hd hxs (mem_insert_self _ _)
    have hd' : Disjoint S T := disjoint_left.mpr fun a ha hb =>
      disjoint_left.mp hd ha (mem_insert_of_mem hb)
    have hstep := ih hd' (fun y hy => h y (mem_insert_of_mem hy))
    have hm := (h x (mem_insert_self _ _)).trans
      (misses_mono (show S ⊆ S ∪ T from subset_union_left) x)
    have hxt : x ∉ S ∪ T := by simp [hxs, hx]
    have he : S ∪ insert x T = insert x (S ∪ T) := by
      ext y
      simp only [mem_insert, mem_union]
      tauto
    rw [he, noncontacts_insert hxt, card_insert_of_notMem hx, Nat.add_mul, one_mul]
    omega

theorem noncontacts_mono (h : S ⊆ T) : noncontacts S ≤ noncontacts T := by
  have hd : Disjoint S (T \ S) := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp hy).2 hx
  have hu := noncontacts_union (k := 0) hd (fun _ _ => Nat.zero_le _)
  simpa only [Nat.mul_zero, Nat.add_zero, union_sdiff_of_subset h] using hu

/-- The cross term in equations (count) and (budget). -/
theorem outside_budget (h : S ⊆ X) {k : ℕ}
    (hm : ∀ x ∈ X, x ∉ S → k ≤ misses S x) :
    noncontacts S + (X.card - S.card) * k ≤ noncontacts X := by
  have hd : Disjoint S (X \ S) := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hu := noncontacts_union (k := k) hd
    (fun x hx => hm x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2)
  rwa [card_sdiff_of_subset h, union_sdiff_of_subset h] at hu

/-- Growth along a noncontact. -/
lemma noncontacts_step (hx : x ∉ S) (h : ∃ y ∈ S, dist x y ≠ 1) :
    noncontacts S + 1 ≤ noncontacts (insert x S) := by
  obtain ⟨y, hy, hn⟩ := h
  rw [noncontacts_insert hx]
  exact Nat.add_le_add le_rfl (card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hn⟩⟩)

#print axioms noncontacts_insert
#print axioms outside_budget

end ContactProofs.Next
