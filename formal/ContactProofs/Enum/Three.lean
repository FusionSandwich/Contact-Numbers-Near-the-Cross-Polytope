/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Step

/-! # Three points of `ℝ³` have at most two common contacts -/

open Finset Classical
open scoped RealInnerProductSpace
namespace ContactProofs.Enum
open Next

variable {d n k c : ℕ}

theorem chord_free {x a b y : E d} (ha : dist y a = 1) (hb : dist y b = 1) (hx : dist y x = 1)
    (hax : a ≠ x) (hbx : b ≠ x) (hab : a ≠ b) : LinearIndependent ℝ ![a - x, b - x] := by
  have sq : ∀ z : E d, dist y z = 1 → ⟪z - x, z - x⟫ = 2 * ⟪y - x, z - x⟫ := by
    intro z hz
    have h1 : ⟪y - x, y - x⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, hx]; norm_num
    have h2 : ⟪(y - x) - (z - x), (y - x) - (z - x)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, sub_sub_sub_cancel_right, ← dist_eq_norm, hz]; norm_num
    rw [real_inner_sub_sub_self] at h2; linarith
  rw [LinearIndependent.pair_iff' (sub_ne_zero.2 hax)]
  intro t ht
  have h1 := sq a ha
  have h2 := sq b hb
  rw [← ht, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right] at h2
  have hp : 0 < ⟪a - x, a - x⟫ := real_inner_self_pos.2 (sub_ne_zero.2 hax)
  have : t * (t - 1) * ⟪a - x, a - x⟫ = 0 := by linear_combination h2 - t * h1
  rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right hp.ne') with h | h
  · subst h; rw [zero_smul] at ht; exact sub_ne_zero.2 hbx ht.symm
  · have : t = 1 := by linarith
    subst this; rw [one_smul] at ht; exact hab (sub_left_injective ht)

theorem three_three {x y : Fin 3 → E 3} (hx : Function.Injective x) (hy : Function.Injective y)
    (h : ∀ i j, dist (x i) (y j) = 1) : False := by
  have h' : ∀ i j, dist (y i) (x j) = 1 := fun i j => by rw [dist_comm]; exact h j i
  have lx := chord_free (h' 0 1) (h' 0 2) (h' 0 0) (hx.ne (by decide)) (hx.ne (by decide))
    (hx.ne (by decide))
  have ly := chord_free (h 0 1) (h 0 2) (h 0 0) (hy.ne (by decide)) (hy.ne (by decide))
    (hy.ne (by decide))
  set W := Submodule.span ℝ (Set.range ![x 1 - x 0, x 2 - x 0]) with hW
  have rx : Module.finrank ℝ W = 2 := by simpa using finrank_span_eq_card lx
  have ry : Module.finrank ℝ (Submodule.span ℝ (Set.range ![y 1 - y 0, y 2 - y 0])) = 2 := by
    simpa using finrank_span_eq_card ly
  have orth : ∀ i j, ⟪x i - x 0, y j - y 0⟫ = 0 := by
    intro i j
    have e : ∀ i j, ⟪x i, x i⟫ - 2 * ⟪x i, y j⟫ + ⟪y j, y j⟫ = 1 := by
      intro i j
      rw [← real_inner_sub_sub_self, real_inner_self_eq_norm_sq, ← dist_eq_norm, h]; norm_num
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    linarith [e i j, e i 0, e 0 j, e 0 0]
  have hle : Submodule.span ℝ (Set.range ![y 1 - y 0, y 2 - y 0]) ≤ Wᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal]
    intro u hu
    refine Submodule.span_induction (p := fun u _ => ⟪u, _⟫ = 0) ?_ (by simp) ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      fin_cases i <;> fin_cases j <;> simp [orth]
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro t a _ ha; rw [real_inner_smul_left, ha, mul_zero]
  have h1 := Submodule.finrank_mono hle
  have h2 := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace, Fintype.card_fin] at h2
  omega

/-- Three labels `a<b<c` and three rows missing all of them. -/
def triple (n : ℕ) (R : ℕ → ℕ) (code : ℕ) : Bool :=
  Nat.blt (code % 16) (code / 16 % 16) && (Nat.blt (code / 16 % 16) (code / 256 % 16) &&
  (Nat.blt (code / 256 % 16) n && (Nat.blt (code / 4096 % 16) (code / 65536 % 16) &&
  (Nat.blt (code / 65536 % 16) (code / 1048576 % 16) && (Nat.blt (code / 1048576 % 16) n &&
  (every 3 fun i => every 3 fun j =>
    !(Nat.testBit (R (code / 16 ^ (3 + i) % 16)) (code / 16 ^ j % 16))))))))

theorem dead_triple {R : ℕ → ℕ} {code : ℕ} (h : triple n R code = true) : Dead 3 n R := by
  intro p hl hs
  simp only [triple, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  replace h1 := Nat.le_of_ble_eq_true h1
  replace h2 := Nat.le_of_ble_eq_true h2
  replace h3 := Nat.le_of_ble_eq_true h3
  replace h4 := Nat.le_of_ble_eq_true h4
  replace h5 := Nat.le_of_ble_eq_true h5
  replace h6 := Nat.le_of_ble_eq_true h6
  have bx : ∀ i : Fin 3, code / 16 ^ (3 + i.1) % 16 < n := by
    intro i; fin_cases i <;> norm_num <;> omega
  have bY : ∀ i : Fin 3, code / 16 ^ i.1 % 16 < n := by
    intro i; fin_cases i <;> norm_num <;> omega
  refine three_three (x := fun i => p ⟨_, bx i⟩) (y := fun i => p ⟨_, bY i⟩) ?_ ?_ ?_
  · intro i j e
    have := congrArg Fin.val (hl.inj e)
    fin_cases i <;> fin_cases j <;> norm_num at this ⊢ <;> omega
  · intro i j e
    have := congrArg Fin.val (hl.inj e)
    fin_cases i <;> fin_cases j <;> norm_num at this ⊢ <;> omega
  · intro i j
    have := every_sound (every_sound h7 i i.2) j j.2
    have hb := (hs ⟨_, bx i⟩ ⟨_, bY j⟩).not
    simp only [Bool.not_eq_true', ← Bool.not_eq_true] at this
    have := hb.1 this
    push Not at this
    exact le_antisymm this.2 (hl.sep _ _ this.1)

def refute3 (n : ℕ) (R : ℕ → ℕ) (code : ℕ) : Bool :=
  bif Nat.beq (code % 16) 15 then triple n R (code / 16) else refute 3 n R code

theorem refute3_sound {R : ℕ → ℕ} {code : ℕ} (h : refute3 n R code = true) : Dead 3 n R := by
  unfold refute3 at h
  cases e : Nat.beq (code % 16) 15
  · rw [e] at h; exact refute_sound (by decide) h
  · rw [e] at h; exact dead_triple h

/-- The graph without noncontacts. -/
theorem listed_zero {G : ℕ} (h : every n (fun i => Nat.beq (row G i) (2 ^ i)) = true) :
    Listed d n 0 c [G] := by
  intro p _ hk _
  refine ⟨G, by simp, id, Function.injective_id, fun i j => ?_⟩
  have h0 : far p i = 0 := by
    have := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).1 (by simpa using hk) i
      (mem_univ _)
    exact this
  rw [Nat.eq_of_beq_eq_true (every_sound h i i.2), Nat.testBit_two_pow]
  have : ¬ 1 < dist (p i) (p j) := fun hd => by
    have hj : j ∈ univ.filter fun j => 1 < dist (p i) (p j) := by simpa using hd
    have := card_pos.2 ⟨j, hj⟩
    unfold far at h0; omega
  simp [this, Fin.ext_iff]

/-- A bound beyond the number of noncontacts, or of other points, is no condition. -/
theorem Listed.widen {c' : ℕ} {L : List ℕ} (h : Listed d n k c' L)
    (hc : min c (min (n-1) k) ≤ c') : Listed d n k c L := by
  intro p hl hk hp
  refine h p hl hk fun i => le_trans (le_min (hp i) (le_min ?_ ?_)) hc
  · have : (univ.filter fun j => 1 < dist (p i) (p j)) ⊆ univ.erase i := by
      intro j hj
      have hj : 1 < dist (p i) (p j) := by simpa using hj
      exact mem_erase.2 ⟨by rintro rfl; simp at hj; linarith, mem_univ _⟩
    have := card_le_card this
    rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
  · have h1 : far p i ≤ ∑ j ∈ univ.erase i, far p j := by
      have : far p i = ∑ j, if 1 < dist (p i) (p j) then 1 else 0 := by
        unfold far; rw [card_filter]
      rw [this, ← add_sum_erase _ _ (mem_univ i)]
      have h0 : ¬ 1 < dist (p i) (p i) := by simp
      rw [if_neg h0, zero_add]
      refine sum_le_sum fun j _ => ?_
      split_ifs with hd
      · have hi : i ∈ univ.filter fun u => 1 < dist (p j) (p u) := by
          simpa [dist_comm] using hd
        exact card_pos.2 ⟨i, hi⟩
      · exact Nat.zero_le _
    have h2 := add_sum_erase univ (far p) (mem_univ i)
    omega

end ContactProofs.Enum
