/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Three
import ContactProofs.Values.Strip
import ContactProofs.PaperA.FirstValue

/-! Known bounds in dimension three, as empty lists. -/

namespace ContactProofs.Enum

theorem low3_5 {k c : ℕ} (h : k < 1) : Listed 3 5 k c [] :=
  listed_nil (fun _ he => (Values.bipyramid_proof 3 (by decide)).2 he) (by simp [Nat.choose]; omega)
theorem low3_6 {k c : ℕ} (h : k < 3) : Listed 3 6 k c [] :=
  listed_nil (fun _ he => (Values.strip_proof 3 3 (by decide) (by decide) (by decide)).2 he)
    (by simp [Nat.choose]; omega)
theorem low3_7 {k c : ℕ} (h : k < 6) : Listed 3 7 k c [] :=
  listed_nil (fun _ he => (PaperA.first_value (d := 3) (by decide)).2 he)
    (by simp [Nat.choose]; omega)

theorem dead_all {d n k c : ℕ} {L : List ℕ} (h : Listed d n k c L)
    (hL : ∀ G ∈ L, Dead d n (row G)) : Listed d n k c [] :=
  h.shrink fun G hG => Or.inr (hL G hG)

/-- Empty lists up to `K` noncontacts give an upper bound. -/
theorem upper_of_nil {d n K : ℕ} (h : ∀ k ≤ K, Listed d n k (n-1) []) :
    ∀ e ∈ contactCounts d n, e + K < n.choose 2 := by
  rintro e ⟨X, hn, hs, rfl⟩
  obtain ⟨p, hp, rfl⟩ := Next.enumerate_set hs hn
  by_contra hcon
  push Not at hcon
  have hh := Values.handshake (Finset.univ.image p)
  rw [Finset.sum_image fun a _ b _ h => hp.inj h] at hh
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hp.degree_far i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hh] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum
  have h2 : n.choose 2 * 2 + n = n * n := by
    have := Nat.triangle_succ (n-1)
    cases n with
    | zero => rfl
    | succ m => rw [Nat.choose_two_right, Nat.div_mul_cancel (Nat.even_mul_pred_self _).two_dvd]
                simp; ring
  have hk : ∑ i, far p i = 2 * (n.choose 2 - contacts (Finset.univ.image p)) := by omega
  obtain ⟨G, hG, -⟩ := h _ (by omega) p hp hk fun i => by have := hp.degree_far i; omega
  exact absurd hG List.not_mem_nil

end ContactProofs.Enum
