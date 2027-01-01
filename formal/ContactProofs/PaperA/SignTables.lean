/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Rectangular sign tables with pairwise orthogonal rows -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- The signed entries and row condition used for pairwise touching sign words. -/
structure SignRows {R C : Type} [Fintype C] (A : R → C → ℤ) : Prop where
  entry : ∀ i c, A i c = 1 ∨ A i c = -1
  orth : ∀ i j, i ≠ j → ∑ c, A i c * A j c = 0

def SignOrder (n l : ℕ) := ∃ A : Fin n → Fin l → ℤ, SignRows A

variable {n l k : ℕ}

theorem SignRows.order {R C : Type} [Fintype R] [Fintype C] {A : R → C → ℤ}
    (ha : SignRows A) (hn : n ≤ Fintype.card R) (hl : Fintype.card C = l) :
    SignOrder n l := by
  let e := (Fintype.equivFin R).symm
  let f := fun i : Fin n => e ⟨i.val,lt_of_lt_of_le i.isLt hn⟩
  have hi : Function.Injective f := by
    intro i j h
    exact Fin.ext (congrArg (fun u : Fin (Fintype.card R) => u.val) (e.injective h))
  let p := (Fintype.equivFinOfCardEq hl).symm
  refine ⟨fun i c => A (f i) (p c),fun _ _ => ha.entry _ _,fun i j h => ?_⟩
  exact (p.sum_comp (fun c => A (f i) c * A (f j) c)).trans (ha.orth _ _ (hi.ne h))

theorem SignOrder.zero (n : ℕ) : SignOrder n 0 :=
  ⟨fun _ _ => 1,fun _ _ => Or.inl rfl,fun _ _ _ => by simp⟩

theorem SignOrder.add (h : SignOrder n l) (g : SignOrder n k) : SignOrder n (l+k) := by
  obtain ⟨A,ha⟩ := h
  obtain ⟨B,hb⟩ := g
  let p (i : Fin n) := Sum.elim (A i) (B i)
  have hp : SignRows p := by
    constructor
    · intro i c
      cases c with
      | inl u => exact ha.entry i u
      | inr v => exact hb.entry i v
    · intro i j hij
      rw [Fintype.sum_sum_type]
      exact (congrArg₂ (· + ·) (ha.orth i j hij) (hb.orth i j hij)).trans (zero_add _)
  exact hp.order (by simp) (by simp)

theorem SignOrder.multiple (h : SignOrder n l) (k : ℕ) : SignOrder n (k*l) := by
  induction k with
  | zero => rw [zero_mul]; exact SignOrder.zero _
  | succ k ih => rw [Nat.succ_mul]; exact ih.add h

/-- The doubling construction for powers of two. -/
theorem SignOrder.double (h : SignOrder n n) : SignOrder (2*n) (2*n) := by
  obtain ⟨A,ha⟩ := h
  let p : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n) → ℤ :=
    Sum.elim (fun i => Sum.elim (A i) (A i)) (fun i => Sum.elim (A i) (fun j => -A i j))
  have hp : SignRows p := by
    constructor
    · intro i c
      cases i with
      | inl i =>
        cases c with
        | inl j => exact ha.entry i j
        | inr j => exact ha.entry i j
      | inr i =>
        cases c with
        | inl j => exact ha.entry i j
        | inr j =>
          change -A i j = 1 ∨ -A i j = -1
          rcases ha.entry i j with he | he <;> rw [he] <;> norm_num
    · intro i j hij
      cases i with
      | inl i =>
        cases j with
        | inl j =>
          have hn : i ≠ j := fun e => hij (by rw [e])
          simp [p,Fintype.sum_sum_type,ha.orth i j hn]
        | inr j => simp [p,Fintype.sum_sum_type]
      | inr i =>
        cases j with
        | inl j => simp [p,Fintype.sum_sum_type]
        | inr j =>
          have hn : i ≠ j := fun e => hij (by rw [e])
          simp [p,Fintype.sum_sum_type,ha.orth i j hn]
  exact hp.order (by simp [two_mul]) (by simp [two_mul])

theorem binary_signs (k : ℕ) : SignOrder (2^k) (2^k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact ⟨fun _ _ => 1,fun _ _ => Or.inl rfl,fun i j h => (h (Subsingleton.elim i j)).elim⟩
  | succ k ih => rw [pow_succ']; exact ih.double

#print axioms binary_signs
#print axioms SignOrder.add

end ContactProofs.PaperA
