/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # The finite recurrence table in Lemma `j3:depth` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- Bounds on the excess at level m. Initial values, including d=6,
come from the original budget. Only levels three through seven need
the width parameter. -/
def pruningBound (d w m : ℕ) : ℕ :=
  if m = 7 then 12+w
  else if m = 6 then (if d = 6 then 10+w else if w ≤ 2 then 9+w else 8+w)
  else if m = 5 then (if d = 6 then min (7+w) 9 else
    if w ≤ 2 then 6+w else 5+w)
  else if m = 4 then (if d = 6 then (if w ≤ 1 then 5 else 6) else
    if w = 0 then 4 else if w = 4 then 6 else 5)
  else if m = 3 then (if d = 7 ∧ w = 0 then 2 else 3)
  else if m = 2 then (if d = 7 ∧ w = 0 then 0 else 1)
  else 0

/-- The tests for drops of two, three and four, with no divisions. -/
def ValidDrop (B C D : ℕ) : Prop :=
  C ≤ D+2 ∨ (C ≤ D+3 ∧ B < 2*C) ∨ (C ≤ D+4 ∧ B < C ∧ B+2 < 2*C)

instance (B C D : ℕ) : Decidable (ValidDrop B C D) := by
  unfold ValidDrop
  infer_instance

set_option maxHeartbeats 1500000 in
theorem pruning_table_check :
    ∀ d : Fin 8, ∀ w : Fin 5, ∀ m : Fin 8,
      6 ≤ d.val → w.val+3 ≤ d.val → 3 ≤ m.val → m.val ≤ d.val →
      ValidDrop (d.val+3+m.val-w.val) (pruningBound d.val w.val m.val)
        (pruningBound d.val w.val (m.val-1)) := by
  decide +kernel

theorem pruning_step {d w m b e b' e' k : ℕ}
    (hd : d = 6 ∨ d = 7) (hw : w+3 ≤ d) (hl : 3 ≤ m) (hu : m ≤ d)
    (hb : b+w ≤ d+3+m) (he : e ≤ b+pruningBound d w m)
    (hdrop : e'+b+k ≤ e+b'+1)
    (h3 : 3 ≤ k) (h4 : 3*b < 2*e → 4 ≤ k) (h5 : 4*b < 2*e → 5 ≤ k) :
    e' ≤ b'+pruningBound d w (m-1) := by
  have ht : ValidDrop (d+3+m-w) (pruningBound d w m) (pruningBound d w (m-1)) :=
    pruning_table_check ⟨d,by omega⟩ ⟨w,by omega⟩ ⟨m,by omega⟩ (by change 6 ≤ d; omega) hw hl hu
  unfold ValidDrop at ht
  omega

#print axioms pruning_table_check
#print axioms pruning_step

end ContactProofs.PaperA
