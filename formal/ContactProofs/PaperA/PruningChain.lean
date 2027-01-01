/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PruningStep
import ContactProofs.PaperA.Depth

/-! # The last four persistent levels in Section three_trees -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d w m n : ℕ} {X : Finset (E d)}

namespace Pruned

theorem last_four (hd : d = 6 ∨ d = 7) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 4*d+1) (hp : Deep X 1) :
    ∃ w, ∃ P : Pruned X w 5, ∃ Q : Pruned X w 4, ∃ R : Pruned X w 3, ∃ T : Pruned X w 2,
      P.Next Q ∧ Q.Next R ∧ R.Next T ∧
      ∃ A : Pruned X w d, A.S = X ∧ A.U.card+w = X.card ∧
        (A.Next P ∨ ∃ L : Pruned X w 6, A.Next L ∧ L.Next P) := by
  obtain ⟨w,A,hA,hU⟩ := start hd hn hX he hp
  have h5 : ∃ P : Pruned X w 5, A.Next P ∨ ∃ L : Pruned X w 6, A.Next L ∧ L.Next P := by
    rcases hd with h|h
    · subst d
      obtain ⟨P,hh⟩ := A.next_level (Or.inl rfl) hp (by decide) (by decide)
      exact ⟨P,Or.inl hh⟩
    · subst d
      obtain ⟨L,hL⟩ := A.next_level (Or.inr rfl) hp (by decide) (by decide)
      obtain ⟨P,hP⟩ := L.next_level (Or.inr rfl) hp (by decide) (by decide)
      exact ⟨P,Or.inr ⟨L,hL,hP⟩⟩
  obtain ⟨P,hP⟩ := h5
  obtain ⟨Q,hQ⟩ := P.next_level hd hp (by decide) (by omega)
  obtain ⟨R,hR⟩ := Q.next_level hd hp (by decide) (by omega)
  obtain ⟨T,hT⟩ := R.next_level hd hp (by decide) (by omega)
  exact ⟨w,P,Q,R,T,hQ,hR,hT,A,hA,hU,hP⟩

theorem stop (T : Pruned X w 2) : Reaches T.S (d+3) := by
  apply reaches_of_not_deep (t := 0)
  intro hp
  have hn := T.size
  have h := (depth_cost 1 (t := 0) (by decide) T.del hp (by omega)).1
  have hu := T.edges
  have hh : pruningBound d w 2 ≤ 1 := by norm_num [pruningBound] <;> split_ifs <;> omega
  omega

theorem Next.max_three {P : Pruned X w m} {Q : Pruned X w n} (h : P.Next Q)
    (hp : Deep X 1) (hm : m = n+1) (hn : 2 ≤ n)
    (he : noncontacts P.B + 3 ≤ P.B.card + 2*m) :
    ∀ y ∈ P.B, (neighbors P.B y).card ≤ 3 := by
  obtain ⟨v,_,_,_,hmax,hdrop⟩ := h
  intro y hy
  have hh := hmax y hy
  have hl := Q.lower hp hn
  omega

theorem three_level (R : Pruned X w 3) (hp : Deep X 1) :
    noncontacts R.B = R.B.card + 3 ∧ (d = 7 → 0 < w) := by
  have he := R.edges
  change noncontacts R.B ≤ R.B.card + pruningBound d w 3 at he
  have hl := R.lower hp (by decide)
  norm_num [pruningBound] at he
  split at he <;> omega

theorem four_level (Q : Pruned X w 4) (hp : Deep X 1) (hd : d = 6 ∨ d = 7) :
    noncontacts Q.B = Q.B.card+5 ∨
      (noncontacts Q.B = Q.B.card+6 ∧
        ((d = 6 ∧ w = 2) ∨ w+3 = d)) := by
  have he := Q.edges
  change noncontacts Q.B ≤ Q.B.card + pruningBound d w 4 at he
  have hl := Q.lower hp (by decide)
  have hw := Q.width
  norm_num [pruningBound] at he
  split_ifs at he <;> omega

end Pruned
#print axioms Pruned.last_four
#print axioms Pruned.stop
#print axioms Pruned.four_level

end ContactProofs.PaperA
