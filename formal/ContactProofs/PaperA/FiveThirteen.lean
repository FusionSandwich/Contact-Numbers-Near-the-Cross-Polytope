/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ExceptionDeletion
import ContactProofs.PaperA.ThreeBudget
import ContactProofs.PaperA.Containment

/-! # Thirteen points in dimension five and Lemma `j3:seventh` -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {X : Finset (E 5)}

/-- Under the excess contact assumption every deletion costing at most
sixteen noncontacts is the exception. An orthoplex in it would still
be present in the full thirteen-point set. -/
theorem five_deletion (hc : Containment) (hn : X.card = 13) (hX : Separated X)
    (he : noncontacts X ≤ 20) (x : E 5) (hx : x ∈ X) (hs : noncontacts (X.erase x) ≤ 16) :
    Congruent exceptional (X.erase x) := by
  have hn' : (X.erase x).card = 2*5+2 := by rw [card_erase_of_mem hx,hn] <;> decide
  rcases hc 5 (by decide) _ hn' (separated_subset hX (erase_subset x X)) hs with h|h
  · obtain ⟨f,hf⟩ := h
    have ho : ¬ Values.OddSquare 5 := by
      rintro ⟨m,hm,h⟩
      nlinarith
    have hb : ThreeSparse X := ⟨by omega,fun h => (ho h).elim⟩
    exact (no_three_core (by decide) hn hX hb ⟨f,hf.trans (erase_subset _ _)⟩).elim
  · obtain ⟨h,hc'⟩ := h
    cases h
    exact hc'

theorem five_upper_of (hc : Containment) (hn : X.card = 13) (hX : Separated X) :
    contacts X ≤ 57 := by
  by_contra! h
  have he : noncontacts X ≤ 20 := by
    rw [noncontacts,hn,show Nat.choose 13 2 = 78 by decide]
    omega
  have hm : 16 ≤ noncontacts X := by
    by_contra! hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < X.card by omega)
    have hmon := noncontacts_mono (erase_subset x X)
    have hdel := five_deletion hc hn hX he x hx (by omega)
    have hk : noncontacts (X.erase x) = 16 := by
      rw [noncontacts,card_erase_of_mem hx,hn,hdel.contacts_eq,exceptional_spec.2.2] <;> decide
    omega
  exact exceptional_deletions_impossible hn hX he hm fun y hy hu =>
    exception_graph (five_deletion hc hn hX he y hy hu)

theorem five_thirteen : IsMaxContacts 5 13 57 := by
  refine ⟨lower_five_thirteen,?_⟩
  rintro k ⟨Y,hn,hY,rfl⟩
  exact five_upper_of containment hn hY

/-- The exact extension statement at the displayed exceptional set. -/
def SeventhLemma : Prop :=
  (∀ x : E 5, (∀ y ∈ exceptional, 1 ≤ dist x y) → degree exceptional x ≤ 7) ∧
    ∃ x : E 5, (∀ y ∈ exceptional, 1 ≤ dist x y) ∧ degree exceptional x = 7

theorem seventh : SeventhLemma := by
  constructor
  · intro x hx
    obtain ⟨hn,hs,he⟩ := add_point exceptional_spec.2.1 hx
    rw [exceptional_spec.1] at hn
    rw [exceptional_spec.2.2] at he
    have hu := five_upper_of containment hn hs
    omega
  · let x := exceptionPoint 12
    have hx (y) (hy : y ∈ exceptional) : 1 ≤ dist x y := by
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact exception_sep 12 i.castSucc (by
        intro h
        have h' := congrArg Fin.val h
        have hi := i.isLt
        change 12 = i.val at h'
        omega)
    have heq : insert x exceptional = exceptionSet (id : Fin 13 → Fin 13) := by
      ext y
      constructor
      · intro hy
        rcases mem_insert.mp hy with h|h
        · exact mem_image.mpr ⟨12,mem_univ _,h.symm⟩
        · obtain ⟨i,_,rfl⟩ := mem_image.mp h
          exact mem_image.mpr ⟨i.castSucc,mem_univ _,rfl⟩
      · intro hy
        obtain ⟨i,_,rfl⟩ := mem_image.mp hy
        by_cases h : i.val < 12
        · exact mem_insert_of_mem (mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩)
        · have hi : i = 12 := by omega
          rw [hi]
          exact mem_insert_self _ _
    have h := contacts_insert (fresh hx)
    have ht := (exception_spec (f := id) Function.injective_id).2.2
    rw [raw_thirteen] at ht
    rw [heq,ht,exceptional_spec.2.2] at h
    exact ⟨x,hx,by omega⟩

#print axioms five_thirteen
#print axioms seventh

end ContactProofs.PaperA
