/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SphereBalance
import ContactProofs.PaperA.Critical
import ContactProofs.Next.Prereq.Missing

/-! # The external noncontacts of a critical sphere -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ} {Z : Finset (E d)} {c x : E d}

/-- Every critical component contributes at least one miss for an outside point. -/
theorem misses_critical (hc : OnSphere Z c) (hZ : Separated Z)
    (hx : dist x c ^ 2 ≠ 1 / 2) {C : Finset Z} (hC : C ∈ criticalParts (N Z)) :
    ∃ i ∈ C, dist x i.val ≠ 1 := by
  obtain ⟨hm, hh⟩ := mem_filter.mp hC
  obtain ⟨v, hs, hp, hk⟩ := Critical.positive (N_hermitian Z) (N_nonneg Z hZ) hc.psd hm hh
  obtain ⟨a, ha⟩ := component_nonempty hm
  have hpos : 0 < ∑ i, v i := by
    refine sum_pos' ?_ ⟨a, mem_univ a, hp a ha⟩
    intro i _
    by_cases hi : i ∈ C
    · exact (hp i hi).le
    · exact (hs i hi).symm.le
  exact hc.misses_support hs hpos hk hx

/-- The external factor `a` in equation (budget). -/
theorem misses_on (hc : OnSphere Z c) (hZ : Separated Z)
    (hx : dist x c ^ 2 ≠ 1 / 2) {T : Finset (E d)}
    (ht : ∀ C ∈ criticalParts (N Z), ∀ i ∈ C, i.val ∈ T) :
    (criticalParts (N Z)).card ≤ misses T x := by
  have hex (B : criticalParts (N Z)) : ∃ i ∈ B.val, dist x i.val ≠ 1 :=
    misses_critical hc hZ hx B.property
  choose f hf using hex
  let g : criticalParts (N Z) → ↥(T.filter fun y => dist x y ≠ 1) :=
    fun B => ⟨(f B).val, mem_filter.mpr ⟨ht _ B.property _ (hf B).1, (hf B).2⟩⟩
  have hinj : Function.Injective g := by
    intro A B he
    have he' : f A = f B := Subtype.val_injective
      (congrArg (fun z : ↥(T.filter fun y => dist x y ≠ 1) => z.val) he)
    have ha := piece_eq (W := N Z) (mem_filter.mp A.property).1 (hf A).1
    have hb := piece_eq (W := N Z) (mem_filter.mp B.property).1 (hf B).1
    apply Subtype.ext
    rw [← ha, ← hb, he']
  simpa only [Fintype.card_coe, misses] using Fintype.card_le_of_injective g hinj

theorem misses_le (hc : OnSphere Z c) (hZ : Separated Z)
    (hx : dist x c ^ 2 ≠ 1 / 2) :
    (criticalParts (N Z)).card ≤ misses Z x :=
  misses_on hc hZ hx fun _ _ i _ => i.property

#print axioms misses_le

end ContactProofs.Next
