/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.Heavy
import ContactProofs.Next.Prereq.BlockConnectivity

/-! # Robust configurations and nesting in Lemma `lem:block` -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ}

/-- The supercritical component survives every single deletion. -/
def Robust (S : Finset (E d)) : Prop :=
  (∃ U, HeavyPart S U) ∧ ∀ v ∈ S, ∃ V, HeavyPart (S.erase v) V

/-- The distinguished components in a robust separated set. -/
structure Deletions (S U : Finset (E d)) (D : E d → Finset (E d)) : Prop where
  sep : Separated S
  root : HeavyPart S U
  after : ∀ v ∈ S, HeavyPart (S.erase v) (D v)

variable {S T U V : Finset (E d)} {D D' : E d → Finset (E d)}

theorem Robust.data (h : Robust S) (hS : Separated S) : ∃ U D, Deletions S U D := by
  obtain ⟨⟨U, hU⟩, ha⟩ := h
  choose! D hD using ha
  exact ⟨U, D, hS, hU, hD⟩

namespace Deletions

theorem erase_sep (h : Deletions S U D) (v : E d) : Separated (S.erase v) := by
  intro a ha b hb hab
  exact h.sep (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab

theorem family (h : Deletions S U D) : BlockFamily S U D where
  sub := h.root.subset
  linked := h.root.linked
  inside v hv := (h.after v hv).mono h.root h.sep
    ((h.after v hv).subset.trans (erase_subset _ _))
  deleted v hv hm := (mem_erase.mp ((h.after v hv).subset hm)).1 rfl
  connected v hv := (h.after v hv).linked
  closed v hv y hy x hx hne he :=
    (h.after v hv).closed hy (mem_erase.mpr ⟨hne,hx⟩) he
  outside v hv hn := h.root.mono (h.after v hv) (h.erase_sep v)
    (fun _ hi => mem_erase.mpr ⟨fun e => hn (e ▸ hi), h.root.subset hi⟩)
  nested v hv w hw hn := (h.after v hv).mono (h.after w hw) (h.erase_sep w)
    (fun _ hi => mem_erase.mpr ⟨fun e => hn (e ▸ hi), mem_of_mem_erase ((h.after v hv).subset hi)⟩)

/-- On passage to a robust subset the block can only shrink. -/
theorem nesting (h : Deletions S U D) (h' : Deletions T V D') (ht : T ⊆ S) :
    central T D' ⊆ central S D := by
  intro x hx
  refine mem_filter.mpr ⟨ht (central_sub _ _ hx), ?_⟩
  intro v hv hne
  by_cases hvt : v ∈ T
  · have hs := (h'.after v hvt).subset.trans (erase_subset_erase v ht)
    exact (h'.after v hvt).mono (h.after v hv) (h.erase_sep v) hs (central_mem hx hvt hne)
  · have hs : V ⊆ S.erase v := by
      intro y hy
      have hy' := h'.root.subset hy
      exact mem_erase.mpr ⟨fun e => hvt (e ▸ hy'),ht hy'⟩
    exact h'.root.mono (h.after v hv) (h.erase_sep v) hs (h'.family.subset hx)

/-- When the coordinate at v vanishes, restriction to S minus v still
satisfies all the kernel equations on that smaller set. Hence it is
supported on D(v). This accounts for the attachments without an inverse. -/
theorem kernel_after (h : Deletions S U D) {u : S → ℝ} (hk : (1 - N S) *ᵥ u = 0)
    {v : E d} (hv : v ∈ S) (hz : atPoint u v = 0) (i : S) (hi : i.val ∉ D v) :
    u i = 0 := by
  have hzero (a : S) (he : a.val = v) : u a = 0 := by
    rw [← atPoint_val u a, he, hz]
  by_cases he : i.val = v
  · exact hzero i he
  have hmiss : ∀ a : S, a.val ∉ S.erase v → u a = 0 := by
    intro a ha
    exact hzero a (by by_contra hn; exact ha (mem_erase.mpr ⟨hn,a.property⟩))
  have heq := restrict_kernel (erase_subset v S) hmiss hk
  let a : S.erase v := ⟨i.val, mem_erase.mpr ⟨he,i.property⟩⟩
  exact (h.after v hv).kernel_support (h.erase_sep v) heq a hi

/-- A kernel vector is determined by its central coordinates. -/
theorem kernel_zero (h : Deletions S U D) {u : S → ℝ} (hk : (1 - N S) *ᵥ u = 0)
    (hz : ∀ v ∈ central S D, atPoint u v = 0) : u = 0 := by
  funext i
  by_cases hi : i.val ∈ U
  · obtain ⟨v, hv, hn⟩ := h.family.cover hi
    exact h.kernel_after hk (central_sub _ _ hv) (hz v hv) i hn
  · exact h.root.kernel_support h.sep hk i hi

end Deletions

#print axioms Deletions.family
#print axioms Deletions.nesting
#print axioms Deletions.kernel_zero

end ContactProofs.Next
