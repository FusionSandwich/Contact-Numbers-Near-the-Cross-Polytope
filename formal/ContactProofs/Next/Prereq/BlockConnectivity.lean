/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Prereq.Attachments

/-! # Connectivity after removing the attachments in Lemma `lem:block` -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next.BlockFamily
open ContactProofs.PaperA

variable {d : ℕ} {S U : Finset (E d)} {D : E d → Finset (E d)}
variable (F : BlockFamily S U D) {x y v : E d}

/-- Contract every attachment onto its unique vertex of the central block. -/
def project (F : BlockFamily S U D) (x : E d) : E d :=
  if hx : x ∈ U then (F.cover hx).choose else x

theorem project_spec (hx : x ∈ U) :
    F.project x ∈ central S D ∧ x ∉ D (F.project x) := by
  rw [project, dite_eq_left hx]
  exact (F.cover hx).choose_spec

theorem project_self (hv : v ∈ central S D) : F.project v = v := by
  obtain ⟨h, hn⟩ := F.project_spec (F.subset hv)
  exact F.unique (F.subset hv) h hv hn (F.deleted v (central_sub _ _ hv))

theorem project_ne (hv : v ∈ S) (hx : x ∈ D v) : F.project x ≠ v := by
  have hn := (F.project_spec (F.inside v hv hx)).2
  intro he
  rw [he] at hn
  exact hn hx

/-- An edge crossing between two different attachments must start at the
central vertex of its own attachment. -/
theorem crossing (hx : x ∈ U) (hy : y ∈ U)
    (he : 1 < dist x y) (hne : F.project x ≠ F.project y) : x = F.project x := by
  obtain ⟨hv, hnx⟩ := F.project_spec hx
  obtain ⟨hw, hny⟩ := F.project_spec hy
  have hym : y ∈ D (F.project x) := by
    by_contra hn
    exact hne (F.unique hy hv hw hn hny)
  by_contra hn
  exact hnx (F.closed _ (central_sub _ _ hv) y hym x (F.sub hx) hn (by rwa [dist_comm]))

/-- Pull a cut back across the contraction. Its crossing edge is already
an edge of the central block. -/
theorem linked_projection {T K : Finset (E d)}
    (ht : Linked T) (htu : T ⊆ U) (hkt : K ⊆ T) (hkb : K ⊆ central S D)
    (hk : ∀ a ∈ T, F.project a ∈ K) : Linked K := by
  constructor
  · obtain ⟨a, ha⟩ := ht.1
    exact ⟨_, hk a ha⟩
  intro R hm hn
  let A := T.filter fun x => F.project x ∈ R
  obtain ⟨a, ha, har⟩ := hm
  have haA : a ∈ A :=
    mem_filter.mpr ⟨hkt ha, by rw [F.project_self (hkb ha)]; exact har⟩
  have hna : ¬ T ⊆ A := by
    intro h
    apply hn
    intro b hb
    have hbr := (mem_filter.mp (h (hkt hb))).2
    rwa [F.project_self (hkb hb)] at hbr
  obtain ⟨p, hp, hpa, q, hq, hqa, he⟩ := ht.2 A ⟨a, hkt ha, haA⟩ hna
  have hpr : F.project p ∉ R := fun h => hpa (mem_filter.mpr ⟨hp, h⟩)
  have hqr : F.project q ∈ R := (mem_filter.mp hqa).2
  have hne : F.project p ≠ F.project q := fun h => hpr (h.symm ▸ hqr)
  refine ⟨_, hk p hp, hpr, _, hk q hq, hqr, ?_⟩
  rw [← F.crossing (htu hp) (htu hq) he hne,
    ← F.crossing (htu hq) (htu hp) (by rwa [dist_comm]) (Ne.symm hne)]
  exact he

/-- The central block is connected. -/
theorem central_linked (F : BlockFamily S U D) : Linked (central S D) :=
  F.linked_projection F.linked (Subset.refl _) F.subset (Subset.refl _)
    (fun _ h => (F.project_spec h).1)

/-- The central block remains connected after any one deletion. -/
theorem erase_linked (F : BlockFamily S U D) (hv : v ∈ central S D) :
    Linked ((central S D).erase v) := by
  have hvs := central_sub _ _ hv
  refine F.linked_projection (F.connected v hvs) (F.inside v hvs) ?_ (erase_subset _ _) ?_
  · intro x hx
    exact central_mem (mem_erase.mp hx).2 hvs (mem_erase.mp hx).1
  · intro x hx
    exact mem_erase.mpr ⟨F.project_ne hvs hx, (F.project_spec (F.inside v hvs hx)).1⟩

/-- Any neighbor of v retained in D(v) is central. -/
theorem central_neighbor (F : BlockFamily S U D) (hv : v ∈ central S D)
    (hx : x ∈ D v) (he : 1 < dist v x) : x ∈ central S D := by
  have hvs := central_sub _ _ hv
  have hxu := F.inside v hvs hx
  have hne : F.project x ≠ F.project v := by
    rw [F.project_self hv]
    exact F.project_ne hvs hx
  have h := F.crossing hxu (F.subset hv) (by rwa [dist_comm]) hne
  exact h.symm ▸ (F.project_spec hxu).1

#print axioms central_linked
#print axioms erase_linked

end ContactProofs.Next.BlockFamily
