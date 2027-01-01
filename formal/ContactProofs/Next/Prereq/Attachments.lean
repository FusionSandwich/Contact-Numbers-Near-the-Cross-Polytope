/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Connected

/-! # The intersection and attachments in Lemma `lem:block` -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open ContactProofs.PaperA

variable {d : ℕ}

/-- The intersection of the sets D(v) ∪ {v}, taken inside S. -/
def central (S : Finset (E d)) (D : E d → Finset (E d)) : Finset (E d) :=
  S.filter fun x => ∀ v ∈ S, x ≠ v → x ∈ D v

/-- Graph properties of the heavy components before and after each deletion. -/
structure BlockFamily (S U : Finset (E d)) (D : E d → Finset (E d)) : Prop where
  sub : U ⊆ S
  linked : Linked U
  inside : ∀ v ∈ S, D v ⊆ U
  deleted : ∀ v ∈ S, v ∉ D v
  connected : ∀ v ∈ S, Linked (D v)
  closed : ∀ v ∈ S, ∀ y ∈ D v, ∀ x ∈ S, x ≠ v → 1 < dist y x → x ∈ D v
  outside : ∀ v ∈ S, v ∉ U → U ⊆ D v
  nested : ∀ v ∈ S, ∀ w ∈ S, w ∉ D v → D v ⊆ D w

variable {S U : Finset (E d)} {D : E d → Finset (E d)} {v w x : E d}

theorem central_sub (S : Finset (E d)) (D : E d → Finset (E d)) : central S D ⊆ S :=
  filter_subset _ _

theorem central_mem (hv : v ∈ central S D) (hw : w ∈ S) (hne : v ≠ w) : v ∈ D w :=
  (mem_filter.mp hv).2 w hw hne

namespace BlockFamily

theorem subset (F : BlockFamily S U D) : central S D ⊆ U := by
  obtain ⟨a, ha⟩ := F.linked.1
  intro y hy
  by_cases he : y = a
  · exact he.symm ▸ ha
  · exact F.inside a (F.sub ha) (central_mem hy (F.sub ha) he)

/-- The deleted vertex itself attaches to the surviving heavy component. -/
theorem touches_survivor (F : BlockFamily S U D) (hv : v ∈ U) :
    ∃ y ∈ D v, 1 < dist y v := by
  have h := F.sub hv
  obtain ⟨y, hy⟩ := (F.connected v h).1
  have hn : ¬ U ⊆ D v := fun hs => F.deleted v h (hs hv)
  obtain ⟨a, ha, han, b, _, hb, hab⟩ :=
    F.linked.2 (D v) ⟨y, F.inside v h hy, hy⟩ hn
  have he : a = v := by
    by_contra hne
    exact han (F.closed v h b hb a (F.sub ha) hne (by rw [dist_comm]; exact hab))
  exact ⟨b, hb, by rw [← he, dist_comm]; exact hab⟩

/-- A vertex lost on deleting another vertex has a strictly larger survivor
when it is itself deleted. -/
theorem strict (F : BlockFamily S U D) (hv : v ∈ U) (hw : w ∈ S)
    (hn : w ∉ D v) (hne : w ≠ v) : (D v).card < (D w).card := by
  have hs := F.nested v (F.sub hv) w hw hn
  obtain ⟨y, hy, hyv⟩ := F.touches_survivor hv
  have hvm := F.closed w hw y (hs hy) v (F.sub hv) (Ne.symm hne) hyv
  exact card_lt_card ⟨hs, fun h => F.deleted v (F.sub hv) (h hvm)⟩

/-- Choose a smallest survivor omitting x. Its deleted vertex must be central. -/
theorem cover (F : BlockFamily S U D) (hx : x ∈ U) :
    ∃ v ∈ central S D, x ∉ D v := by
  let A := U.filter fun v => x ∉ D v
  have ha : x ∈ A := mem_filter.mpr ⟨hx, F.deleted x (F.sub hx)⟩
  obtain ⟨v, hv, hmin⟩ := exists_min_image A (fun w => (D w).card) ⟨x, ha⟩
  have hvu := (mem_filter.mp hv).1
  have hvs := F.sub hvu
  have hnx := (mem_filter.mp hv).2
  refine ⟨v, mem_filter.mpr ⟨hvs, ?_⟩, hnx⟩
  intro w hw hne
  by_contra hn
  have hwu : w ∈ U := by
    by_contra h
    exact hn (F.outside w hw h hvu)
  have hwa : w ∈ A := mem_filter.mpr ⟨hwu, fun h => hnx (F.nested w hw v hvs hn h)⟩
  exact (F.strict hwu hvs hn hne).not_ge (hmin w hwa)

theorem nonempty (F : BlockFamily S U D) : (central S D).Nonempty := by
  obtain ⟨x, hx⟩ := F.linked.1
  obtain ⟨v, hv, _⟩ := F.cover hx
  exact ⟨v,hv⟩

theorem two_le (F : BlockFamily S U D) : 2 ≤ (central S D).card := by
  obtain ⟨v, hv⟩ := F.nonempty
  have hvs := central_sub _ _ hv
  obtain ⟨x, hx⟩ := (F.connected v hvs).1
  obtain ⟨w, hw, hn⟩ := F.cover (F.inside v hvs hx)
  exact one_lt_card.mpr ⟨v, hv, w, hw, fun he => hn (he ▸ hx)⟩

/-- Two distinct central vertices cannot both lose the same point of U. -/
theorem unique (F : BlockFamily S U D) (hx : x ∈ U)
    (hv : v ∈ central S D) (hw : w ∈ central S D) (hnv : x ∉ D v) (hnw : x ∉ D w) :
    v = w := by
  by_contra hne
  have hvs := central_sub _ _ hv
  have hws := central_sub _ _ hw
  have hvw := central_mem hv hws hne
  have hwv := central_mem hw hvs (Ne.symm hne)
  have hn : ¬ U ⊆ D v ∪ D w := by
    intro h
    exact (mem_union.mp (h hx)).elim hnv hnw
  obtain ⟨a, ha, hna, b, _, hb, hab⟩ :=
    F.linked.2 _ ⟨v, F.subset hv, mem_union_right _ hvw⟩ hn
  have hav : a ≠ v := fun he => hna (by rw [he]; exact mem_union_right _ hvw)
  have haw : a ≠ w := fun he => hna (by rw [he]; exact mem_union_left _ hwv)
  have hba : 1 < dist b a := by rwa [dist_comm]
  apply hna
  rcases mem_union.mp hb with hb' | hb'
  · exact mem_union_left _ (F.closed v hvs b hb' a (F.sub ha) hav hba)
  · exact mem_union_right _ (F.closed w hws b hb' a (F.sub ha) haw hba)

end BlockFamily

#print axioms BlockFamily.cover
#print axioms BlockFamily.two_le
#print axioms BlockFamily.unique

end ContactProofs.Next
