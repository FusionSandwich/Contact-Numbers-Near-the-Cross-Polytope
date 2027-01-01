/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import Mathlib

/-! # Deletions that destroy a persistent component

A graph has, for some of the induced subgraphs, a distinguished component, and a distinguished
component of a smaller set lies inside that of a larger one. Then about `e/5` deletions reach a
set with no distinguished component, `e` the number of edges. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Frag

variable {ι : Type*} [Fintype ι] (G : SimpleGraph ι)

def nbs (S : Finset ι) (x : ι) : Finset ι := S.filter fun y => G.Adj x y

/-- Twice the number of edges in `S`. -/
def twice (S : Finset ι) : ℕ := ∑ x ∈ S, (nbs G S x).card

/-- Connectivity stated with cuts. -/
def Linked (S : Finset ι) : Prop :=
  S.Nonempty ∧ ∀ R : Finset ι, (∃ y ∈ S, y ∈ R) → ¬ S ⊆ R →
    ∃ x ∈ S, x ∉ R ∧ ∃ y ∈ S, y ∈ R ∧ G.Adj x y

variable {G} {S T U V K B : Finset ι} {v w x y : ι}

theorem mem_nbs : y ∈ nbs G S x ↔ y ∈ S ∧ G.Adj x y := mem_filter

theorem nbs_mono (h : S ⊆ T) (x : ι) : nbs G S x ⊆ nbs G T x := filter_subset_filter _ h

theorem twice_mono (h : S ⊆ T) : twice G S ≤ twice G T :=
  (sum_le_sum fun x _ => card_le_card (nbs_mono h x)).trans (sum_le_sum_of_subset h)

theorem twice_insert (hx : x ∉ S) : twice G (insert x S) = twice G S + 2*(nbs G S x).card := by
  have h1 : nbs G (insert x S) x = nbs G S x := by
    ext y
    simp only [mem_nbs, mem_insert]
    constructor
    · rintro ⟨rfl | h,h2⟩
      · exact absurd h2 (G.loopless.irrefl _)
      · exact ⟨h,h2⟩
    · exact fun h => ⟨Or.inr h.1,h.2⟩
  have h2 : ∀ y ∈ S, (nbs G (insert x S) y).card = (nbs G S y).card + if G.Adj x y then 1 else 0 := by
    intro y _
    by_cases h : G.Adj x y
    · have : nbs G (insert x S) y = insert x (nbs G S y) := by
        unfold nbs; rw [filter_insert, if_pos h.symm]
      rw [this, card_insert_of_notMem (fun h' => hx (mem_nbs.mp h').1), if_pos h]
    · have : nbs G (insert x S) y = nbs G S y := by
        unfold nbs; rw [filter_insert, if_neg fun h' => h h'.symm]
      rw [this, if_neg h, add_zero]
  unfold twice
  rw [sum_insert hx, h1, sum_congr rfl h2, sum_add_distrib, ← card_filter]
  change _ + (_ + (nbs G S x).card) = _
  omega

theorem twice_erase (hx : x ∈ S) : twice G S = twice G (S.erase x) + 2*(nbs G S x).card := by
  have h := twice_insert (G := G) (notMem_erase x S)
  rw [insert_erase hx] at h
  have h1 : nbs G (S.erase x) x = nbs G S x := by
    ext y
    simp only [mem_nbs, mem_erase]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.ne',h.1⟩,h.2⟩⟩
  rw [h, h1]

private theorem grow (hk : Linked G K) (n : ℕ) (hst : S ⊆ K) (hm : S.Nonempty)
    (hn : K.card ≤ S.card + n) : twice G S + 2*K.card ≤ twice G K + 2*S.card := by
  induction n generalizing S with
  | zero => rw [eq_of_subset_of_card_le hst (by omega)]
  | succ n ih =>
    by_cases hks : K ⊆ S
    · rw [Subset.antisymm hst hks]
    obtain ⟨y0,hy0⟩ := hm
    obtain ⟨x,hx,hxs,y,_,hy,hxy⟩ := hk.2 S ⟨y0,hst hy0,hy0⟩ hks
    have hc := card_insert_of_notMem hxs
    have h1 := ih (insert_subset hx hst) ⟨x,mem_insert_self _ _⟩ (by omega)
    have h2 := twice_insert (G := G) hxs
    have h3 : 0 < (nbs G S x).card := card_pos.mpr ⟨y,mem_nbs.mpr ⟨hy,hxy⟩⟩
    omega

/-- Edges minus vertices increase with connected enlargement. -/
theorem Linked.cycle_mono (h : Linked G T) (hst : S ⊆ T) (hs : S.Nonempty) :
    twice G S + 2*T.card ≤ twice G T + 2*S.card := grow h T.card hst hs (by omega)

theorem Linked.tree_bound (h : Linked G T) : 2*T.card ≤ twice G T + 2 := by
  obtain ⟨x,hx⟩ := h.1
  have := h.cycle_mono (singleton_subset_iff.mpr hx) (singleton_nonempty x)
  rw [card_singleton] at this
  omega

theorem Linked.has_neighbor (hl : Linked G B) (hn : 2 ≤ B.card) (ha : x ∈ B) :
    (nbs G B x).Nonempty := by
  obtain ⟨z,hz,_,y,_,hy,he⟩ := hl.2 {x} ⟨x,ha,mem_singleton_self x⟩ fun h => by
    have := card_le_card h
    rw [card_singleton] at this
    omega
  rw [mem_singleton] at hy
  exact ⟨z,mem_nbs.mpr ⟨hz,by rw [← hy]; exact he.symm⟩⟩

theorem min_two (hl : Linked G B) (hn : 3 ≤ B.card)
    (he : ∀ x ∈ B, Linked G (B.erase x)) (hv : v ∈ B) : 2 ≤ (nbs G B v).card := by
  obtain ⟨x,hx⟩ := hl.has_neighbor (by omega) hv
  obtain ⟨hxb,hxv⟩ := mem_nbs.mp hx
  obtain ⟨y,hy⟩ := (he x hxb).has_neighbor (by rw [card_erase_of_mem hxb]; omega)
    (mem_erase.mpr ⟨hxv.ne,hv⟩)
  obtain ⟨hym,hyd⟩ := mem_nbs.mp hy
  exact one_lt_card.mpr ⟨y,mem_nbs.mpr ⟨mem_of_mem_erase hym,hyd⟩,x,hx,(mem_erase.mp hym).1⟩

/-! ## The block -/

/-- The intersection of the sets `D v ∪ {v}`. -/
def central (S : Finset ι) (D : ι → Finset ι) : Finset ι :=
  S.filter fun x => ∀ v ∈ S, x ≠ v → x ∈ D v

structure Family (G : SimpleGraph ι) (S U : Finset ι) (D : ι → Finset ι) : Prop where
  sub : U ⊆ S
  linked : Linked G U
  inside : ∀ v ∈ S, D v ⊆ U
  deleted : ∀ v ∈ S, v ∉ D v
  connected : ∀ v ∈ S, Linked G (D v)
  closed : ∀ v ∈ S, ∀ y ∈ D v, ∀ x ∈ S, x ≠ v → G.Adj y x → x ∈ D v
  outside : ∀ v ∈ S, v ∉ U → U ⊆ D v
  nested : ∀ v ∈ S, ∀ w ∈ S, w ∉ D v → D v ⊆ D w

variable {D : ι → Finset ι}

theorem central_sub (S : Finset ι) (D : ι → Finset ι) : central S D ⊆ S := filter_subset _ _

theorem central_mem (hv : v ∈ central S D) (hw : w ∈ S) (hne : v ≠ w) : v ∈ D w :=
  (mem_filter.mp hv).2 w hw hne

namespace Family

theorem subset (F : Family G S U D) : central S D ⊆ U := by
  obtain ⟨a,ha⟩ := F.linked.1
  intro y hy
  by_cases he : y = a
  · exact he.symm ▸ ha
  · exact F.inside a (F.sub ha) (central_mem hy (F.sub ha) he)

theorem touches (F : Family G S U D) (hv : v ∈ U) : ∃ y ∈ D v, G.Adj y v := by
  have h := F.sub hv
  obtain ⟨y,hy⟩ := (F.connected v h).1
  obtain ⟨a,ha,han,b,_,hb,hab⟩ := F.linked.2 (D v) ⟨y,F.inside v h hy,hy⟩
    fun hs => F.deleted v h (hs hv)
  have he : a = v := by
    by_contra hne
    exact han (F.closed v h b hb a (F.sub ha) hne hab.symm)
  exact ⟨b,hb,by rw [← he]; exact hab.symm⟩

theorem strict (F : Family G S U D) (hv : v ∈ U) (hw : w ∈ S)
    (hn : w ∉ D v) (hne : w ≠ v) : (D v).card < (D w).card := by
  have hs := F.nested v (F.sub hv) w hw hn
  obtain ⟨y,hy,hyv⟩ := F.touches hv
  have hvm := F.closed w hw y (hs hy) v (F.sub hv) hne.symm hyv
  exact card_lt_card ⟨hs,fun h => F.deleted v (F.sub hv) (h hvm)⟩

theorem cover (F : Family G S U D) (hx : x ∈ U) : ∃ v ∈ central S D, x ∉ D v := by
  let A := U.filter fun v => x ∉ D v
  have ha : x ∈ A := mem_filter.mpr ⟨hx,F.deleted x (F.sub hx)⟩
  obtain ⟨v,hv,hmin⟩ := exists_min_image A (fun w => (D w).card) ⟨x,ha⟩
  have hvu := (mem_filter.mp hv).1
  have hvs := F.sub hvu
  have hnx := (mem_filter.mp hv).2
  refine ⟨v,mem_filter.mpr ⟨hvs,?_⟩,hnx⟩
  intro w hw hne
  by_contra hn
  have hwu : w ∈ U := by
    by_contra h
    exact hn (F.outside w hw h hvu)
  have hwa : w ∈ A := mem_filter.mpr ⟨hwu,fun h => hnx (F.nested w hw v hvs hn h)⟩
  exact (F.strict hwu hvs hn hne).not_ge (hmin w hwa)

theorem nonempty (F : Family G S U D) : (central S D).Nonempty := by
  obtain ⟨x,hx⟩ := F.linked.1
  obtain ⟨v,hv,_⟩ := F.cover hx
  exact ⟨v,hv⟩

theorem two_le (F : Family G S U D) : 2 ≤ (central S D).card := by
  obtain ⟨v,hv⟩ := F.nonempty
  have hvs := central_sub _ _ hv
  obtain ⟨x,hx⟩ := (F.connected v hvs).1
  obtain ⟨w,hw,hn⟩ := F.cover (F.inside v hvs hx)
  exact one_lt_card.mpr ⟨v,hv,w,hw,fun he => hn (he ▸ hx)⟩

theorem unique (F : Family G S U D) (hx : x ∈ U)
    (hv : v ∈ central S D) (hw : w ∈ central S D) (hnv : x ∉ D v) (hnw : x ∉ D w) : v = w := by
  by_contra hne
  have hvs := central_sub _ _ hv
  have hws := central_sub _ _ hw
  have hvw := central_mem hv hws hne
  have hwv := central_mem hw hvs (Ne.symm hne)
  have hn : ¬ U ⊆ D v ∪ D w := fun h => (mem_union.mp (h hx)).elim hnv hnw
  obtain ⟨a,ha,hna,b,_,hb,hab⟩ := F.linked.2 _ ⟨v,F.subset hv,mem_union_right _ hvw⟩ hn
  have hav : a ≠ v := fun he => hna (by rw [he]; exact mem_union_right _ hvw)
  have haw : a ≠ w := fun he => hna (by rw [he]; exact mem_union_left _ hwv)
  apply hna
  rcases mem_union.mp hb with hb' | hb'
  · exact mem_union_left _ (F.closed v hvs b hb' a (F.sub ha) hav hab.symm)
  · exact mem_union_right _ (F.closed w hws b hb' a (F.sub ha) haw hab.symm)

/-- Contract every attachment onto its vertex of the block. -/
def project (F : Family G S U D) (x : ι) : ι := if hx : x ∈ U then (F.cover hx).choose else x

theorem project_spec (F : Family G S U D) (hx : x ∈ U) :
    F.project x ∈ central S D ∧ x ∉ D (F.project x) := by
  rw [project, dif_pos hx]
  exact (F.cover hx).choose_spec

theorem project_self (F : Family G S U D) (hv : v ∈ central S D) : F.project v = v := by
  obtain ⟨h,hn⟩ := F.project_spec (F.subset hv)
  exact F.unique (F.subset hv) h hv hn (F.deleted v (central_sub _ _ hv))

theorem project_ne (F : Family G S U D) (hv : v ∈ S) (hx : x ∈ D v) : F.project x ≠ v := by
  have hn := (F.project_spec (F.inside v hv hx)).2
  intro he
  rw [he] at hn
  exact hn hx

theorem crossing (F : Family G S U D) (hx : x ∈ U) (hy : y ∈ U) (he : G.Adj x y)
    (hne : F.project x ≠ F.project y) : x = F.project x := by
  obtain ⟨hv,hnx⟩ := F.project_spec hx
  obtain ⟨hw,hny⟩ := F.project_spec hy
  have hym : y ∈ D (F.project x) := by
    by_contra hn
    exact hne (F.unique hy hv hw hn hny)
  by_contra hn
  exact hnx (F.closed _ (central_sub _ _ hv) y hym x (F.sub hx) hn he.symm)

theorem linked_projection (F : Family G S U D) {T K : Finset ι}
    (ht : Linked G T) (htu : T ⊆ U) (hkt : K ⊆ T) (hkb : K ⊆ central S D)
    (hk : ∀ a ∈ T, F.project a ∈ K) : Linked G K := by
  constructor
  · obtain ⟨a,ha⟩ := ht.1
    exact ⟨_,hk a ha⟩
  intro R hm hn
  let A := T.filter fun x => F.project x ∈ R
  obtain ⟨a,ha,har⟩ := hm
  have haA : a ∈ A := mem_filter.mpr ⟨hkt ha,by rw [F.project_self (hkb ha)]; exact har⟩
  have hna : ¬ T ⊆ A := by
    intro h
    apply hn
    intro b hb
    have hbr := (mem_filter.mp (h (hkt hb))).2
    rwa [F.project_self (hkb hb)] at hbr
  obtain ⟨p,hp,hpa,q,hq,hqa,he⟩ := ht.2 A ⟨a,hkt ha,haA⟩ hna
  have hpr : F.project p ∉ R := fun h => hpa (mem_filter.mpr ⟨hp,h⟩)
  have hqr : F.project q ∈ R := (mem_filter.mp hqa).2
  have hne : F.project p ≠ F.project q := fun h => hpr (h.symm ▸ hqr)
  refine ⟨_,hk p hp,hpr,_,hk q hq,hqr,?_⟩
  rw [← F.crossing (htu hp) (htu hq) he hne, ← F.crossing (htu hq) (htu hp) he.symm hne.symm]
  exact he

theorem central_linked (F : Family G S U D) : Linked G (central S D) :=
  F.linked_projection F.linked (Subset.refl _) F.subset (Subset.refl _)
    (fun _ h => (F.project_spec h).1)

theorem erase_linked (F : Family G S U D) (hv : v ∈ central S D) :
    Linked G ((central S D).erase v) := by
  have hvs := central_sub _ _ hv
  refine F.linked_projection (F.connected v hvs) (F.inside v hvs) ?_ (erase_subset _ _) ?_
  · intro x hx
    exact central_mem (mem_erase.mp hx).2 hvs (mem_erase.mp hx).1
  · intro x hx
    exact mem_erase.mpr ⟨F.project_ne hvs hx,(F.project_spec (F.inside v hvs hx)).1⟩

end Family

/-! ## The deletions -/

/-- `H S U` says that `U` is the distinguished component of `S`. -/
structure Heavy (G : SimpleGraph ι) (H : Finset ι → Finset ι → Prop) : Prop where
  sub : ∀ {S U}, H S U → U ⊆ S
  linked : ∀ {S U}, H S U → Linked G U
  closed : ∀ {S U x y}, H S U → x ∈ U → y ∈ S → G.Adj x y → y ∈ U
  mono : ∀ {S T U V}, H S U → H T V → U ⊆ T → U ⊆ V

variable {H : Finset ι → Finset ι → Prop}

structure Data (H : Finset ι → Finset ι → Prop) (S U : Finset ι) (D : ι → Finset ι) : Prop where
  root : H S U
  after : ∀ v ∈ S, H (S.erase v) (D v)

theorem Data.family (hH : Heavy G H) (h : Data H S U D) : Family G S U D where
  sub := hH.sub h.root
  linked := hH.linked h.root
  inside v hv := hH.mono (h.after v hv) h.root ((hH.sub (h.after v hv)).trans (erase_subset _ _))
  deleted v hv hm := (mem_erase.mp (hH.sub (h.after v hv) hm)).1 rfl
  connected v hv := hH.linked (h.after v hv)
  closed v hv y hy x hx hne he := hH.closed (h.after v hv) hy (mem_erase.mpr ⟨hne,hx⟩) he
  outside v hv hn := hH.mono h.root (h.after v hv) (subset_erase.mpr ⟨hH.sub h.root,hn⟩)
  nested v hv w hw hn := hH.mono (h.after v hv) (h.after w hw)
    (subset_erase.mpr ⟨(hH.sub (h.after v hv)).trans (erase_subset _ _),hn⟩)

theorem Data.nesting (hH : Heavy G H) {D' : ι → Finset ι} (h : Data H S U D) (h' : Data H T V D')
    (ht : T ⊆ S) : central T D' ⊆ central S D := by
  intro x hx
  refine mem_filter.mpr ⟨ht (central_sub _ _ hx),?_⟩
  intro v hv hne
  by_cases hvt : v ∈ T
  · exact hH.mono (h'.after v hvt) (h.after v hv)
      ((hH.sub (h'.after v hvt)).trans (erase_subset_erase v ht)) (central_mem hx hvt hne)
  · exact hH.mono h'.root (h.after v hv)
      ((hH.sub h'.root).trans (subset_erase.mpr ⟨ht,hvt⟩)) ((h'.family hH).subset hx)

/-- A distinguished component survives every choice of `m` deletions. -/
def Persists (H : Finset ι → Finset ι → Prop) (S : Finset ι) (m : ℕ) : Prop :=
  ∀ T ⊆ S, S.card ≤ T.card + m → ∃ U, H T U

theorem Persists.data {m : ℕ} (h : Persists H S (m+1)) : ∃ U D, Data H S U D := by
  obtain ⟨U,hU⟩ := h S (Subset.refl _) (by omega)
  have ha : ∀ v ∈ S, ∃ V, H (S.erase v) V := fun v hv =>
    h _ (erase_subset v S) (by rw [card_erase_of_mem hv]; omega)
  choose! D hD using ha
  exact ⟨U,D,hU,hD⟩

theorem Persists.erase {m : ℕ} (h : Persists H S (m+1)) (hv : v ∈ S) : Persists H (S.erase v) m :=
  fun T hT hc => h T (hT.trans (erase_subset _ _)) (by rw [card_erase_of_mem hv] at hc; omega)

/-- One deletion of a vertex of the block. -/
theorem lift (hH : Heavy G H) (h : Data H S U D) {D' : ι → Finset ι} (hv : v ∈ central S D)
    (h' : Data H (S.erase v) V D') :
    twice G (central (S.erase v) D') + 2*(nbs G (central S D) v).card + 2*(central S D).card ≤
      twice G (central S D) + 2*(central (S.erase v) D').card + 2 ∧
    (central (S.erase v) D').card + 1 ≤ (central S D).card ∧ 2 ≤ (central (S.erase v) D').card := by
  have hsub : central (S.erase v) D' ⊆ (central S D).erase v :=
    subset_erase.mpr ⟨h.nesting hH h' (erase_subset v S),
      fun hm => notMem_erase v S (central_sub _ _ hm)⟩
  have h1 := ((h.family hH).erase_linked hv).cycle_mono hsub (h'.family hH).nonempty
  have h2 := twice_erase (G := G) hv
  have h3 := card_le_card hsub
  have h4 := card_erase_add_one hv
  exact ⟨by omega,by omega,(h'.family hH).two_le⟩

/-- When the block is an edge or a cycle, at most three deletions remain. -/
theorem terminal (hH : Heavy G H) (h : Data H S U D)
    (hlow : ∀ x ∈ central S D, (nbs G (central S D) x).card ≤ 2) : ¬ Persists H S 3 := by
  intro hp
  obtain ⟨v,hv⟩ := (h.family hH).nonempty
  have hp1 : Persists H (S.erase v) 2 := hp.erase (central_sub _ _ hv)
  obtain ⟨V,D',h'⟩ := hp1.data
  obtain ⟨a1,a2,a3⟩ := lift hH h hv h'
  have h3 : twice G (central S D) ≤ 2*(central S D).card := by
    unfold twice
    rw [mul_comm, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ hlow
  have F := h'.family hH
  -- the next block has fewer edges than vertices
  have h4 : (central (S.erase v) D').card = 2 := by
    by_contra hne
    have h5 : ∀ x ∈ central (S.erase v) D', 2 ≤ (nbs G (central (S.erase v) D') x).card :=
      fun x hx => min_two F.central_linked (by omega) (fun y hy => F.erase_linked hy) hx
    have h6 : 2*(central (S.erase v) D').card ≤ twice G (central (S.erase v) D') := by
      unfold twice
      rw [mul_comm, ← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ h5
    have h7 : 1 ≤ (nbs G (central S D) v).card := card_pos.mpr
      ((h.family hH).central_linked.has_neighbor (h.family hH).two_le hv)
    have h8 : 3 ≤ (central S D).card := by omega
    have := min_two (h.family hH).central_linked h8 (fun y hy => (h.family hH).erase_linked hy) hv
    omega
  obtain ⟨w,hw⟩ := F.nonempty
  obtain ⟨W,D'',h''⟩ := (hp1.erase (central_sub _ _ hw)).data
  have := (lift hH h' hw h'').2
  omega

theorem chain (hH : Heavy G H) (m : ℕ) : ∀ {S U D}, Data H S U D → Persists H S (m+1) →
    20*m ≤ 2*twice G (central S D) + 80 ∧
    20*m + 4*(central S D).card ≤ 3*twice G (central S D) + 80 ∧
    20*m + 10*(central S D).card ≤ 5*twice G (central S D) + 80 := by
  induction m with
  | zero =>
    intro S U D h _
    have := (h.family hH).central_linked.tree_bound
    omega
  | succ m ih =>
    intro S U D h hp
    have h1 := (h.family hH).central_linked.tree_bound
    by_cases hlow : ∀ x ∈ central S D, (nbs G (central S D) x).card ≤ 2
    · have h2 : m ≤ 1 := by
        by_contra! hx
        exact terminal hH h hlow fun T hT hc => hp T hT (by omega)
      have := (h.family hH).two_le
      omega
    push Not at hlow
    obtain ⟨a,ha,ha3⟩ := hlow
    obtain ⟨v,hv,hmax⟩ := exists_max_image (central S D) (fun x => (nbs G (central S D) x).card) ⟨a,ha⟩
    have h3 := hmax a ha
    have h4 : twice G (central S D) ≤ (central S D).card * (nbs G (central S D) v).card := by
      unfold twice
      rw [← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ hmax
    have hp1 := hp.erase (central_sub _ _ hv)
    obtain ⟨V,D',h'⟩ := hp1.data
    obtain ⟨a1,a2,a3⟩ := lift hH h hv h'
    obtain ⟨b1,b2,b3⟩ := ih h' hp1
    generalize (nbs G (central S D) v).card = r at *
    generalize (central S D).card = b at *
    generalize twice G (central S D) = t at *
    by_cases c1 : r ≤ 3
    · have : t ≤ b*3 := h4.trans (Nat.mul_le_mul_left _ c1)
      omega
    by_cases c2 : r ≤ 4
    · have : t ≤ b*4 := h4.trans (Nat.mul_le_mul_left _ c2)
      omega
    omega

/-- Some set that omits at most `e/5+6` vertices has no distinguished component. -/
theorem fragment (hH : Heavy G H) :
    ∃ Y : Finset ι, (∀ U, ¬ H Y U) ∧ 10*Fintype.card ι ≤ 10*Y.card + twice G univ + 60 := by
  by_contra! hx
  have hp : Persists H univ (twice G univ/10 + 5 + 1) := by
    intro T _ hc
    by_contra! hn
    have := hx T hn
    rw [card_univ] at hc
    omega
  obtain ⟨U,D,h⟩ := hp.data
  have h1 := (chain hH _ h hp).1
  have h2 := twice_mono (G := G) (subset_univ (central univ D))
  omega

#print axioms fragment

end ContactProofs.PaperA.Frag
