/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Tests
import ContactProofs.Next.GraphSupport
import ContactProofs.Next.Prereq.GraphDegrees
import ContactProofs.Values.Heavy

/-! # Labelling a separated set and its induced subgraphs -/

open Finset Classical
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {n d : ℕ} {p : Fin n → E d} {V P Y : Vertices n} {i j : Fin n}

structure Layout (p : Fin n → E d) : Prop where
  inj : Function.Injective p
  sep : ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)

def paint (p : Fin n → E d) : Colours n := fun i j =>
  if 1 < dist (p i) (p j) then
    if dist (p i) (p j) ^ 2 < 2 then 1
    else if dist (p i) (p j) ^ 2 = 2 then 2 else 3
  else 0

theorem painted (p : Fin n → E d) (i j : Fin n) :
    paint p i j ≠ 0 ↔ 1 < dist (p i) (p j) := by
  unfold paint
  split_ifs <;> simp_all

theorem painted_two (p : Fin n → E d) (i j : Fin n) :
    paint p i j = 2 ↔ dist (p i) (p j) ^ 2 = 2 := by
  have hd := dist_nonneg (x := p i) (y := p j)
  unfold paint
  split_ifs <;> norm_num <;> first | assumption | linarith | (intro h; contradiction) |
    (apply lt_of_le_of_ne (le_of_not_gt ‹_›) (Ne.symm ‹_›)) | (apply le_of_not_gt; assumption) | nlinarith

theorem painted_three (p : Fin n → E d) (i j : Fin n) :
    paint p i j = 3 ↔ 2 < dist (p i) (p j) ^ 2 := by
  have hd := dist_nonneg (x := p i) (y := p j)
  unfold paint
  split_ifs <;> norm_num <;> first | assumption | linarith | (intro h; contradiction) |
    (apply lt_of_le_of_ne (le_of_not_gt ‹_›) (Ne.symm ‹_›)) | (apply le_of_not_gt; assumption) | nlinarith

theorem painted_short (hm : paint p i j ≠ 0) (hl : dist (p i) (p j) ^ 2 < 2) :
    paint p i j = 1 := by
  rw [paint,if_pos ((painted p i j).mp hm),if_pos hl]

theorem Layout.touch (h : Layout p) :
    Test.touch (paint p) i j ↔ dist (p i) (p j) = 1 := by
  constructor
  · rintro ⟨hne,he⟩
    exact le_antisymm (le_of_not_gt fun ht => (painted p i j).mpr ht he) (h.sep _ _ hne)
  · intro he
    refine ⟨fun hij => by subst j; simp at he, ?_⟩
    simp [paint,he]

theorem Layout.separated (h : Layout p) (V : Vertices n) : Separated (V.image p) := by
  intro x hx y hy hne
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  obtain ⟨j,_,rfl⟩ := mem_image.mp hy
  exact h.sep _ _ (fun e => hne (congrArg p e))

theorem Layout.mem (h : Layout p) : p i ∈ V.image p ↔ i ∈ V := by
    constructor
    · intro hi
      obtain ⟨k,hk,he⟩ := mem_image.mp hi
      exact h.inj he ▸ hk
    · exact fun hi => mem_image_of_mem _ hi

theorem Layout.size (h : Layout p) (V : Vertices n) :
    (V.image p).card = V.card := card_image_of_injective _ h.inj

theorem pull_set (p : Fin n → E d) {S : Finset (E d)} (hs : S ⊆ Y.image p) :
    ∃ A : Vertices n, A ⊆ Y ∧ S = A.image p := by
  refine ⟨Y.filter (fun i => p i ∈ S),filter_subset _ _,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hs hx)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hx⟩,rfl⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp hi).2

theorem hit_iff (p : Fin n → E d) (P : Vertices n) (i : Fin n) :
    Test.hits (paint p) i P ↔ Hits (p i) (P.image p) := by
  constructor
  · rintro ⟨j,hj,he⟩
    exact ⟨_,mem_image_of_mem _ hj,(painted p i j).mp he⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    exact ⟨j,hj,(painted p i j).mpr he⟩

theorem Layout.connected (h : Layout p) (hl : Linked (P.image p)) :
    Test.connected (paint p) P := by
  rintro T ⟨j,hj,hjt⟩ hn
  have hn' : ¬ P.image p ⊆ T.image p := fun hs =>
    hn (fun _ hi => h.mem.mp (hs (mem_image_of_mem _ hi)))
  obtain ⟨x,hx,hxt,y,hy,hyt,he⟩ := hl.2 (T.image p)
    ⟨p j,mem_image_of_mem _ hj,mem_image_of_mem _ hjt⟩ hn'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact ⟨a,ha,fun ht => hxt (mem_image_of_mem _ ht),b,hb,h.mem.mp hyt,(painted p a b).mpr he⟩

/-- NEXT §2, common contacts of a heavy pair. -/
theorem Layout.common (h : Layout p) (V : Vertices n) : Test.common (paint p) V d := by
  intro i _ j _ hc
  let S := V.filter fun x => Test.touch (paint p) i x ∧ Test.touch (paint p) j x
  change S.card ≤ d
  by_contra! hcard
  have hn : d < (S.image p).card := by rwa [h.size]
  apply ((painted_three p i j).mp hc).not_ge
  apply Values.common_bound (h.separated S) hn
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact h.touch.mp (mem_filter.mp hx).2.1
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact h.touch.mp (mem_filter.mp hx).2.2

theorem Layout.edges_eq (h : Layout p) (V : Vertices n) :
    edges (paint p) V = noncontacts (V.image p) := by
  have hv (x : Fin n) :
      (V.filter fun y => paint p x y ≠ 0).card = (neighbors (V.image p) (p x)).card := by
    rw [← h.size]
    congr 1
    ext z
    rw [neighbor_mem]
    constructor
    · intro hz
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact ⟨mem_image_of_mem _ (mem_filter.mp hy).1,(painted p x y).mp (mem_filter.mp hy).2⟩
    · rintro ⟨hz,he⟩
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hy,(painted p x y).mpr he⟩,rfl⟩
  have hh := degree_handshake (h.separated V)
  rw [sum_image h.inj.injOn] at hh
  unfold edges
  simp_rw [hv]
  rw [hh]
  omega

theorem enumerate_set {X : Finset (E d)} (hs : Separated X) (hn : X.card = n) :
    ∃ p : Fin n → E d, Layout p ∧ univ.image p = X := by
  let e : Fin n ≃ X := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hn])
  let p := fun i => (e i).val
  have hi : Function.Injective p := Subtype.val_injective.comp e.injective
  refine ⟨p,⟨hi,fun i j hne => hs (e i).property (e j).property (hi.ne hne)⟩,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (e i).property
  · intro hx
    obtain ⟨i,hi'⟩ := e.surjective ⟨x,hx⟩
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Subtype.val hi'⟩

end ContactProofs.Next
