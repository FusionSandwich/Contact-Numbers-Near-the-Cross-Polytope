/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Rows
import ContactProofs.PaperA.SphereBalance

/-! # Next values §2, components of a signed support -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {d : ℕ} {X Y S P Q : Finset (E d)} {f : E d → ℝ} {c : ℝ} {x y : E d}

/-- Adjacency to a set in the noncontact graph. -/
def Hits (x : E d) (P : Finset (E d)) : Prop := ∃ y ∈ P, 1 < dist x y

def Crosses (P Q : Finset (E d)) : Prop := ∃ x ∈ P, Hits x Q

theorem Crosses.symm (h : Crosses P Q) : Crosses Q P := by
  obtain ⟨a,ha,b,hb,he⟩ := h
  exact ⟨b,hb,a,ha,by rwa [dist_comm]⟩

def Part (S P : Finset (E d)) : Prop :=
  ∃ C ∈ components (N S), P = partPoints C

theorem Part.sub (h : Part S P) : P ⊆ S := by
  obtain ⟨C,_,rfl⟩ := h
  exact partPoints_subset C

theorem Part.linked (h : Part S P) : Linked P := by
  obtain ⟨C,hc,rfl⟩ := h
  exact component_linked hc

theorem Part.closed (h : Part S P) (hx : x ∈ P) (hy : y ∈ S) (he : 1 < dist x y) :
    y ∈ P := by
  obtain ⟨C,hc,rfl⟩ := h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  let j : S := ⟨y,hy⟩
  exact (mem_partPoints j).mpr ((edge_mem_iff hc ((N_pos_iff S i j).mpr he)).mp hi)

theorem part_at (hx : x ∈ S) : ∃ P, Part S P ∧ x ∈ P := by
  let i : S := ⟨x,hx⟩
  exact ⟨_, ⟨_, piece_mem (N S) i, rfl⟩, (mem_partPoints i).mpr (self_mem_piece _ _)⟩

def positives (X : Finset (E d)) (f : E d → ℝ) := X.filter (fun x => 0 < f x)

theorem positives_sub (h : Dependence X Y f c) : positives X f ⊆ Y :=
  fun x hx => h.lives x (mem_filter.mp hx).1 (mem_filter.mp hx).2.ne'

theorem off_sign (hx : x ∈ X) (hn : x ∉ positives X f) : f x ≤ 0 :=
  le_of_not_gt fun h => hn (mem_filter.mpr ⟨hx,h⟩)

theorem off_sign_neg (hx : x ∈ X) (hn : x ∉ positives X (-f)) : 0 ≤ f x :=
  neg_nonpos.mp (off_sign hx hn)

theorem sign_disjoint (X : Finset (E d)) (f : E d → ℝ) :
    Disjoint (positives X f) (positives X (-f)) := by
  refine disjoint_left.mpr fun a ha hb => ?_
  have h : 0 < -f a := (mem_filter.mp hb).2
  exact (neg_pos.mp h).not_ge (mem_filter.mp ha).2.le

/-- A nonempty connected part of the positive support. -/
structure Side (X : Finset (E d)) (f : E d → ℝ) (P : Finset (E d)) : Prop where
  part : Part (positives X f) P

namespace Side

variable (s : Side X f P)
include s

theorem sub : P ⊆ X := s.part.sub.trans (filter_subset _ _)

theorem pos (hx : x ∈ P) : 0 < f x := (mem_filter.mp (s.part.sub hx)).2

theorem nonempty : P.Nonempty := s.part.linked.1

theorem term (hs : Separated X) (hx : x ∈ P) (hy : y ∈ X \ P) :
    0 ≤ (1 - dist x y ^ 2) * f y := by
  obtain ⟨hy,hn⟩ := mem_sdiff.mp hy
  have hd := hs (s.sub hx) hy (fun he => hn (he ▸ hx))
  rcases hd.eq_or_lt with h | h
  · rw [← h, one_pow, sub_self, zero_mul]
  · have hf : f y ≤ 0 := off_sign hy fun hm => hn (s.part.closed hx hm h)
    exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hf

/-- Discarding every other sign component can only lower these rows. -/
theorem row_le (hs : Separated X) (hx : x ∈ P) : row P f x ≤ row X f x := by
  have h := sum_sdiff s.sub (f := fun y => (1 - dist x y ^ 2) * f y)
  unfold row
  rw [← h]
  exact le_add_of_nonneg_left (sum_nonneg fun _ hy => s.term hs hx hy)

theorem row_lt (hs : Separated X) (hx : x ∈ P) (he : Hits x (positives X (-f))) :
    row P f x < row X f x := by
  obtain ⟨y,hy,hd⟩ := he
  have hn : f y < 0 := neg_pos.mp (mem_filter.mp hy).2
  have hy' : y ∈ X \ P :=
    mem_sdiff.mpr ⟨(mem_filter.mp hy).1, fun hm => hn.not_ge (s.pos hm).le⟩
  have h := sum_sdiff s.sub (f := fun y => (1 - dist x y ^ 2) * f y)
  unfold row
  rw [← h]
  exact lt_add_of_pos_left _ (sum_pos' (fun _ hz => s.term hs hx hz)
    ⟨y, hy', mul_pos_of_neg_of_neg (by nlinarith) hn⟩)

theorem two (hs : Separated X) (hr : ∀ x ∈ X, row X f x ≤ 0) : 2 ≤ P.card := by
  obtain ⟨a,ha⟩ := s.nonempty
  by_contra! hn
  have h := (s.row_le hs ha).trans (hr _ (s.sub ha))
  unfold row at h
  rw [sum_eq_single_of_mem a ha, dist_self] at h
  · linarith [s.pos ha]
  · intro b hb hne
    exact (hne (card_le_one.mp (by omega : P.card ≤ 1) b hb a ha)).elim

theorem energy_nonpos (hs : Separated X) (hr : ∀ x ∈ X, row X f x ≤ 0) :
    energy (N P) (fun i : P => f i.val) ≤ 0 := by
  rw [energy, dotProduct]
  refine sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (s.pos i.property).le ?_
  rw [← row_matrix]
  exact (s.row_le hs i.property).trans (hr _ (s.sub i.property))

theorem heavy (hs : Separated X) (hr : ∀ x ∈ X, row X f x ≤ 0)
    (hx : x ∈ P) (hn : row P f x < 0) : Supercritical (N P) univ := by
  refine ⟨fun i : P => f i.val, fun i hi => (hi (mem_univ i)).elim, ?_⟩
  rw [energy, dotProduct]
  apply sum_neg'
  · intro i _
    apply mul_nonpos_of_nonneg_of_nonpos (s.pos i.property).le
    rw [← row_matrix]
    exact (s.row_le hs i.property).trans (hr _ (s.sub i.property))
  · let i : P := ⟨x,hx⟩
    refine ⟨i, mem_univ _, mul_neg_of_pos_of_neg (s.pos hx) ?_⟩
    rw [← row_matrix]
    exact hn

/-- A strict row makes the whole sign connected. The other components
would have to be subcritical by Paper A's spectrum lemma. -/
theorem whole (hs : Separated X) (hr : ∀ x ∈ X, row X f x ≤ 0)
    (hh : Supercritical (N P) univ) : positives X f = P := by
  let S := positives X f
  have hS : Separated S := fun _ ha _ hb hne =>
    hs (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne
  obtain ⟨C,hC,hP⟩ := s.part
  have hbig : Supercritical (N S) C := by
    obtain ⟨u,_,hu⟩ := hh
    refine ⟨fun i : S => atPoint u i.val, ?_, ?_⟩
    · intro i hi
      have hn : i.val ∉ P := fun h => hi ((mem_partPoints i).mp (hP ▸ h))
      exact dite_eq_right hn
    · rwa [extend_energy s.part.sub]
  apply Subset.antisymm _ s.part.sub
  intro a ha
  let i : S := ⟨a,ha⟩
  let D := piece (N S) i
  have hD : D ∈ components (N S) := piece_mem _ _
  have hi : i ∈ D := self_mem_piece _ _
  have he : D = C := by
    by_contra hne
    have hlight := (supercritical_case S hS hC hbig).1 D hD hne
    let Q := partPoints D
    have sq : Side X f Q := ⟨⟨D,hD,rfl⟩⟩
    let u : Q → ℝ := fun j => f j.val
    let v : S → ℝ := fun j => atPoint u j.val
    have hv : Supported D v := by
      intro j hj
      have hn : j.val ∉ Q := fun h => hj ((mem_partPoints j).mp h)
      exact dite_eq_right hn
    have hn : v ≠ 0 := by
      intro hz
      let b : Q := ⟨i.val, (mem_partPoints i).mpr hi⟩
      have he : atPoint u b.val = 0 := congrFun hz i
      rw [atPoint_val] at he
      exact (sq.pos b.property).ne' he
    have hp := hlight v hv hn
    change 0 < energy (N S) (fun j : S => atPoint u j.val) at hp
    rw [extend_energy (partPoints_subset D)] at hp
    exact hp.not_ge (sq.energy_nonpos hs hr)
  rw [hP]
  exact (mem_partPoints i).mpr (he ▸ hi)

end Side

/-- An edge between signs gives a strictly negative row in one component. -/
theorem coupled_side (hs : Separated X) (hr : ∀ x ∈ X, row X f x = 0)
    (he : Crosses (positives X f) (positives X (-f))) :
    Side X f (positives X f) ∧ Supercritical (N (positives X f)) univ := by
  obtain ⟨x,hx,he⟩ := he
  obtain ⟨P,hp,hm⟩ := part_at hx
  have s : Side X f P := ⟨hp⟩
  have hr' : ∀ x ∈ X, row X f x ≤ 0 := fun a ha => (hr a ha).le
  have hh := s.heavy hs hr' hm ((s.row_lt hs hm he).trans_eq (hr x (s.sub hm)))
  exact (s.whole hs hr' hh).symm ▸ (show Side X f P ∧ Supercritical (N P) univ from ⟨s,hh⟩)

#print axioms Side.whole
#print axioms coupled_side

end ContactProofs.Next
