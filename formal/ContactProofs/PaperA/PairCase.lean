/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairPlane
import ContactProofs.PaperA.ExceptionFrame
import ContactProofs.PaperA.ExceptionalBasis

/-! # The three-pair case of Theorem `th:contain` -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {Z O X : Finset (E d)} {c a : E d}

theorem SectionData.pair_rows (H : SectionData Z O c) (hz : Z ⊆ X) {i : Z}
    {C : Finset Z} (hi : PairAxis C i) :
    Realized X c (radial c i) ∧ Realized X c (-radial c i) := by
  obtain ⟨j,_,hj⟩ := H.opposite hi
  exact ⟨⟨i.val,hz i.property,rfl⟩,⟨j.val,hz j.property,hj⟩⟩

theorem PairFrame.tetra (F : PairFrame Z) (H : SectionData Z O c)
    (ho : O ⊆ X) (ha : a ∈ O) (he : O.image (F.word c) = TripleSign.even)
    (ht : ∀ x ∈ O, excess c x = 1/2) :
    ∀ s ∈ TripleSign.even, Realized X c
      (tetraRow (radial c F.i) (radial c F.j) (radial c F.k) (F.residual c a) s) := by
  intro s hs
  rw [← he] at hs
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  refine ⟨x,ho hx,?_⟩
  change Real.sqrt 2 • (x - c) = (1/2 : ℝ) •
    (F.residual c a + F.sumSigns c (F.word c x))
  rw [← ray_scale (H.pos _ hx),ht _ hx,F.common H ha hx,residual,sub_add_cancel]

theorem three_pair_case (H : SectionData Z O c) (hp : ∀ C ∈ criticalParts (N Z), C.card = 2)
    (hn : X.card = 2*d+2) (hz : Z ⊆ X) (ho : O ⊆ X) :
    ∃ h : d = 5, Congruent exceptional (h ▸ X : Finset (E 5)) := by
  have hd := H.dim
  have hout := H.outside
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < O.card by omega)
  obtain ⟨F,h0⟩ := PairFrame.choose_frame H hp ha
  obtain ⟨h5,he,ht,hr⟩ := F.classify H ha h0
  subst d
  refine ⟨rfl,?_⟩
  obtain ⟨p,q,hp',_,hrp,_,hq⟩ := F.last_two H ha rfl hr
  obtain ⟨hij,hik,hjk⟩ := F.orth H
  obtain ⟨hri,hrj,hrk⟩ := F.normal H ha
  have hip := remainder_orth H.sphere H.sep F.parts hp' F.a.crit F.a.mem
  have hjp := remainder_orth H.sphere H.sep F.parts hp' F.b.crit F.b.mem
  have hkp := remainder_orth H.sphere H.sep F.parts hp' F.f.crit F.f.mem
  have hu := exceptional_basis _ _ _ _ _ (H.sphere.radial_unit F.i)
    (H.sphere.radial_unit F.j) (H.sphere.radial_unit F.k) (H.sphere.radial_unit p)
    hij hik hjk hip hjp hkp hri hrj hrk hrp hr
  have hq' : Realized X c ((2/5 : ℝ) • F.residual c a - radial c p) := by
    rw [hq,add_sub_cancel_left]
    exact ⟨q.val,hz q.property,rfl⟩
  exact congruent_table (by omega) _ hu (exceptional_rows
    (H.pair_rows hz F.a) (H.pair_rows hz F.b) (H.pair_rows hz F.f)
    ⟨p.val,hz p.property,rfl⟩ hq' (F.tetra H ho ha he ht))

#print axioms three_pair_case
end ContactProofs.PaperA
