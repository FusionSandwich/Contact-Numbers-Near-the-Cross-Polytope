/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.CriticalTest
import ContactProofs.Next.RankTest

/-! # NEXT §2. Soundness of the hereditary integer tests -/

open Finset Classical
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {n d : ℕ} {p : Fin n → E d} {V Y P Q : Vertices n} {o : E d}

private theorem trigger_radius (h : Layout p) (b : Balanced (P.image p) o) {x : Fin n}
    (ht : Test.triggered (paint p) V P x) : dist (p x) o ^ 2 = 1 := by
  obtain ⟨a,_,c,_,hac,hxa,hxc,hp⟩ := ht
  have ha := (painted_two p a c).mp hac
  have hs : OnSphere (P.image p) ((1/2 : ℝ) • (p a + p c)) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have he := mid_identity (p a) (p c) (p i)
    rw [dist_comm (p i) (p a),dist_comm (p i) (p c),h.touch.mp (hp i hi).1,
      h.touch.mp (hp i hi).2,ha] at he
    linarith
  rw [b.center hs]
  have he := mid_identity (p a) (p c) (p x)
  rw [(painted_two p x a).mp hxa,h.touch.mp hxc,ha] at he
  linarith

private theorem diameter_total (h : Layout p) (b : Balanced (P.image p) o)
    (hn : P.card = 2) {i j x : Fin n} (hi : i ∈ P) (hj : j ∈ P)
    (hne : j ≠ i) (hx : dist (p x) o ^ 2 = 1) :
    dist (p x) (p i) ^ 2 + dist (p x) (p j) ^ 2 = 3 := by
  have hi' := h.mem.mpr hi
  have hj' := h.mem.mpr hj
  have he := b.two hi' hj' (h.inj.ne hne.symm) ((h.size _).trans hn)
  have ho := (diameter_bound (b.sphere _ hi') (b.sphere _ hj')).2 he
  have hm := mid_identity (p i) (p j) (p x)
  rw [← ho,hx,he] at hm
  linarith

private theorem critical_test (h : Layout p) (V : Vertices n)
    (hl : Linked (P.image p)) (b : Balanced (P.image p) o) :
    Test.criticalSide (paint p) V P := by
  constructor
  · intro i hi j hj hne
    constructor
    · intro hn
      exact (painted_two p i j).mpr (b.two (h.mem.mpr hi) (h.mem.mpr hj) (h.inj.ne hne)
        ((h.size _).trans hn))
    · intro hn
      have he := b.inside hl (h.separated P) (h.mem.mpr hi) (h.mem.mpr hj)
        (h.inj.ne hne) (by rwa [h.size])
      exact ⟨fun e => he.ne ((painted_two p i j).mp e),
        fun e => he.not_ge ((painted_three p i j).mp e).le⟩
  intro x _ hx ht i hi hm
  have hr := trigger_radius h b ht
  constructor
  · intro hu
    constructor
    · intro hn
      obtain ⟨j,hj⟩ := card_pos.mp
        (show 0 < (P.erase i).card by rw [card_erase_of_mem hi,hn]; decide)
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      have he := diameter_total h b hn hi hj hne hr
      have he' := h.touch.mp (show Test.touch (paint p) x j from
        ⟨fun e => hx (e.symm ▸ hj),hu _ hj hne⟩)
      rw [he'] at he
      exact (painted_two p x i).mpr (by linarith)
    · intro hn
      apply (painted_three p x i).mpr
      refine b.single hl (h.separated P) (by rwa [h.size]) hr (h.mem.mpr hi) ?_
      intro y hy hne
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact h.touch.mp ⟨fun e => hx (e.symm ▸ hj),hu _ hj (fun e => hne (congrArg p e))⟩
  · rintro hn ⟨j,hj,hne,he⟩
    have ht' := diameter_total h b hn hi hj hne hr
    exact painted_short hm (by nlinarith [(painted p x j).mp he])

private theorem heavy_test (h : Layout p) (hh : Supercritical (N (P.image p)) univ) :
    Test.heavySide (paint p) P := by
  intro hn
  obtain ⟨x,hx,y,hy,he⟩ := super_pair (h.separated P) ((h.size _).trans hn) hh
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact ⟨i,hi,j,hj,(painted_three _ _ _).mpr he⟩

private theorem cross_iff :
    (∃ i ∈ P, Test.hits (paint p) i Q) ↔ Crosses (P.image p) (Q.image p) := by
  constructor
  · rintro ⟨i,hi,he⟩
    exact ⟨_,mem_image_of_mem _ hi,(hit_iff p Q i).mp he⟩
  · rintro ⟨x,hx,he⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨_,hi,(hit_iff p Q i).mpr he⟩

private theorem pair_test (h : Layout p) (hk : KernelOption (V.image p) (Y.image p)) :
    Test.pair (paint p) V Y := by
  obtain ⟨_,_,_,_,_,hopt⟩ := hk
  obtain ⟨A,B,ho⟩ := (hopt _ .refl).2
  obtain ⟨P,hp,rfl⟩ := pull_set p ho.left
  obtain ⟨Q,hq,rfl⟩ := pull_set p ho.right
  refine ⟨P,Q,hp,hq,disjoint_left.mpr (fun _ ha hb => disjoint_left.mp ho.disj
      (h.mem.mpr ha) (h.mem.mpr hb)),
    by rw [← h.size P]; exact ho.sizeLeft,by rw [← h.size Q]; exact ho.sizeRight,
    h.connected ho.connectedLeft,h.connected ho.connectedRight,?_,?_⟩
  · intro x hx ha hb
    rw [hit_iff,hit_iff]
    exact ho.same _ (h.mem.mpr hx) (fun e => ha (h.mem.mp e)) (fun e => hb (h.mem.mp e))
  · split
    next hc =>
      obtain ⟨_,ha,hb⟩ := ho.spectral.resolve_right (fun e => e.1 (cross_iff.mp hc))
      exact ⟨heavy_test h ha,heavy_test h hb⟩
    next hc =>
      obtain ⟨_,_,_,o,ha,hb⟩ := ho.spectral.resolve_left (fun e => hc (cross_iff.mpr e.1))
      exact ⟨critical_test h V ho.connectedLeft ha,critical_test h V ho.connectedRight hb⟩

theorem Layout.supportAt (h : Layout p) (V : Vertices n) : Test.supportAt (paint p) V d := by
  intro Y hy
  have hs := h.separated V
  have hy' := image_mono (f := p) hy
  constructor
  · intro hn
    rcases support hs hy' (by rw [h.size,hn]) with ⟨S,hS,hl,_,hh⟩ | hk
    · obtain ⟨P,hp,rfl⟩ := pull_set p hS.sub
      refine Or.inl ⟨P,hp,by rwa [h.size] at hl,h.connected hS.linked,?_⟩
      intro x hx hn'
      exact (hit_iff p P x).mpr (hh _ (h.mem.mpr hx) (fun e => hn' (h.mem.mp e)))
    · exact Or.inr (pair_test h hk)
  · intro hn
    exact pair_test h (support_plus hs hy' (by rw [h.size,hn]))

/-- One implication for every dimension, every order and all deletions. -/
theorem Layout.passes (h : Layout p) : Passes d ⟨univ,paint p⟩ := by
  refine ⟨⟨?_,?_⟩, fun V _ => ⟨h.common V,h.supportAt V,h.rankAt V⟩⟩
  · intro i _
    simp [paint]
  · intro i _ j _
    change paint p i j = paint p j i
    unfold paint
    rw [dist_comm (p i) (p j)]

#print axioms Layout.passes

end ContactProofs.Next
