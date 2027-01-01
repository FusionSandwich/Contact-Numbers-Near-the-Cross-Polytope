/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Trees
import ContactProofs.PaperA.PruningChain
import ContactProofs.PaperA.SmallInterior

/-! # The terminal spherical set along the actual deletion chain -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d w m : ℕ} {X : Finset (E d)} {c : E d}

/-- A common sphere at level two cannot contain any further point of X. -/
theorem Pruned.terminal_sphere (T : Pruned X w 2) (hd : d = 6 ∨ d = 7)
    (hn : X.card = 2*d+3) (hX : Separated X) (he : ThreeSparse X) :
    ∃ c, sphereSlice X c ⊆ T.S ∧ (sphereSlice X c).card = d+3 ∧
      (criticalParts (N (sphereSlice X c))).card = 3 := by
  obtain ⟨Y,hy,hs,h⟩ := T.stop
  obtain ⟨c,hc⟩ := extract_center hX (hy.trans T.sub) (by omega) h
  have hsize := card_le_card hc
  have hz : (sphereSlice X c).card = d+3 := by
    by_contra! hh
    exact no_three_core (by omega) hn hX he
      (small_interior (c := c) hd hn hX he.1 (by omega))
  have hfull := eq_of_subset_of_card_le hc (by omega)
  refine ⟨c,by rw [← hfull]; exact hy,hz,?_⟩
  have hh := ((slice_sphere X c).critical_bounds (separated_subset hX (slice_subset X c))).1
  have hq := sphere_budget_simple hX c
  try dsimp only at hq
  rw [show X.card-(sphereSlice X c).card = d by omega] at hq
  exact three_end_count hd (by omega) (hq.trans he.1)

theorem Pruned.stage (P : Pruned X w m) (hm : 2 ≤ m)
    (hs : sphereSlice X c ⊆ P.S) (hz : (sphereSlice X c).card = d+3)
    (hc : (criticalParts (N (sphereSlice X c))).card = 3) :
    TreeStage (sphereSlice X c) P.S P.U P.D c ∧ (P.S \ sphereSlice X c).card = m := by
  have ho : (P.S \ sphereSlice X c).card = m := by
    rw [card_sdiff_of_subset hs,hz,P.size]
    omega
  refine ⟨⟨P.del,hs,slice_sphere X c,?_,hc,by omega⟩,ho⟩
  intro x hx he
  exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨P.sub (mem_sdiff.mp hx).1,he⟩)

/-- The initial component and the four last persistent levels are
kept together to allow use of the original edge budget. -/
structure FinalStage {d : ℕ} (X : Finset (E d)) where
  dim : d = 6 ∨ d = 7
  size : X.card = 2*d+3
  sep : Separated X
  sparse : ThreeSparse X
  deep : Deep X 1
  w : ℕ
  A : Pruned X w d
  P : Pruned X w 5
  Q : Pruned X w 4
  R : Pruned X w 3
  T : Pruned X w 2
  initial : A.S = X
  width : A.U.card+w = X.card
  earlier : A.Next P ∨ ∃ L : Pruned X w 6, A.Next L ∧ L.Next P
  pq : P.Next Q
  qr : Q.Next R
  rt : R.Next T
  c : E d
  sub : sphereSlice X c ⊆ T.S
  section_size : (sphereSlice X c).card = d+3
  count : (criticalParts (N (sphereSlice X c))).card = 3

theorem final_stage (hd : d = 6 ∨ d = 7) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : ThreeSparse X) : Nonempty (FinalStage X) := by
  have hp := small_deep hd hn hX he
  obtain ⟨w,P,Q,R,T,hpq,hqr,hrt,A,hA,hw,ha⟩ := Pruned.last_four hd hn hX he.1 hp
  obtain ⟨c,hc,hz,hk⟩ := T.terminal_sphere hd hn hX he
  exact ⟨⟨hd,hn,hX,he,hp,w,A,P,Q,R,T,hA,hw,ha,hpq,hqr,hrt,c,hc,hz,hk⟩⟩

#print axioms Pruned.terminal_sphere
#print axioms final_stage

end ContactProofs.PaperA
