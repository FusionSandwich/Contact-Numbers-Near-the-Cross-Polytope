/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Tree
import ContactProofs.Next.Marks
import ContactProofs.Next.Peeling

/-! # Eleven §5, ruling out the heavy terminal component -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {X S T U P : Points} {x y v u c : E 4}

theorem seven_of_pair (b : Bad X) (hx : x ∈ X) (hy : y ∈ X)
    (mx : ¬ Mark X x) (my : ¬ Mark X y) (hd : sqd x y = 2) :
    7 ≤ (sphereSlice X ((1/2 : ℝ) • (x+y))).card := by
  let A := neighbors X x ∪ neighbors X y
  let B := X \ A
  have hn : A ⊆ X := union_subset (filter_subset _ _) (filter_subset _ _)
  have he := two_of_sqd hd
  have ha : x ∈ A := mem_union_right _ (neighbor_mem.mpr ⟨hx,by rwa [dist_comm]⟩)
  have hb : y ∈ A := mem_union_left _ (neighbor_mem.mpr ⟨hy,he⟩)
  have hne : x ≠ y := by rintro rfl; norm_num at he
  have hu : A.card ≤ 6 := by
    have := card_union_le (neighbors X x) (neighbors X y)
    have hl := b.maxDeg hx
    have hr := b.maxDeg hy
    have hk := b.edges
    unfold Mark at mx my
    dsimp only [A]
    omega
  have hB : 5 ≤ B.card := by
    rw [show B = X \ A from rfl,card_sdiff_of_subset hn,b.size]
    omega
  have hsub : insert x (insert y B) ⊆ sphereSlice X ((1/2 : ℝ) • (x+y)) := by
    intro z hz
    have hz' := (show insert x (insert y B) ⊆ X from
      insert_subset hx (insert_subset hy sdiff_subset)) hz
    refine mem_filter.mpr ⟨hz',?_⟩
    unfold sqd at hd
    have ht : dist z x ^ 2 + dist z y ^ 2 = 2 := by
      simp only [mem_insert] at hz
      rcases hz with rfl | rfl | h
      · rw [dist_self]; linarith
      · rw [dist_self,dist_comm]; linarith
      · have hno := (mem_sdiff.mp h).2
        have hf (w : E 4) (hw : w ∈ A) (hs : neighbors X w ⊆ A) : dist w z = 1 := by
          rcases (b.sep (hn hw) hz' (fun eq => hno (eq ▸ hw))).eq_or_lt with e | e
          · exact e.symm
          exact (hno (hs (neighbor_mem.mpr ⟨hz',e⟩))).elim
        rw [dist_comm z x,dist_comm z y,hf x ha subset_union_left,hf y hb subset_union_right]
        norm_num
    exact diameter_sphere hd ht
  have hsize := card_le_card hsub
  have hx' : x ∉ B := fun h => (mem_sdiff.mp h).2 ha
  have hy' : y ∉ B := fun h => (mem_sdiff.mp h).2 hb
  have hxy : x ∉ insert y B := by simp [hne,hx']
  rw [card_insert_of_notMem hxy,card_insert_of_notMem hy'] at hsize
  omega

theorem erase_miss (b : Bad X) (ns : NoSeven X) (hv : v ∈ X)
    (he : noncontacts (X.erase v) = 13) (hc : 7 ≤ (sphereSlice X c).card) :
    v ∈ sphereSlice X c := by
  by_contra hn
  have hs : sphereSlice X c ⊆ sphereSlice (X.erase v) c := by
    intro z hz
    obtain ⟨hm,hd⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hn (h ▸ hz),hm⟩,hd⟩
  exact (ns _ (erase_subset v X) (by rw [card_erase_of_mem hv,b.size]) he c).not_ge
    (hc.trans (card_le_card hs))

theorem Terminal.heavy (h : Terminal X v u T) (b : Bad X) (ns : NoSeven X) :
    ∃ U, HeavyPart T U := by
  have hs : T ⊆ X.erase v := h.sub.trans (erase_subset _ _)
  by_contra hn
  have hh : ∀ C ∈ components (N T), ¬ Supercritical (N T) C :=
    fun C hc hb => hn ⟨_,C,hc,hb,rfl⟩
  obtain ⟨c,hc⟩ := extract_center (Values.sep_sub b.sep (erase_subset v X)) hs
    (by rw [h.size]; decide) hh
  exact (ns _ (erase_subset _ _) (by rw [card_erase_of_mem h.first,b.size]) h.cost c).not_ge
    (h.size.ge.trans (card_le_card hc))

theorem Terminal.marked (h : Terminal X v u T) (b : Bad X)
    (hs : P ⊆ T) (he : LongEdge P) : ∃ x ∈ P, Mark X x := by
  obtain ⟨x,hx,y,hy,hd⟩ := he
  rcases b.long_mark (h.subset (hs hx)) (h.subset (hs hy)) hd with hm | hm
  · exact ⟨x,hx,hm⟩
  · exact ⟨y,hy,hm⟩

theorem Terminal.not_four (h : Terminal X v u T) (b : Bad X) (hu : HeavyPart T U)
    (hn : U.card = 4) : False := by
  obtain ⟨P,Q,hp,hq,hd,ep,eq⟩ :=
    four_long (Values.sep_sub b.sep h.subset) h.size.ge hu hn
  obtain ⟨x,hx,mx⟩ := h.marked b (hp.trans hu.subset) ep
  obtain ⟨y,hy,my⟩ := h.marked b (hq.trans hu.subset) eq
  have he := h.unique x (hu.subset (hp hx)) y (hu.subset (hq hy)) mx my
  exact disjoint_left.mp hd hx (he.symm ▸ hy)

set_option maxHeartbeats 600000 in
/-- The unmarked pair has at least seven sites on its sphere in X.
Deleting either of the first two marks must remove a site on that
sphere. Together with the six in T this would give eight. -/
theorem Terminal.not_five (h : Terminal X v u T) (b : Bad X) (ns : NoSeven X)
    (hu : HeavyPart T U) (hn : U.card = 5) : False := by
  have hex : ∃ z ∈ U, Mark X z := by
    by_contra! hm
    exact (tree_pair b h.subset h.size h.budget hu hn (Subset.refl U) (by omega) hm).1 rfl
  obtain ⟨z,hz,mz⟩ := hex
  let G := U.erase z
  have hG : G ⊆ U := erase_subset _ _
  have hgc : G.card = 4 := by rw [show G = U.erase z from rfl,card_erase_of_mem hz,hn]
  have hnm (w : E 4) (hw : w ∈ G) : ¬ Mark X w := fun mw =>
    (mem_erase.mp hw).1 (h.unique w (hu.subset (hG hw)) z (hu.subset hz) mw mz)
  obtain ⟨_,x,hx,y,hy,hd,ho⟩ := tree_pair b h.subset h.size h.budget hu hn hG hgc.ge hnm
  let c := (1/2 : ℝ) • (x+y)
  have hs : G ⊆ X := hG.trans (hu.subset.trans h.subset)
  have h7 : 7 ≤ (sphereSlice X c).card :=
    seven_of_pair b (hs hx) (hs hy) (hnm x hx) (hnm y hy) hd
  obtain ⟨mv,mu⟩ := h.priority z (hu.subset hz) mz
  have huX : u ∈ X := mem_of_mem_erase h.second
  have he : noncontacts (X.erase u) = 13 := by
    have ha := erase_cost b.sep h.first
    have hb := erase_cost b.sep huX
    have hc := h.cost
    unfold Mark at mv mu
    omega
  have hv := erase_miss b ns h.first h.cost h7
  have hu' := erase_miss b ns huX he h7
  let A := G ∪ (T \ U)
  have ha : A ⊆ T := union_subset (hG.trans hu.subset) sdiff_subset
  have had : Disjoint G (T \ U) := disjoint_left.mpr fun _ h1 h2 => (mem_sdiff.mp h2).2 (hG h1)
  have hac : A.card = 6 := by
    rw [show A = G ∪ (T \ U) from rfl,card_union_of_disjoint had,hgc,
      card_sdiff_of_subset hu.subset,h.size,hn]
  have hsu : insert u (insert v A) ⊆ sphereSlice X c :=
    insert_subset hu' (insert_subset hv (subset_slice ho (ha.trans h.subset)))
  have nv : v ∉ A := fun hv => notMem_erase _ _ (mem_of_mem_erase (h.sub (ha hv)))
  have nu : u ∉ A := fun hu => notMem_erase _ _ (h.sub (ha hu))
  have nuv := (mem_erase.mp h.second).1
  have hh := (card_le_card hsu).trans_lt (b.no_eight c)
  have huva : u ∉ insert v A := by simp [nuv,nu]
  rw [card_insert_of_notMem huva,card_insert_of_notMem nv,hac] at hh
  omega

set_option maxHeartbeats 800000 in
/-- Eleven §4. Choose marked vertices first, then peel the two cubic vertices. -/
theorem Bad.terminal (b : Bad X) (h9 : NineBound X) : ∃ v u T, Terminal X v u T := by
  obtain ⟨v,hv,hk⟩ := b.first
  let S := X.erase v
  have hs : S ⊆ X := erase_subset _ _
  have hn : S.card = 10 := by rw [show S = X.erase v from rfl,card_erase_of_mem hv,b.size]
  have hS := Values.sep_sub b.sep hs
  have hd := fun z (hz : z ∈ S) => b.degree_ten h9 hs hn hk hz
  have first (z : E 4) (hz : z ∈ S) (hm : Mark X z) : Mark X v ∧ (neighbors S z).card = 3 := by
    have hmax := b.maxDeg (hs hz)
    have he := erase_cost b.sep hv
    have hmv : Mark X v := by
      have := b.edges
      unfold Mark at hm ⊢
      omega
    have hmiss := b.clique h9 (hs hz) hv (mem_erase.mp hz).1 hm hmv
    have hh := drop_edge hv hmiss
    unfold Mark at hm
    refine ⟨hmv,?_⟩
    change (neighbors (X.erase v) z).card = 3
    omega
  have choose : ∃ u ∈ S, (neighbors S u).card = 3 ∧
      (∀ z ∈ S, Mark X z → Mark X u) := by
    by_cases hm : ∃ z ∈ S, Mark X z
    · obtain ⟨z,hz,hm⟩ := hm
      exact ⟨z,hz,(first _ hz hm).2,fun _ _ _ => hm⟩
    have hex : ∃ z ∈ S, (neighbors S z).card = 3 := by
      by_contra! h
      have ht : ∀ z ∈ S, (neighbors S z).card ≤ 2 := by
        intro z hz
        have := h z hz
        have := hd z hz
        omega
      have hh := sum_le_sum ht
      rw [degree_handshake hS,sum_const,smul_eq_mul,hn] at hh
      change noncontacts S = 13 at hk
      omega
    obtain ⟨z,hz,he⟩ := hex
    exact ⟨z,hz,he,fun w hw hw' => (hm ⟨w,hw,hw'⟩).elim⟩
  obtain ⟨u,hu,du,hch⟩ := choose
  let U := S.erase u
  have hU : U ⊆ S := erase_subset _ _
  have hux : U ⊆ X := hU.trans hs
  have hnu : U.card = 9 := by rw [show U = S.erase u from rfl,card_erase_of_mem hu,hn]
  have hu' := erase_cost hS hu
  change noncontacts S = noncontacts U + _ at hu'
  change noncontacts S = 13 at hk
  have hu10 : noncontacts U = 10 := by omega
  have dU : ∀ z ∈ U, (neighbors U z).card ≤ 3 :=
    fun z hz => (card_le_card (neighbors_mono hU z)).trans (hd z (hU hz))
  obtain ⟨x,hx,y,hy,_,_,_,_,htn,htk⟩ :=
    peel_two (Values.sep_sub b.sep hux) hnu (b.robust hux hnu.ge) dU
  let T := (U.erase x).erase y
  have ht : T ⊆ U := (erase_subset _ _).trans (erase_subset _ _)
  have priority (z : E 4) (hz : z ∈ T) (hm : Mark X z) : Mark X v ∧ Mark X u :=
    ⟨(first z (hU (ht hz)) hm).1,hch z (hU (ht hz)) hm⟩
  change noncontacts U = noncontacts T + 6 at htk
  refine ⟨v,u,T,hv,hu,hk,ht,htn,by omega,priority,?_⟩
  intro z hz w hw mz mw
  by_contra hne
  obtain ⟨mv,mu⟩ := priority z hz mz
  have huv : u ≠ v := (mem_erase.mp hu).1
  have hzu : z ≠ u := (mem_erase.mp (ht hz)).1
  have hwu : w ≠ u := (mem_erase.mp (ht hw)).1
  have hzv : z ≠ v := (mem_erase.mp (hU (ht hz))).1
  have hwv : w ≠ v := (mem_erase.mp (hU (ht hw))).1
  apply b.no_four h9 (P := {z,w,u,v})
    (insert_subset (hux (ht hz)) (insert_subset (hux (ht hw))
      (insert_subset (hs hu) (singleton_subset_iff.mpr hv))))
    (by simp [hne,hzu,hwu,hzv,hwv,huv])
  intro a ha
  simp only [mem_insert,mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl <;> assumption

theorem Bad.contradiction (b : Bad X) (h9 : NineBound X) (ns : NoSeven X) : False := by
  obtain ⟨v,u,T,h⟩ := b.terminal h9
  obtain ⟨U,hu⟩ := h.heavy b ns
  have hh := four_in_part (Values.sep_sub b.sep h.subset) hu (Subset.refl T) h.size.ge
  have hl := hh.trans (card_le_card (show T ∩ U ⊆ U from inter_subset_right))
  have he := (noncontacts_mono hu.subset).trans_eq h.budget
  have := tree_bound hu.linked
  rcases (show U.card = 4 ∨ U.card = 5 by omega) with hn | hn
  · exact h.not_four b hu hn
  · exact h.not_five b ns hu hn

#print axioms Bad.terminal
#print axioms Bad.contradiction
end ContactProofs.Next
