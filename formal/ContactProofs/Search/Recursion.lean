/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Graph

/-! # Deletion of a vertex of greatest degree

Graphs of level `r` with least degree four and at most `B` edges come from those of level
`r-1` with at most `B-5` edges, by reversed eliminations of vertices of degree at most three
and one new vertex of greatest degree. The only graphs not reached are four-regular with
exactly `B` edges. -/

open Classical Finset
namespace ContactProofs.Search
open PaperA
noncomputable local instance (priority := 5000) eqFin' (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {n m r : ℕ}

/-- `L` contains every graph of level `r` with at most `B` edges and least degree four, except
four-regular graphs with exactly `B` edges. -/
def Full (r B : ℕ) (L : ∀ n, SimpleGraph (Fin n) → Prop) : Prop :=
  ∀ n (G : SimpleGraph (Fin n)), Reduced r G → (∀ i, 4 ≤ dg G i) → tot G ≤ 2*B →
    L n G ∨ (tot G = 2*B ∧ ∀ i, dg G i = 4)

/-- Four vertices of degree three allow two eliminations. -/
theorem two_steps (G : SimpleGraph (Fin (n+1))) (h : 4 ≤ (univ.filter fun i => dg G i = 3).card) :
    ∃ k H, Reach G k H ∧ (∀ i, 4 ≤ dg H i) ∧ k + 2 ≤ n + 1 := by
  set A := univ.filter fun i => dg G i = 3 with hA
  have mA (i) : i ∈ A ↔ dg G i = 3 := by simp [hA]
  suffices h : ∃ u ∈ A, ∃ i, dg (elim G u) i ≤ 3 by
    obtain ⟨u,hu,i,hi⟩ := h
    obtain ⟨k,H,h1,h2,h3⟩ := finish n (elim G u)
    have := h3 ⟨i,hi⟩
    exact ⟨k,H,(Reach.refl.step u ((mA u).mp hu).le).trans h1,h2,by omega⟩
  by_cases hc : ∃ u ∈ A, ∃ w ∈ A, w ≠ u ∧ ¬ G.Adj u w
  · obtain ⟨u,hu,w,hw,hne,hn⟩ := hc
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨u,hu,i,?_⟩
    have := (dg_elim G u i).1
    simp only [hn,if_false,add_zero] at this
    rw [(mA _).mp hw] at this
    exact this
  · push Not at hc
    have nb (u) (hu : u ∈ A) : nbr G u = A.erase u := by
      symm
      refine eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨h1,h2⟩ := mem_erase.mp hw
        exact mem_nbr.mpr (hc u hu w h2 h1)
      · rw [card_erase_of_mem hu]
        have : (nbr G u).card = 3 := (mA u).mp hu
        omega
    obtain ⟨u,hu,a,ha,hne⟩ := one_lt_card.mp (show 1 < A.card by omega)
    obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hne.symm
    refine ⟨u,hu,i,?_⟩
    have h4 : A.card = 4 := by
      have h1 : (nbr G u).card = 3 := (mA u).mp hu
      rw [nb u hu,card_erase_of_mem hu] at h1
      omega
    have hs : (nbr (elim G u) i).map u.succAboveEmb ⊆
        (A.erase u).erase (u.succAbove i) := by
      intro j hj
      obtain ⟨j,hj',rfl⟩ := mem_map.mp hj
      obtain ⟨h1,h2⟩ := mem_nbr.mp hj'
      change u.succAbove j ∈ _
      refine mem_erase.mpr ⟨fun e => h1 (Fin.succAbove_right_injective e).symm,?_⟩
      rcases h2 with h2 | h2
      · have := mem_nbr.mpr h2
        rw [nb _ ha] at this
        exact mem_erase.mpr ⟨Fin.succAbove_ne u j,(mem_erase.mp this).2⟩
      · have := mem_nbr.mpr h2.2.symm
        rwa [nb u hu] at this
    have := card_le_card hs
    rw [card_map,card_erase_of_mem (mem_erase.mpr ⟨Fin.succAbove_ne u i,ha⟩),
      card_erase_of_mem hu,h4] at this
    exact this.trans (by omega)

/-- A small closed set of vertices can be removed. -/
theorem Reduced.remove {G : SimpleGraph (Fin n)} (h : Reduced r G) (hr : 6 ≤ r)
    (h4 : ∀ i, 4 ≤ dg G i) (F : Finset (Fin n)) (hF : F.card = 6) (h5 : ∀ i ∈ F, dg G i = 5)
    (hc : ∀ i ∈ F, ∀ j, G.Adj i j → j ∈ F) :
    ∃ k < n, ∃ H : SimpleGraph (Fin k), Reduced r H ∧ (∀ i, 4 ≤ dg H i) ∧ tot H + 30 ≤ tot G := by
  obtain ⟨T,hT,hG⟩ := h (by omega)
  obtain ⟨C,hC,hL,hconn⟩ := hT.component
  have hCF : Disjoint C F := by
    rw [disjoint_left]
    intro x hx hxF
    have hsub : C ⊆ F := by
      by_contra hn
      obtain ⟨q,hq,hqF⟩ := not_subset.mp hn
      obtain ⟨i,hi,j,hj,hij⟩ := hconn (univ.filter fun i : C => i.val ∈ F)
        ⟨⟨x,hx⟩,by simpa using hxF⟩ ⟨⟨q,hq⟩,by simpa using hqF⟩
      simp only [mem_filter,mem_univ,true_and] at hi hj
      exact hj (hc _ hi _ ((hG _ _).mpr ⟨fun e => hj (e ▸ hi),hij⟩))
    have h1 := hL.size
    have h2 := card_le_card hsub
    rw [Fintype.card_coe] at h1
    omega
  let e : Fin C.card ≃ C := C.equivFin.symm
  have hd (i : Fin C.card) : dg (G.comap fun i => (e i).val) i = dg G (e i).val := by
    unfold dg
    refine card_bij (fun j _ => (e j).val) (fun j hj => ?_)
      (fun _ _ _ _ h => e.injective (Subtype.ext h)) fun j hj => ?_
    · have := mem_nbr.mp hj
      exact mem_nbr.mpr this
    · have hj := mem_nbr.mp hj
      have hjC : j ∈ C := by
        by_contra hn
        exact ((hG _ _).mp hj).2 (hC _ (e i).property j hn)
      refine ⟨e.symm ⟨j,hjC⟩,mem_nbr.mpr ?_,by simp⟩
      change G.Adj _ _
      simpa using hj
  refine ⟨C.card,?_,G.comap fun i => (e i).val,fun _ => ⟨_,hL.reindex e,fun i j => ?_⟩,
    fun i => (h4 _).trans_eq (hd i).symm,?_⟩
  · have h1 : (C ∪ F).card ≤ n := by simpa using card_le_univ (C ∪ F)
    rw [card_union_of_disjoint hCF] at h1
    omega
  · change G.Adj _ _ ↔ _
    rw [hG]
    exact and_congr_left' (Subtype.val_injective.comp e.injective).ne_iff
  · have h1 : tot (G.comap fun i => (e i).val) = ∑ i ∈ C, dg G i := by
      unfold tot
      rw [sum_congr rfl fun i _ => hd i,← sum_coe_sort C]
      exact Fintype.sum_equiv e _ _ fun i => rfl
    have h2 : ∑ i ∈ F, dg G i = 30 := by rw [sum_congr rfl h5]; simp [hF]
    rw [h1,← h2,← sum_union hCF]
    exact sum_le_sum_of_subset (subset_univ _)

/-- The recursion from level `r-1` to level `r`. -/
theorem full_step {B : ℕ} {M L : ∀ n, SimpleGraph (Fin n) → Prop} (hr : 7 ≤ r) (hB : 15 ≤ B)
    (hM : Full (r-1) (B-5) M) (hmin : ∀ n G, L n G → 2*B < tot G + 30)
    (hcheck : ∀ n (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)), Reduced r G →
      (∀ i, 4 ≤ dg G i) → (∀ i, dg G i ≤ dg G v) → tot G ≤ 2*B →
      (dg G v = 4 → tot G + 2 ≤ 2*B) → (∃ k H, Reach (del G v) k H ∧ M k H) → L (n+1) G) :
    Full r B L := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G hG h4 ht
  have hn := hG.size (by omega)
  obtain ⟨n,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
  by_contra! hcon
  obtain ⟨hL,hreg⟩ := hcon
  obtain ⟨v,-,hv⟩ := exists_max_image univ (dg G) ⟨0,mem_univ _⟩
  replace hv := fun i => hv i (mem_univ i)
  have total4 (h : dg G v = 4) : tot G = 4*(n+1) := by
    unfold tot
    rw [sum_congr rfl fun i _ => (le_antisymm ((hv i).trans h.le) (h4 i) : dg G i = 4)]
    simp [mul_comm]
  have hcap (h : dg G v = 4) : tot G + 2 ≤ 2*B := by
    have h1 := total4 h
    have : tot G ≠ 2*B := fun he => by
      obtain ⟨i,hi⟩ := hreg he
      exact hi (le_antisymm ((hv i).trans h.le) (h4 i))
    omega
  -- every run from a vertex of greatest degree ends in an exceptional graph
  have run (x : Fin (n+1)) (hx : dg G x = dg G v) (k H) (h1 : Reach (del G x) k H)
      (h2 : ∀ i, 4 ≤ dg H i) : 4*k = 2*(B-5) ∧ tot G = 2*(B-5) + 2*dg G v := by
    have h3 : ∀ i, 3 ≤ dg (del G x) i := fun i => by
      have := dg_del G x i
      have := h4 (x.succAbove i)
      split_ifs at * <;> omega
    have h5 : tot H ≤ tot (del G x) := by
      rw [← pot_eq h3]
      exact (tot_pot 3 H).trans (h1.pot le_rfl)
    have h6 := tot_del G x
    have h7 := h4 v
    have hred : Reduced (r-1) (del G x) :=
      Reduced.del (by rwa [Nat.sub_add_cancel (by omega)]) x
    have h8 : tot H ≤ 2*(B-5) := by
      rcases h7.eq_or_lt with h7 | h7
      · have := hcap h7.symm
        omega
      · omega
    rcases hM k H (h1.reduced (by omega) hred) h2 h8 with h | ⟨h,hreg⟩
    · exact absurd (hcheck n G x hG h4 (fun i => (hv i).trans hx.ge) ht (fun h => hcap (hx ▸ h))
        ⟨k,H,h1,h⟩) hL
    · constructor
      · rw [← h]
        unfold tot
        rw [sum_congr rfl fun i _ => hreg i]
        simp [mul_comm]
      · rcases h7.eq_or_lt with h7 | h7
        · have := hcap h7.symm
          omega
        · omega
  obtain ⟨k,H,h1,h2,-⟩ := finish n (del G v)
  obtain ⟨hk,ht'⟩ := run v rfl k H h1 h2
  have hkn := h1.le
  have hD : dg G v = 4 ∨ dg G v = 5 := by
    have := h4 v
    omega
  set F := univ.filter fun i => dg G i = 5 with hFdef
  have mF (i) : i ∈ F ↔ dg G i = 5 := by simp [hFdef]
  have htF : tot G = 4*(n+1) + F.card := by
    have h (i) : dg G i = 4 + if dg G i = 5 then 1 else 0 := by
      have := h4 i; have := hv i
      split_ifs <;> omega
    unfold tot
    rw [sum_congr rfl fun i _ => h i,sum_add_distrib,hFdef,card_filter]
    simp [mul_comm]
  have low (x : Fin (n+1)) (i : Fin n) (hx : G.Adj x (x.succAbove i))
      (hi : dg G (x.succAbove i) = 4) : dg (del G x) i = 3 := by
    have := dg_del G x i
    simp only [hx,if_true] at this
    omega
  by_cases hF6 : F.card = 6
  · have hD5 : dg G v = 5 := by
      obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < F.card)
      have := (mF x).mp hx
      have := hv x
      omega
    by_cases hx : ∃ x ∈ F, ∃ u, G.Adj x u ∧ dg G u = 4
    · obtain ⟨x,hx,u,hxu,hu⟩ := hx
      obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hxu.ne.symm
      obtain ⟨k',H',h1',h2',h3'⟩ := finish n (del G x)
      have := (run x (by rw [(mF x).mp hx,hD5]) k' H' h1' h2').1
      have := h3' ⟨i,(low x i hxu hu).le⟩
      omega
    · push Not at hx
      obtain ⟨k',hk',H',hr',h4',ht''⟩ := hG.remove (by omega) h4 F hF6 (fun i hi => (mF i).mp hi)
        (fun i hi j hj => (mF j).mpr (by
          have := hx i hi j hj; have := h4 j; have := hv j; omega))
      rcases ih k' hk' H' hr' h4' (by omega) with h | h
      · have := hmin _ _ h
        omega
      · omega
  · have h4low : 4 ≤ (univ.filter fun i => dg (del G v) i = 3).card := by
      have hs : (nbr G v) \ (F.erase v) ⊆
          (univ.filter fun i => dg (del G v) i = 3).map v.succAboveEmb := by
        intro u hu
        obtain ⟨h3,h5⟩ := mem_sdiff.mp hu
        have h6 := mem_nbr.mp h3
        obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq h6.ne.symm
        refine mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,low v i h6 ?_⟩,rfl⟩
        have : dg G (v.succAbove i) ≠ 5 := fun he =>
          h5 (mem_erase.mpr ⟨Fin.succAbove_ne v i,(mF _).mpr he⟩)
        have := h4 (v.succAbove i); have := hv (v.succAbove i)
        omega
      have h3 := card_le_card hs
      rw [card_map] at h3
      have h5 := le_card_sdiff (F.erase v) (nbr G v)
      have h6 : (nbr G v).card = dg G v := rfl
      by_cases hm : v ∈ F
      · rw [card_erase_of_mem hm] at h5
        have := (mF v).mp hm
        have : 0 < F.card := card_pos.mpr ⟨v,hm⟩
        omega
      · have hv4 : dg G v = 4 := hD.resolve_right fun h => hm ((mF v).mpr h)
        have hF0 : F.card = 0 := by
          rw [card_eq_zero,eq_empty_iff_forall_notMem]
          intro x hx
          have := (mF x).mp hx; have := hv x
          omega
        rw [erase_eq_of_notMem hm] at h3 h5
        rw [hF0] at h5
        omega
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    obtain ⟨k',H',h1',h2',h3'⟩ := two_steps (del G v) h4low
    have := (run v rfl k' H' h1' h2').1
    have : k + 1 ≤ m + 1 := by
      rcases hD with h | h
      · have := total4 h
        omega
      · have : v ∈ F := (mF v).mpr h
        have : 0 < F.card := card_pos.mpr ⟨v,this⟩
        omega
    have : F.card ≤ 2 ∧ m + 1 = k + 1 := by omega
    omega

end ContactProofs.Search
