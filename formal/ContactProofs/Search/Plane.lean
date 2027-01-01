/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Recursion

/-! # Graphs of points and lines

The last graphs in dimensions seven and nine consist of an independent set `U` of points and
of lines. Any two lines are adjacent or have a common point, and two lines through the same
point have no other relation. Lossless eliminations keep this structure. -/

open Classical Finset
namespace ContactProofs.Search
noncomputable local instance (priority := 5000) eqFin7 (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {n m : ℕ}

structure Plane (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) (σ : ℕ) : Prop where
  indep : ∀ p ∈ U, ∀ q ∈ U, ¬ G.Adj p q
  cover : ∀ l l', l ∉ U → l' ∉ U → l ≠ l' → G.Adj l l' ∨ ∃ p ∈ U, G.Adj l p ∧ G.Adj l' p
  meet : ∀ p ∈ U, ∀ l l', G.Adj p l → G.Adj p l' → l ≠ l' →
    ¬ G.Adj l l' ∧ ∀ q ∈ U, G.Adj q l → G.Adj q l' → q = p
  three : ∀ p ∈ U, ∀ l, G.Adj p l → 3 ≤ dg G p
  rich : ∃ l, l ∉ U ∧ σ ≤ (U.filter fun p => G.Adj l p).card

theorem Plane.map {G : SimpleGraph (Fin n)} {e : Fin m ≃ Fin n} {U : Finset (Fin m)} {σ : ℕ}
    (h : Plane (G.comap e) U σ) : Plane G (U.map e.toEmbedding) σ := by
  have hm (i : Fin n) : i ∈ U.map e.toEmbedding ↔ e.symm i ∈ U := by
    rw [mem_map_equiv]
  have ha (i j : Fin n) : G.Adj i j ↔ (G.comap e).Adj (e.symm i) (e.symm j) := by simp
  refine ⟨fun p hp q hq => ?_,fun l l' hl hl' hne => ?_,fun p hp l l' h1 h2 hne => ?_,
    fun p hp l h1 => ?_,?_⟩
  · rw [ha]; exact h.indep _ ((hm p).mp hp) _ ((hm q).mp hq)
  · rcases h.cover _ _ (fun hh => hl ((hm l).mpr hh)) (fun hh => hl' ((hm l').mpr hh))
      (e.symm.injective.ne hne) with h1 | ⟨p,hp,h1,h2⟩
    · exact Or.inl ((ha _ _).mpr h1)
    · exact Or.inr ⟨e p,(hm _).mpr (by simpa using hp),(ha _ _).mpr (by simpa using h1),
        (ha _ _).mpr (by simpa using h2)⟩
  · obtain ⟨h3,h4⟩ := h.meet _ ((hm p).mp hp) _ _ ((ha _ _).mp h1) ((ha _ _).mp h2)
      (e.symm.injective.ne hne)
    exact ⟨fun hh => h3 ((ha _ _).mp hh),fun q hq h5 h6 =>
      e.symm.injective (h4 _ ((hm q).mp hq) ((ha _ _).mp h5) ((ha _ _).mp h6))⟩
  · have := h.three _ ((hm p).mp hp) _ ((ha _ _).mp h1)
    rwa [dg_map,e.apply_symm_apply] at this
  · obtain ⟨l,hl,h1⟩ := h.rich
    refine ⟨e l,fun hh => hl (by simpa using (hm _).mp hh),h1.trans ?_⟩
    rw [← card_map e.toEmbedding]
    refine card_le_card fun p hp => ?_
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    obtain ⟨h2,h3⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_map_of_mem _ h2,h3⟩

/-- The degree after an elimination if two neighbors of `v` are adjacent. -/
theorem dg_elim_adj (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) {i j : Fin n}
    (hi : G.Adj v (v.succAbove i)) (hj : G.Adj v (v.succAbove j))
    (hij : G.Adj (v.succAbove i) (v.succAbove j)) :
    dg (elim G v) i + 3 ≤ dg G (v.succAbove i) + dg G v := by
  have hs : (nbr (elim G v) i).map v.succAboveEmb ⊆ (nbr G (v.succAbove i)).erase v ∪
      ((nbr G v).erase (v.succAbove i)).erase (v.succAbove j) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hx
    obtain ⟨h1,h2⟩ := mem_nbr.mp hk
    change v.succAbove k ∈ _
    have hik : v.succAbove k ≠ v.succAbove i := fun e => h1 (Fin.succAbove_right_injective e).symm
    by_cases h3 : G.Adj (v.succAbove i) (v.succAbove k)
    · exact mem_union_left _ (mem_erase.mpr ⟨Fin.succAbove_ne v k,mem_nbr.mpr h3⟩)
    · have h4 := (h2.resolve_left h3).2
      refine mem_union_right _ (mem_erase.mpr ⟨fun e => h3 (by rw [e]; exact hij),
        mem_erase.mpr ⟨hik,mem_nbr.mpr h4.symm⟩⟩)
  have h1 := (card_le_card hs).trans (card_union_le _ _)
  rw [card_map,card_erase_of_mem (mem_nbr.mpr hi.symm),card_erase_of_mem (mem_erase.mpr
    ⟨hij.ne.symm,mem_nbr.mpr hj⟩),card_erase_of_mem (mem_nbr.mpr hi)] at h1
  have h2 : 0 < (nbr G (v.succAbove i)).card := card_pos.mpr ⟨v,mem_nbr.mpr hi.symm⟩
  have h3 : 1 < (nbr G v).card := one_lt_card.mpr ⟨_,mem_nbr.mpr hi,_,mem_nbr.mpr hj,hij.ne⟩
  change (nbr (elim G v) i).card + 3 ≤ (nbr G (v.succAbove i)).card + (nbr G v).card
  omega

theorem tot_elim (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) :
    tot (elim G v) + 3 * dg G v ≤ tot G + dg G v * dg G v := by
  have h1 : ∑ i, (dg (elim G v) i + (if G.Adj v (v.succAbove i) then 2 else 0)) ≤
      ∑ i, (dg G (v.succAbove i) + (if G.Adj v (v.succAbove i) then dg G v else 0)) :=
    sum_le_sum fun i _ => (dg_elim G v i).1
  have h2 : ∀ c, ∑ i, (if G.Adj v (v.succAbove i) then c else 0) = c * dg G v := fun c => by
    rw [← dg_sum,mul_sum]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [sum_add_distrib,sum_add_distrib,h2,h2] at h1
  have h3 : tot G = dg G v + ∑ i, dg G (v.succAbove i) := by
    unfold tot; rw [Fin.sum_univ_succAbove _ v]
  unfold tot at h3 ⊢
  omega

theorem tot_elim_le (G : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) (hv : dg G v ≤ 3) :
    tot (elim G v) ≤ tot G := by
  have h := tot_elim G v
  have := Nat.mul_le_mul_right (dg G v) hv
  omega

/-- An elimination without loss. -/
theorem lossless {G : SimpleGraph (Fin (n+1))} {v : Fin (n+1)} (hv : dg G v ≤ 3)
    (ht : tot G ≤ tot (elim G v)) : (dg G v = 0 ∨ dg G v = 3) ∧
      ∀ i j, G.Adj v (v.succAbove i) → G.Adj v (v.succAbove j) →
        ¬ G.Adj (v.succAbove i) (v.succAbove j) := by
  have h := tot_elim G v
  refine ⟨by interval_cases dg G v <;> omega,fun i j hi hj hij => ?_⟩
  have h1 : ∑ i, (dg (elim G v) i + (if G.Adj v (v.succAbove i) then 2 else 0)) <
      ∑ i, (dg G (v.succAbove i) + (if G.Adj v (v.succAbove i) then dg G v else 0)) := by
    refine sum_lt_sum (fun i _ => (dg_elim G v i).1) ⟨i,mem_univ i,?_⟩
    rw [if_pos hi,if_pos hi]
    have := dg_elim_adj G v hi hj hij
    omega
  have h2 : ∀ c, ∑ i, (if G.Adj v (v.succAbove i) then c else 0) = c * dg G v := fun c => by
    rw [← dg_sum,mul_sum]
    exact sum_congr rfl fun i _ => by split_ifs <;> simp
  rw [sum_add_distrib,sum_add_distrib,h2,h2] at h1
  have h3 : tot G = dg G v + ∑ i, dg G (v.succAbove i) := by
    unfold tot; rw [Fin.sum_univ_succAbove _ v]
  have h4 := Nat.mul_le_mul_right (dg G v) hv
  unfold tot at h3 ht
  omega

theorem Plane.step {G : SimpleGraph (Fin (n+1))} {v : Fin (n+1)} {U : Finset (Fin n)} {σ : ℕ}
    (h : Plane (elim G v) U σ) (hv : dg G v ≤ 3) (ht : tot G ≤ tot (elim G v)) :
    Plane G (insert v (U.map v.succAboveEmb)) σ := by
  obtain ⟨h03,hind⟩ := lossless hv ht
  have hU (i : Fin n) : v.succAbove i ∈ insert v (U.map v.succAboveEmb) ↔ i ∈ U := by
    rw [mem_insert,or_iff_right (Fin.succAbove_ne v i)]
    exact mem_map' v.succAboveEmb
  have hE {i j : Fin n} (hij : G.Adj (v.succAbove i) (v.succAbove j)) : (elim G v).Adj i j :=
    ⟨fun e => hij.ne (by rw [e]),Or.inl hij⟩
  have hN {i j : Fin n} (hij : i ≠ j) (hi : G.Adj v (v.succAbove i)) (hj : G.Adj v (v.succAbove j)) :
      (elim G v).Adj i j := ⟨hij,Or.inr ⟨hi.symm,hj.symm⟩⟩
  -- the neighbors of `v` are lines
  have hline : ∀ i ∈ U, ¬ G.Adj v (v.succAbove i) := by
    intro i hi hvi
    have h3 : dg G v = 3 := h03.resolve_left fun e => by
      have : v.succAbove i ∈ nbr G v := mem_nbr.mpr hvi
      rw [card_eq_zero.mp e] at this
      exact notMem_empty _ this
    have h4 : 1 < ((nbr G v).erase (v.succAbove i)).card := by
      rw [card_erase_of_mem (mem_nbr.mpr hvi)]
      change 1 < dg G v - 1
      omega
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp h4
    obtain ⟨ha1,ha2⟩ := mem_erase.mp ha
    obtain ⟨hb1,hb2⟩ := mem_erase.mp hb
    rw [mem_nbr] at ha2 hb2
    obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ha2.ne.symm
    obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hb2.ne.symm
    have hab' : a ≠ b := fun e => hab (by rw [e])
    exact (h.meet i hi a b (hN (fun e => ha1 (by rw [e])) hvi ha2)
      (hN (fun e => hb1 (by rw [e])) hvi hb2) hab').1 (hN hab' ha2 hb2)
  have hadj {p l : Fin n} (hp : p ∈ U) (hh : (elim G v).Adj p l) :
      G.Adj (v.succAbove p) (v.succAbove l) :=
    hh.2.resolve_right fun hh => hline p hp hh.1.symm
  have hdg : ∀ p ∈ U, dg (elim G v) p ≤ dg G (v.succAbove p) := by
    intro p hp
    have := (dg_elim G v p).1
    rw [if_neg (hline p hp),if_neg (hline p hp)] at this
    exact this
  have hsplit (i : Fin (n+1)) : i = v ∨ ∃ j, i = v.succAbove j := by
    by_cases e : i = v
    · exact Or.inl e
    · obtain ⟨j,hj⟩ := Fin.exists_succAbove_eq e
      exact Or.inr ⟨j,hj.symm⟩
  refine ⟨fun p hp q hq hpq => ?_,fun l l' hl hl' hne => ?_,fun p hp l l' h1 h2 hne => ?_,
    fun p hp l h1 => ?_,?_⟩
  · rcases hsplit p with rfl | ⟨p,rfl⟩
    · rcases hsplit q with rfl | ⟨q,rfl⟩
      · exact hpq.ne rfl
      · exact hline q ((hU q).mp hq) hpq
    · rcases hsplit q with rfl | ⟨q,rfl⟩
      · exact hline p ((hU p).mp hp) hpq.symm
      · exact h.indep p ((hU p).mp hp) q ((hU q).mp hq) (hE hpq)
  · obtain ⟨l,rfl⟩ := (hsplit l).resolve_left fun e => hl (e ▸ mem_insert_self _ _)
    obtain ⟨l',rfl⟩ := (hsplit l').resolve_left fun e => hl' (e ▸ mem_insert_self _ _)
    rcases h.cover l l' (fun hh => hl ((hU l).mpr hh)) (fun hh => hl' ((hU l').mpr hh))
      (fun e => hne (by rw [e])) with ⟨_,h1 | h1⟩ | ⟨p,hp,h1,h2⟩
    · exact Or.inl h1
    · exact Or.inr ⟨v,mem_insert_self _ _,h1⟩
    · exact Or.inr ⟨v.succAbove p,(hU p).mpr hp,(hadj hp h1.symm).symm,(hadj hp h2.symm).symm⟩
  · rcases hsplit p with rfl | ⟨p,rfl⟩
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h1.ne.symm
      obtain ⟨l',rfl⟩ := Fin.exists_succAbove_eq h2.ne.symm
      refine ⟨hind l l' h1 h2,fun q hq h4 h5 => ?_⟩
      rcases hsplit q with rfl | ⟨q,rfl⟩
      · rfl
      · have hll : l ≠ l' := fun e => hne (by rw [e])
        exact absurd (hN hll h1 h2) (h.meet q ((hU q).mp hq) l l' (hE h4) (hE h5) hll).1
    · have hp := (hU p).mp hp
      obtain ⟨l,rfl⟩ := (hsplit l).resolve_left fun e => hline p hp (e ▸ h1).symm
      obtain ⟨l',rfl⟩ := (hsplit l').resolve_left fun e => hline p hp (e ▸ h2).symm
      have hll : l ≠ l' := fun e => hne (by rw [e])
      obtain ⟨h4,h5⟩ := h.meet p hp l l' (hE h1) (hE h2) hll
      refine ⟨fun hh => h4 (hE hh),fun q hq h6 h7 => ?_⟩
      rcases hsplit q with rfl | ⟨q,rfl⟩
      · exact absurd (hN hll h6 h7) h4
      · rw [h5 q ((hU q).mp hq) (hE h6) (hE h7)]
  · rcases hsplit p with rfl | ⟨p,rfl⟩
    · refine (h03.resolve_left fun e => ?_).ge
      have := mem_nbr.mpr h1
      rw [card_eq_zero.mp e] at this
      exact notMem_empty _ this
    · have hp := (hU p).mp hp
      obtain ⟨l,rfl⟩ := (hsplit l).resolve_left fun e => hline p hp (e ▸ h1).symm
      exact (h.three p hp l (hE h1)).trans (hdg p hp)
  · obtain ⟨l,hl,h1⟩ := h.rich
    refine ⟨v.succAbove l,fun hh => hl ((hU l).mp hh),h1.trans ?_⟩
    rw [← card_map v.succAboveEmb]
    refine card_le_card fun p hp => ?_
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hp
    obtain ⟨h2,h3⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(hU q).mpr h2,(hadj h2 h3.symm).symm⟩

theorem Reach.tot {G₀ : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} (h : Reach G₀ n G) :
    Search.tot G ≤ Search.tot G₀ := by
  induction h with
  | refl => exact le_rfl
  | step h v hv ih => exact (tot_elim_le _ v hv).trans ih

/-- The structure before a run of lossless eliminations. -/
theorem Reach.plane {G₀ : SimpleGraph (Fin m)} {G : SimpleGraph (Fin n)} (h : Reach G₀ n G)
    (ht : Search.tot G₀ ≤ Search.tot G) {U : Finset (Fin n)} {σ : ℕ} (hU : Plane G U σ) :
    ∃ U', Plane G₀ U' σ ∧ U'.card + n = U.card + m := by
  induction h with
  | refl => exact ⟨U,hU,rfl⟩
  | @step n G h v hv ih =>
    have h1 := h.tot
    have h2 := tot_elim_le G v hv
    obtain ⟨U',h3,h4⟩ := ih (by omega) (hU.step hv (by omega))
    refine ⟨U',h3,?_⟩
    rw [card_insert_of_notMem (fun hh => by
      obtain ⟨i,_,hi⟩ := mem_map.mp hh
      exact Fin.succAbove_ne v i hi),card_map] at h4
    omega

#print axioms Reach.plane
end ContactProofs.Search
