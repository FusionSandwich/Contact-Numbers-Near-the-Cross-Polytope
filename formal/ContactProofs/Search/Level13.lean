/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.PlaneCode

/-! # No graphs at levels thirteen, fourteen and fifteen

The only graph at level twelve has 26 vertices of degree four and no triangle. A short argument
shows that it is not obtained from a graph at level thirteen. -/

open Classical Finset
namespace ContactProofs.Search
noncomputable local instance (priority := 5000) eqFin10 (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {n m k r : ℕ}

/-- The last elimination. -/
theorem Reach.last {G₀ : SimpleGraph (Fin m)} {H : SimpleGraph (Fin k)} (h : Reach G₀ k H) :
    (∃ e : m = k, e ▸ G₀ = H) ∨ ∃ (K : SimpleGraph (Fin (k+1))) (v : Fin (k+1)),
      Reach G₀ (k+1) K ∧ dg K v ≤ 3 ∧ H = elim K v := by
  cases h with
  | refl => exact Or.inl ⟨rfl,rfl⟩
  | step h v hv => exact Or.inr ⟨_,v,h,hv,rfl⟩

theorem Reach.same {G₀ H : SimpleGraph (Fin m)} (h : Reach G₀ m H) : H = G₀ := by
  rcases h.last with ⟨_,rfl⟩ | ⟨K,v,h,_⟩
  · rfl
  · have := h.le; omega

theorem Reach.once {G₀ : SimpleGraph (Fin (m+1))} {H : SimpleGraph (Fin m)} (h : Reach G₀ m H) :
    ∃ v, dg G₀ v ≤ 3 ∧ H = elim G₀ v := by
  rcases h.last with ⟨e,_⟩ | ⟨K,v,h,h1,h2⟩
  · omega
  · obtain rfl := h.same
    exact ⟨v,h1,h2⟩

theorem tot_four {G : SimpleGraph (Fin n)} (h : ∀ i, 4 ≤ dg G i) : 4*n ≤ tot G := by
  unfold tot
  calc 4*n = ∑ _i : Fin n, 4 := by simp [mul_comm]
    _ ≤ _ := sum_le_sum fun i _ => h i

theorem full13 : Full 13 58 (fun _ _ => False) := by
  refine full_step (M := L12.has) (by norm_num) (by norm_num) full12 (fun _ _ h => h.elim) ?_
  intro n G v hG h4 hmax ht hD ⟨k,H,hR,hH⟩
  have hred : Reduced 12 (del G v) := hG.del v
  have hkn := hR.le
  have h12 := hG.size (by norm_num)
  have htot := tot_del G v
  -- every graph obtained after two eliminations is impossible
  have small : ∀ (K : SimpleGraph (Fin n)), Reduced 12 K → tot K ≤ 106 → ∀ j (J : SimpleGraph (Fin j)),
      Reach K j J → (∀ i, 4 ≤ dg J i) → j < 26 → False := by
    intro K hK hKt j J hJ hJ4 hj
    have h1 := hJ.tot
    rcases full12 j J (hJ.reduced (by norm_num) hK) hJ4 (by omega) with h | ⟨h,h'⟩
    · exact hj.ne (last12 (by omega) h).1
    · unfold tot at h
      rw [sum_congr rfl fun i _ => h' i] at h
      simp at h
      omega
  have h5 := tot_four h4
  have hk32 : k ≤ 32 := by omega
  obtain ⟨rfl,hdeg,htri⟩ := last12 hk32 hH
  by_cases hv : dg G v = 4
  · -- regular of degree four
    have := hD hv
    obtain ⟨m,rfl⟩ : ∃ m, n = m+1 := ⟨n-1,by omega⟩
    have h6 : 4 ≤ (univ.filter fun i => dg (del G v) i = 3).card := by
      rw [← hv]
      have : (nbr G v).card ≤ ((univ.filter fun i => dg (del G v) i = 3).map v.succAboveEmb).card := by
        refine card_le_card fun x hx => ?_
        rw [mem_nbr] at hx
        obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hx.ne.symm
        refine mem_map_of_mem v.succAboveEmb (mem_filter.mpr ⟨mem_univ _,?_⟩)
        have h7 := dg_del G v i
        rw [if_pos hx] at h7
        have := hmax (v.succAbove i)
        have := h4 (v.succAbove i)
        omega
      rwa [card_map] at this
    obtain ⟨j,J,hJ,hJ4,hj⟩ := two_steps (del G v) h6
    exact small _ hred (by omega) j J hJ hJ4 (by omega)
  · have hv5 : 5 ≤ dg G v := by have := h4 v; omega
    have h6 : 4*(n+1) + 1 ≤ tot G := by
      have : 4*(n+1) + 1 = ∑ i, (4 + if i = v then 1 else 0) := by
        rw [sum_add_distrib]; simp [mul_comm]
      rw [this]
      refine sum_le_sum fun i _ => ?_
      split_ifs with e
      · rw [e]; exact hv5
      · exact h4 i
    have hn : n = 26 ∨ n = 27 := by omega
    rcases hn with rfl | rfl
    · -- no elimination
      obtain rfl := hR.same
      have h7 : tot (del G v) = 104 := by
        unfold tot; rw [sum_congr rfl fun i _ => hdeg i]; simp
      have hdv : dg G v ≤ 6 := by omega
      set A : Finset (Fin 26) := univ.filter fun i => G.Adj v (v.succAbove i) with hA
      have mA (i) : i ∈ A ↔ G.Adj v (v.succAbove i) := by simp [hA]
      have hAc : A.card = dg G v := by
        have : A.map v.succAboveEmb = nbr G v := by
          ext x
          simp only [mem_map,mA,mem_nbr]
          constructor
          · rintro ⟨i,hi,rfl⟩; exact hi
          · intro hx
            obtain ⟨i,rfl⟩ := Fin.exists_succAbove_eq hx.ne.symm
            exact ⟨i,hx,rfl⟩
        rw [← card_map v.succAboveEmb,this]; rfl
      have closed : ∀ w ∈ A, ∀ x, (del G v).Adj w x → x ∈ A := by
        intro w hw x hwx
        by_contra hx
        rw [mA] at hw hx
        have e1 := dg_del G v w
        have e2 := dg_del G v x
        rw [if_pos hw,hdeg] at e1
        rw [if_neg hx,hdeg] at e2
        have hwx' : G.Adj (v.succAbove w) (v.succAbove x) := hwx
        obtain ⟨y,hy⟩ := Fin.exists_succAbove_eq hwx'.ne.symm
        have e3 := dg_del G (v.succAbove w) y
        rw [hy,if_pos hwx'] at e3
        have e4 := tot_del G (v.succAbove w)
        obtain ⟨j,J,hJ,hJ4,hj⟩ := finish 26 (del G (v.succAbove w))
        exact small _ (hG.del _) (by omega) j J hJ hJ4 (hj ⟨y,by omega⟩)
      obtain ⟨w,hw⟩ : A.Nonempty := card_pos.mp (by omega)
      obtain ⟨x,hx⟩ : (nbr (del G v) w).Nonempty := card_pos.mp (by have := hdeg w; unfold dg at this; omega)
      rw [mem_nbr] at hx
      have hd : Disjoint (nbr (del G v) w) (nbr (del G v) x) := by
        rw [disjoint_left]
        intro y h1 h2
        exact htri w x y hx (mem_nbr.mp h1) (mem_nbr.mp h2)
      have h8 : nbr (del G v) w ∪ nbr (del G v) x ⊆ A := union_subset
        (fun y hy => closed w hw y (mem_nbr.mp hy)) fun y hy => closed x (closed w hw x hx) y (mem_nbr.mp hy)
      have h9 := card_le_card h8
      rw [card_union_of_disjoint hd] at h9
      have e1 := hdeg w
      have e2 := hdeg x
      unfold dg at e1 e2
      omega
    · -- one elimination
      obtain ⟨u,hu,rfl⟩ := hR.once
      have h7 := dg_del G v u
      have h8 := h4 (v.succAbove u)
      have h9 : 2 < (nbr (del G v) u).card := by
        change 2 < dg (del G v) u
        split_ifs at h7 <;> omega
      obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp h9
      rw [mem_nbr] at ha hb hc
      obtain ⟨a,rfl⟩ := Fin.exists_succAbove_eq ha.ne.symm
      obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq hb.ne.symm
      obtain ⟨c,rfl⟩ := Fin.exists_succAbove_eq hc.ne.symm
      exact htri a b c ⟨fun e => hab (by rw [e]),Or.inr ⟨ha.symm,hb.symm⟩⟩
        ⟨fun e => hac (by rw [e]),Or.inr ⟨ha.symm,hc.symm⟩⟩
        ⟨fun e => hbc (by rw [e]),Or.inr ⟨hb.symm,hc.symm⟩⟩

theorem full_none {B : ℕ} (hr : 7 ≤ r) (hB : 15 ≤ B) (h : Full (r-1) (B-5) fun _ _ => False) :
    Full r B fun _ _ => False :=
  full_step hr hB h (fun _ _ h => h.elim) fun _ _ _ _ _ _ _ _ ⟨_,_,_,h⟩ => h

theorem full14 : Full 14 63 (fun _ _ => False) := full_none (by norm_num) (by norm_num) full13
theorem full15 : Full 15 68 (fun _ _ => False) := full_none (by norm_num) (by norm_num) full14

/-! ### Summary -/

theorem exceptional {B : ℕ} {G : SimpleGraph (Fin n)} (h : tot G = 2*B ∧ ∀ i, dg G i = 4) :
    4*n = 2*B := by
  obtain ⟨h1,h2⟩ := h
  unfold tot at h1
  rw [sum_congr rfl fun i _ => h2 i] at h1
  simp at h1
  omega

variable {H : SimpleGraph (Fin k)}

theorem end9 (hH : Reduced 9 H) (h4 : ∀ i, 4 ≤ dg H i) (hk : k ≤ 18) (ht : tot H ≤ 70) :
    k = 15 ∧ 70 ≤ tot H ∧ ∃ U, U.card = 5 ∧ Plane H U 2 := by
  rcases full9 k H hH h4 (by clear hH; omega) with h | h
  · exact last9 hk h ht
  · have := exceptional h; omega

theorem end10 (hH : Reduced 10 H) (h4 : ∀ i, 4 ≤ dg H i) (hk : k ≤ 20) (ht : tot H ≤ 78) : False := by
  rcases full10 k H hH h4 (by clear hH; omega) with h | h
  · exact last10 hk h ht
  · have := exceptional h; omega

theorem end11 (hH : Reduced 11 H) (h4 : ∀ i, 4 ≤ dg H i) (hk : k ≤ 22) (ht : tot H ≤ 96) :
    k = 21 ∧ 96 ≤ tot H ∧ ∃ U, U.card = 9 ∧ Plane H U 3 := by
  rcases full11 k H hH h4 ht with h | h
  · exact last11 (hk.trans (by norm_num)) h
  · have := exceptional h; omega

theorem end12 (hH : Reduced 12 H) (h4 : ∀ i, 4 ≤ dg H i) (hk : k ≤ 24) (ht : tot H ≤ 106) : False := by
  rcases full12 k H hH h4 ht with h | h
  · have := (last12 (hk.trans (by norm_num)) h).1
    clear h; omega
  · have := exceptional h; omega

theorem end13 (hH : Reduced 13 H) (h4 : ∀ i, 4 ≤ dg H i) (hk : k ≤ 26) (ht : tot H ≤ 116) : False := by
  rcases full13 k H hH h4 ht with h | h
  · exact h
  · have := exceptional h; omega

theorem end14 (hH : Reduced 14 H) (h4 : ∀ i, 4 ≤ dg H i) (ht : tot H ≤ 126) : False := by
  rcases full14 k H hH h4 ht with h | h
  · exact h
  · have := exceptional h; omega

theorem end15 (hH : Reduced 15 H) (h4 : ∀ i, 4 ≤ dg H i) (hk : k ≤ 30) (ht : tot H ≤ 136) : False := by
  rcases full15 k H hH h4 ht with h | h
  · exact h
  · have := exceptional h; omega

#print axioms end15
end ContactProofs.Search
