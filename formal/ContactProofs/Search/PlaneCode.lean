/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Plane
import ContactProofs.Search.Level12

/-! # The remaining graphs at levels nine, eleven and twelve -/

namespace ContactProofs.Search

section decide
variable {n : ℕ}

def Indep (n u G : ℕ) : Prop :=
  ∀ p < n, tb u p = true → ∀ q < n, tb u q = true → p ≠ q → tb G (32*p+q) = false
def Cover (n u G : ℕ) : Prop :=
  ∀ l < n, tb u l = false → ∀ l' < n, tb u l' = false → l ≠ l' → tb G (32*l+l') = true ∨
    ∃ p < n, tb u p = true ∧ tb G (32*l+p) = true ∧ tb G (32*l'+p) = true
def Only (n u G p l l' : ℕ) : Prop := tb G (32*l+l') = false ∧
  ∀ q < n, tb u q = true → tb G (32*q+l) = true → tb G (32*q+l') = true → q = p
instance (n u G p l l' : ℕ) : Decidable (Only n u G p l l') := by unfold Only; infer_instance
def Meet (n u G : ℕ) : Prop :=
  ∀ p < n, tb u p = true → ∀ l < n, p ≠ l → tb G (32*p+l) = true → ∀ l' < n, p ≠ l' →
    tb G (32*p+l') = true → l ≠ l' → Only n u G p l l'
def Rich (n σ u l₀ G : ℕ) : Prop :=
  (∀ p < n, tb u p = true → 4 ≤ ((List.range n).filter fun j => tb G (32*p+j)).length) ∧
  l₀ < n ∧ tb u l₀ = false ∧
    σ ≤ ((List.range n).filter fun j => tb u j && tb G (32*l₀+j)).length

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance (n u G : ℕ) : Decidable (Indep n u G) := by unfold Indep; infer_instance
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance (n u G : ℕ) : Decidable (Cover n u G) := by unfold Cover; infer_instance
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance (n u G : ℕ) : Decidable (Meet n u G) := by unfold Meet; infer_instance
set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance (n σ u l₀ G : ℕ) : Decidable (Rich n σ u l₀ G) := by unfold Rich; infer_instance

/-- The conditions of `Plane` for a packed graph; `u` is the mask of the points. -/
def Flat (n σ u l₀ G : ℕ) : Prop := Indep n u G ∧ Cover n u G ∧ Meet n u G ∧ Rich n σ u l₀ G
instance (n σ u l₀ G : ℕ) : Decidable (Flat n σ u l₀ G) := by unfold Flat; infer_instance

/-- A graph of degree four without triangles. -/
def Cage (n G : ℕ) : Prop :=
  (∀ i < n, ((List.range n).filter fun j => tb G (32*i+j)).length = 5) ∧
  ∀ i < n, ∀ j < n, i ≠ j → tb G (32*i+j) = true → ∀ k < n, i ≠ k → j ≠ k →
    tb G (32*i+k) = true → tb G (32*j+k) = false

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 1000000 in
instance (n G : ℕ) : Decidable (Cage n G) := by unfold Cage; infer_instance

theorem flat11 : Flat 21 3 511 20 (T11_21.get 0) := by decide +kernel
theorem flat9 : Flat 15 2 31 14 (T9_15.get 7) := by decide +kernel
theorem count11 : ((List.range 21).filter fun j => tb 511 j).length = 9 := by decide +kernel
theorem count9 : ((List.range 15).filter fun j => tb 31 j).length = 5 := by decide +kernel

theorem cage12 : Cage 26 (T12_26.get 0) := by decide +kernel

end decide

open Classical Finset
noncomputable local instance (priority := 5000) eqFin8 (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {n : ℕ}

/-! ### Points and lines -/

theorem range_count (p : ℕ → Bool) :
    ((List.range n).filter p).length = (univ.filter fun i : Fin n => p i = true).card := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _),← card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [List.mem_toFinset,List.mem_filter,List.mem_range,mem_map,mem_filter,mem_univ,
    true_and,Fin.valEmbedding_apply]
  constructor
  · rintro ⟨h1,h2⟩; exact ⟨⟨j,h1⟩,h2,rfl⟩
  · rintro ⟨i,h1,rfl⟩; exact ⟨i.2,h1⟩

theorem Flat.plane {σ u l₀ G : ℕ} (h : Flat n σ u l₀ G) {g : SimpleGraph (Fin n)}
    (hg : Draws n G g) : Plane g (univ.filter fun i : Fin n => tb u i = true) σ := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := h
  have hU (i : Fin n) : i ∈ (univ.filter fun i : Fin n => tb u i = true) ↔ tb u i = true := by simp
  have hn (i : Fin n) : i ∉ (univ.filter fun i : Fin n => tb u i = true) ↔ tb u i = false := by simp
  have hb (i j : Fin n) : tb G (32*i+j) = true ↔ i = j ∨ g.Adj i j := by rw [tb_eq]; exact hg i j
  have hv {i j : Fin n} (hij : i ≠ j) : i.val ≠ j.val := fun e => hij (Fin.ext e)
  refine ⟨fun p hp q hq hpq => ?_,fun l l' hl hl' hne => ?_,fun p hp l l' ha hb' hne => ?_,
    fun p hp l _ => ?_,⟨⟨l₀,h5⟩,(hn _).mpr h6,?_⟩⟩
  · have := h1 p p.2 ((hU p).mp hp) q q.2 ((hU q).mp hq) (hv hpq.ne)
    rw [(hb p q).mpr (Or.inr hpq)] at this
    cases this
  · rcases h2 l l.2 ((hn l).mp hl) l' l'.2 ((hn l').mp hl') (hv hne) with h | ⟨p,hp,a,b,c⟩
    · exact Or.inl (((hb l l').mp h).resolve_left hne)
    · have hp' : (⟨p,hp⟩ : Fin n) ∈ (univ.filter fun i : Fin n => tb u i = true) := (hU _).mpr a
      exact Or.inr ⟨⟨p,hp⟩,hp',((hb l ⟨p,hp⟩).mp b).resolve_left fun e => hl (e ▸ hp'),
        ((hb l' ⟨p,hp⟩).mp c).resolve_left fun e => hl' (e ▸ hp')⟩
  · obtain ⟨a,b⟩ := h3 p p.2 ((hU p).mp hp) l l.2 (hv ha.ne) ((hb p l).mpr (Or.inr ha)) l' l'.2
      (hv hb'.ne) ((hb p l').mpr (Or.inr hb')) (hv hne)
    refine ⟨fun hh => ?_,fun q hq c e => Fin.ext (b q q.2 ((hU q).mp hq) ((hb q l).mpr (Or.inr c))
      ((hb q l').mpr (Or.inr e)))⟩
    rw [(hb l l').mpr (Or.inr hh)] at a
    cases a
  · have := h4 p p.2 ((hU p).mp hp)
    rw [range_count] at this
    have e : (univ.filter fun j : Fin n => tb G (32*p+j) = true) = insert p (nbr g p) := by
      ext j; simp only [mem_filter,mem_univ,true_and,hb,mem_insert,mem_nbr,eq_comm]
    rw [e,card_insert_of_notMem (by simp [mem_nbr])] at this
    change 3 ≤ (nbr g p).card
    omega
  · rw [range_count] at h7
    refine h7.trans (card_le_card fun p hp => ?_)
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (mem_filter.mp hp).2
    refine mem_filter.mpr ⟨(hU p).mpr a,((hb ⟨l₀,h5⟩ p).mp b).resolve_left fun e => ?_⟩
    rw [← e] at a
    change tb u l₀ = true at a
    rw [h6] at a; cases a

/-- Like `many`, but the entry `s` is exempt. -/
noncomputable def manyBut (n b N s : ℕ) (t : Tree) : Bool :=
  every N fun k => Nat.beq k s ?| force (t.get k) fun G => force (pack G n) fun dv => clean n G dv ?&
    Nat.ble (Nat.succ b) (Nat.add (total (dig dv) n) 30)

theorem manyBut_sound {b N s : ℕ} {t : Tree} (hn : n ≤ 32) (h : manyBut n b N s t = true)
    {g : SimpleGraph (Fin n)} (hg : Found N t g) :
    (∃ e : Fin n ≃ Fin n, Draws n (t.get s) (g.comap e)) ∨ b < tot g + 30 := by
  obtain ⟨k,hk,e,he⟩ := hg
  rcases (or_iff _ _).mp (every_sound h k hk) with h1 | h1
  · rw [(beq_iff _ _).mp h1] at he
    exact Or.inl ⟨e,he⟩
  right
  rw [force_eq,force_eq,and_iff,ble_iff,total_eq] at h1
  obtain ⟨h2,h3⟩ := h1
  rw [← tot_map g e]
  unfold tot
  rw [sum_congr rfl fun i _ => clean_dg h2 hn he i]
  exact h3

theorem Draws.planar {σ u l₀ G c : ℕ} (h : Flat n σ u l₀ G)
    (hc : ((List.range n).filter fun j => tb u j).length = c) {g : SimpleGraph (Fin n)}
    {e : Fin n ≃ Fin n} (hg : Draws n G (g.comap e)) : ∃ U, U.card = c ∧ Plane g U σ := by
  refine ⟨_,?_,(h.plane hg).map⟩
  rw [card_map,← range_count,hc]

/-! ### Level nine -/

theorem few9_14 : many 14 101 1 T9_14 = true := by decide +kernel
theorem few9_15 : manyBut 15 101 11 7 T9_15 = true := by decide +kernel
theorem few9_16 : many 16 101 9 T9_16 = true := by decide +kernel
theorem few9_17 : many 17 101 4 T9_17 = true := by decide +kernel
theorem few9_18 : many 18 101 1 T9_18 = true := by decide +kernel

theorem low9 : many 15 99 11 T9_15 = true := by decide +kernel

theorem last9 {g : SimpleGraph (Fin n)} (hn : n ≤ 18) (h : L9.has n g) (ht : tot g ≤ 70) :
    n = 15 ∧ 70 ≤ tot g ∧ ∃ U, U.card = 5 ∧ Plane g U 2 := by
  have h14 : 14 ≤ n := by
    by_contra hc
    obtain ⟨k,hk,_⟩ := h
    have : L9.N n = 0 := by interval_cases n <;> rfl
    omega
  interval_cases n
  · have := many_sound (by norm_num) few9_14 (g := g) h; omega
  · have h70 := many_sound (by norm_num) low9 (g := g) h
    rcases manyBut_sound (by norm_num) few9_15 (g := g) h with ⟨e,he⟩ | h
    · exact ⟨rfl,by omega,Draws.planar flat9 count9 he⟩
    · omega
  · have := many_sound (by norm_num) few9_16 (g := g) h; omega
  · have := many_sound (by norm_num) few9_17 (g := g) h; omega
  · have := many_sound (by norm_num) few9_18 (g := g) h; omega

/-! ### Level ten -/

theorem few10_16 : many 16 109 2 T10_16 = true := by decide +kernel
theorem few10_17 : many 17 109 1 T10_17 = true := by decide +kernel
theorem few10_18 : many 18 109 1 T10_18 = true := by decide +kernel
theorem few10_20 : many 20 109 1 T10_20 = true := by decide +kernel

theorem last10 {g : SimpleGraph (Fin n)} (hn : n ≤ 20) (h : L10.has n g) (ht : tot g ≤ 78) : False := by
  have h16 : n = 16 ∨ n = 17 ∨ n = 18 ∨ n = 20 := by
    by_contra hc
    obtain ⟨k,hk,_⟩ := h
    have : L10.N n = 0 := by interval_cases n <;> first | rfl | omega
    omega
  rcases h16 with rfl | rfl | rfl | rfl
  · have := many_sound (by norm_num) few10_16 (g := g) h; omega
  · have := many_sound (by norm_num) few10_17 (g := g) h; omega
  · have := many_sound (by norm_num) few10_18 (g := g) h; omega
  · have := many_sound (by norm_num) few10_20 (g := g) h; omega

/-! ### Level eleven -/

theorem low11 : many 21 125 1 T11_21 = true := by decide +kernel

theorem last11 {g : SimpleGraph (Fin n)} (hn : n ≤ 26) (h : L11.has n g) :
    n = 21 ∧ 96 ≤ tot g ∧ ∃ U, U.card = 9 ∧ Plane g U 3 := by
  have h21 : n = 21 := by
    by_contra hc
    obtain ⟨k,hk,_⟩ := h
    have : L11.N n = 0 := by interval_cases n <;> first | rfl | omega
    omega
  subst h21
  have h96 := many_sound (by norm_num) low11 (g := g) h
  obtain ⟨k,hk,e,he⟩ := h
  have hk : k < 1 := hk
  obtain rfl : k = 0 := by omega
  exact ⟨rfl,by omega,Draws.planar flat11 count11 he⟩

/-! ### Level twelve -/

theorem Cage.sound {G : ℕ} (h : Cage n G) {g : SimpleGraph (Fin n)} (hg : Draws n G g) :
    (∀ i, dg g i = 4) ∧ ∀ i j k, g.Adj i j → g.Adj i k → ¬ g.Adj j k := by
  have hb (i j : Fin n) : tb G (32*i+j) = true ↔ i = j ∨ g.Adj i j := by rw [tb_eq]; exact hg i j
  have hv {i j : Fin n} (hij : i ≠ j) : i.val ≠ j.val := fun e => hij (Fin.ext e)
  refine ⟨fun i => ?_,fun i j k h1 h2 h3 => ?_⟩
  · have := h.1 i i.2
    rw [range_count] at this
    have e : (univ.filter fun j : Fin n => tb G (32*i+j) = true) = insert i (nbr g i) := by
      ext j; simp only [mem_filter,mem_univ,true_and,hb,mem_insert,mem_nbr,eq_comm]
    rw [e,card_insert_of_notMem (by simp [mem_nbr])] at this
    change (nbr g i).card = 4
    omega
  · have := h.2 i i.2 j j.2 (hv h1.ne) ((hb _ _).mpr (Or.inr h1)) k k.2 (hv h2.ne) (hv h3.ne)
      ((hb _ _).mpr (Or.inr h2))
    rw [(hb _ _).mpr (Or.inr h3)] at this
    cases this

theorem last12 {g : SimpleGraph (Fin n)} (hn : n ≤ 32) (h : L12.has n g) :
    n = 26 ∧ (∀ i, dg g i = 4) ∧ ∀ i j k, g.Adj i j → g.Adj i k → ¬ g.Adj j k := by
  have h26 : n = 26 := by
    by_contra hc
    obtain ⟨k,hk,_⟩ := h
    have : L12.N n = 0 := by interval_cases n <;> first | rfl | omega
    omega
  subst h26
  obtain ⟨k,hk,e,he⟩ := h
  have hk : k < 1 := hk
  obtain rfl : k = 0 := by omega
  obtain ⟨h1,h2⟩ := cage12.sound he
  refine ⟨rfl,fun i => ?_,fun i j k a b c => h2 (e.symm i) (e.symm j) (e.symm k) (by simpa) (by simpa) (by simpa)⟩
  have := h1 (e.symm i)
  rwa [dg_map,e.apply_symm_apply] at this

#print axioms last9
#print axioms last12
end ContactProofs.Search
