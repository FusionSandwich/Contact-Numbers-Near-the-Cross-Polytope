/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Plans
import ContactProofs.Search.Six
import ContactProofs.PaperA.ThreeEquality

/-! # Thirteen points in dimension five: a point with five noncontacts

Section `sec:thirteenfive`: a configuration of thirteen points in dimension five with at most
21 noncontacts and without the full cross-polytope has a point with at least five noncontacts.
All graphs of largest degree four that the reduced distance matrix allows are listed, and none
of them is realized. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {X : Finset (E 5)}

/-- The reduced distance matrix of thirteen points. -/
theorem level_five (hn : X.card = 13) (hX : Separated X) (hc : ¬ ContainsCross X) :
    Level 6 (1 - N X) where
  symm i j := by rw [shift_entry,shift_entry,dist_comm]
  off i j hij := by
    have := N_nonneg X hX i j
    rw [Matrix.sub_apply,Matrix.one_apply_ne hij]
    linarith
  one := ⟨fun _ => 1,fun _ => one_pos,fun u hu => centered X u (by simpa [dotProduct] using hu)⟩
  neg := by
    by_contra! h
    have hp : (1 - N X).PosSemidef := psd_of_energy (N_hermitian X) fun u =>
      (h (fun i => |u i|) fun _ => abs_nonneg _).trans (energy_abs_le (N_nonneg X hX) u)
    obtain ⟨c,hs⟩ := common_sphere X hX (by omega) hp
    have := hs.size_le hX
    omega
  null := by
    have := nullity X
    refine le_trans ?_ this
    omega
  sphere := by
    intro y hy h0 hk
    obtain ⟨c,hz⟩ := sphere_of_support hy h0 hk
    let Z := sphereSlice X c
    have hzx : Z ⊆ X := slice_subset X c
    have hcard : (univ.filter fun i => ((1 - N X) *ᵥ y) i ≠ 0).card + Z.card = X.card := by
      have e1 := card_filter_add_card_filter_not (s := (univ : Finset X))
        (p := fun i => ((1 - N X) *ᵥ y) i ≠ 0)
      rw [card_univ,Fintype.card_coe] at e1
      rw [← e1]
      congr 1
      refine (card_bij (fun i _ => i.val) (fun i hi => ?_) (fun _ _ _ _ h => Subtype.ext h)
        fun z hzz => ⟨⟨z,hzx hzz⟩,?_,rfl⟩).symm
      · exact (hz i).mp (not_not.mp (mem_filter.mp hi).2)
      · exact mem_filter.mpr ⟨mem_univ _,not_not.mpr ((hz ⟨z,hzx hzz⟩).mpr hzz)⟩
    by_contra! hlt
    have hs : OnSphere Z c := slice_sphere X c
    have hZ := separated_subset hX hzx
    have hmax := hs.size_le hZ
    exact hc ((containsCross_iff _).mpr ⟨_,hzx,hs.full_cross hZ (by omega)⟩)

/-- Six mutually touching points of dimension five: two touching points outside them, equal or
not, have a common noncontact among the six. -/
theorem six_rule {n : ℕ} (y : Fin n → E 5) (hs : ∀ i j, i ≠ j → 1 ≤ dist (y i) (y j))
    (G : SimpleGraph (Fin n)) (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ dist (y i) (y j) ≠ 1) :
    Search.Six G := by
  have no (i j) (h : i ≠ j) (ha : ¬ G.Adj i j) : dist (y i) (y j) = 1 := by
    by_contra h1
    exact ha ((hG i j).mpr ⟨h,h1⟩)
  intro B hB hi i j h1 h2 h3
  let e : Fin 6 ≃ B := (finCongr hB.symm).trans B.equivFin.symm
  let p : Fin 6 → E 5 := fun k => y (e k)
  have hp : ∀ k l, k ≠ l → dist (p k) (p l) = 1 := fun k l h =>
    no _ _ (fun h' => h (e.injective (Subtype.ext h'))) (hi _ (e k).2 _ (e l).2)
  obtain ⟨l,h0,hl⟩ := exists_height hp (by norm_num) (Or.inr rfl)
  have h4 := hl (y i) (y j)
  rw [h0 rfl,zero_mul,add_zero] at h4
  have hg (a : Fin n) (ha : a ∉ B) (k : Fin 6) : 0 ≤ gap p (y a) k := by
    have := hs a (e k) fun h => ha (h ▸ (e k).2)
    have h1 : 1 ≤ dist (y a) (y (e k))^2 := one_le_pow₀ this
    change 0 ≤ dist (y a) (y (e k))^2 - 1
    linarith
  have hL (a : Fin n) (ha : a ∉ B) : 1 ≤ load p (y a) :=
    le_add_of_nonneg_right (sum_nonneg fun k _ => hg a ha k)
  have h5 : 0 ≤ 1 - dist (y i) (y j)^2 := by
    by_cases h : i = j
    · subst h; simp
    · rw [no i j h h3]; norm_num
  have h6 : 0 < ∑ k, gap p (y i) k * gap p (y j) k := by
    rw [h4]
    have := mul_pos (one_pos.trans_le (hL i h1)) (one_pos.trans_le (hL j h2))
    positivity
  obtain ⟨k,-,hk⟩ := exists_ne_zero_of_sum_ne_zero h6.ne'
  have key (a : Fin n) (ha : a ∉ B) (h : gap p (y a) k ≠ 0) : G.Adj a (e k) :=
    (hG _ _).mpr ⟨fun h => ha (h ▸ (e k).2),fun h' => h (by
      change dist (y a) (y (e k))^2 - 1 = 0
      rw [h']; norm_num)⟩
  exact ⟨e k,(e k).2,key i h1 (left_ne_zero_of_mul hk),key j h2 (right_ne_zero_of_mul hk)⟩

theorem five_degree_of (h13 : Search.Covers₄ 6 13 42 46 Search.S13) (hn : X.card = 13)
    (hX : Separated X) (he : noncontacts X ≤ 21) (hc : ¬ ContainsCross X) :
    ∃ x ∈ X, 5 ≤ (neighbors X x).card := by
  by_contra! hd
  have h1 := level_five hn hX hc
  let e : Fin 13 ≃ X :=
    (finCongr (by rw [Fintype.card_coe,hn])).trans (Fintype.equivFin X).symm
  let G : SimpleGraph (Fin 13) :=
    { Adj := fun i j => i ≠ j ∧ (1 - N X) (e i) (e j) ≠ 0
      symm := ⟨fun i j h => ⟨h.1.symm,by rw [h1.symm]; exact h.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have hdeg (i : Fin 13) : Search.dg G i = deg (1 - N X) (e i) := by
    rw [deg_eq]
    refine card_bij (fun j _ => e j) (fun j hj => ?_) (fun _ _ _ _ h => e.injective h) fun x hx => ?_
    · have := Search.mem_nbr.mp hj
      exact mem_nb.mpr ⟨fun h => this.1 (e.injective h).symm,this.2⟩
    · obtain ⟨a,b⟩ := mem_nb.mp hx
      exact ⟨e.symm x,Search.mem_nbr.mpr ⟨fun h => a (by rw [h]; simp),by simpa using b⟩,by simp⟩
  have ht : Search.tot G = 2 * noncontacts X := by
    rw [← deg_noncontacts hX,← Equiv.sum_comp e]
    exact sum_congr rfl fun i _ => hdeg i
  have hG (i j : Fin 13) : G.Adj i j ↔ i ≠ j ∧ dist (e i).val (e j).val ≠ 1 := by
    change _ ∧ _ ↔ _
    rw [shift_entry]
    refine and_congr_right fun _ => not_congr ⟨fun h => ?_,fun h => by rw [h]; norm_num⟩
    have h2 : dist (e i).val (e j).val^2 = 1 := by linarith
    exact (pow_eq_one_iff_of_nonneg dist_nonneg two_ne_zero).mp h2
  have hsep (i j : Fin 13) (h : i ≠ j) : 1 ≤ dist (e i).val (e j).val :=
    hX (e i).2 (e j).2 fun h' => h (e.injective (Subtype.ext h'))
  obtain ⟨k,hk,f,hf⟩ := h13 G (fun _ => ⟨_,h1.reindex e,fun i j => Iff.rfl⟩)
    (six_rule (fun i => (e i).val) hsep G hG)
    (fun i => by
      rw [hdeg,deg_neighbors hX]
      exact Nat.le_of_lt_succ (hd _ (e i).2)) (by omega)
  obtain ⟨p,hp⟩ := Search.planned k hk
  refine Search.Plan.sound hp (y := fun i => (e (f i)).val)
    (fun i j h => hsep _ _ fun h' => h (f.injective h')) fun i j => ?_
  rw [Search.tb_eq,hf.row (by norm_num) i j]
  refine or_congr_right' fun h => ?_
  change G.Adj (f i) (f j) ↔ _
  rw [hG]
  exact and_iff_right fun h' => h (f.injective h')

#print axioms five_degree_of
end ContactProofs.PaperA
