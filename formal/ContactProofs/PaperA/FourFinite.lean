/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourRigid
import ContactProofs.PaperA.RateTheorem
import ContactProofs.PaperA.FourEquality
import ContactProofs.PaperA.AllDimensions

/-! # Four additions: finitely many configurations, and the best displacement exponent -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

def fourIndex (d : ℕ) : Fin (2*d+3+1) ≃ (Fin d × Bool) ⊕ Fin 4 :=
  (Fintype.equivFinOfCardEq (by simp; omega)).symm

/-- The core and four further points, with fixed labels. -/
def withCore (q : Fin 4 → E d) : Fin (2*d+3+1) → E d := Sum.elim vertex q ∘ fourIndex d

theorem withCore_image (q : Fin 4 → E d) : univ.image (withCore q) = cross d ∪ univ.image q := by
  ext x
  simp only [withCore, mem_image, mem_univ, true_and, mem_union, cross, Function.comp_apply]
  constructor
  · rintro ⟨i,rfl⟩
    rcases fourIndex d i with a | a
    · exact Or.inl ⟨a,rfl⟩
    · exact Or.inr ⟨a,rfl⟩
  · rintro (⟨a,rfl⟩ | ⟨a,rfl⟩)
    · exact ⟨(fourIndex d).symm (Sum.inl a),by simp⟩
    · exact ⟨(fourIndex d).symm (Sum.inr a),by simp⟩

theorem withCore_tendsto {F : Filter ℕ} {q : ℕ → Fin 4 → E d} {q₀ : Fin 4 → E d} (h : Tendsto q F (𝓝 q₀)) :
    Tendsto (fun m => withCore (q m)) F (𝓝 (withCore q₀)) := by
  rw [tendsto_pi_nhds]
  intro i
  simp only [withCore, Function.comp_apply]
  rcases fourIndex d i with a | a
  · exact tendsto_const_nhds
  · exact tendsto_pi_nhds.mp h a

theorem axis_unit (i : Fin d) : ‖axis i‖ ≤ 1 := by
  have := axis_norm i
  nlinarith [norm_nonneg (axis i)]

/-- Theorem `th:allsecond`, second assertion: up to congruence there are only finitely many
separated sets of `2d+4` points with the core and the largest number of contacts. -/
theorem four_finite (hd : 8 ≤ d) : ∃ S : Finset (Finset (E d)), ∀ X : Finset (E d), X.card = 2*d+4 →
    Separated X → ContainsCross X → contacts X = fourValue d → ∃ Y ∈ S, Congruent Y X := by
  by_contra! hbad
  obtain ⟨Y,hY,hne⟩ := exists_seq_of_forall_finset_exists
    (fun X : Finset (E d) => X.card = 2*d+4 ∧ Separated X ∧ cross d ⊆ X ∧ contacts X = fourValue d)
    (fun Y X => ¬ Congruent Y X) (by
      intro s _
      obtain ⟨X,h1,h2,h3,h4,h5⟩ := hbad s
      obtain ⟨Y,hY,hc⟩ := four_normal h3
      exact ⟨Y,⟨by rw [← hY.card_eq, h1],hY.symm.separated h2,hc,by rw [← hY.contacts_eq, h4]⟩,
        fun Z hZ hZY => h5 Z hZ (hZY.trans hY)⟩)
  have hlab : ∀ m, ∃ q : Fin 4 → E d, Y m = univ.image (withCore q) ∧ ∀ i, ‖q i‖ ≤ 2 := by
    intro m
    obtain ⟨h1,h2,h3,h4⟩ := hY m
    obtain ⟨p,hp,hx,hm,hmono⟩ := four_label h1 h3
    refine ⟨p,?_,fun i => ?_⟩
    · rw [withCore_image]
      ext x
      rw [hm, mem_union]
      simp only [mem_image, mem_univ, true_and, eq_comm]
    · have hsep : ∀ i, ∀ z ∈ cross d, 1 ≤ dist (p i) z := fun i z hz =>
        h2 ((hm _).mpr (Or.inr ⟨i,rfl⟩)) (h3 hz) fun h => hx i (h ▸ hz)
      have ht := four_table hd h2 h4 h3 hp hx hm hmono
      have hdeg : 0 < degree (cross d) (p i) := by
        have hle : d - degree (cross d) (p i) ≤ 2 := by
          have h5 : d - degree (cross d) (p i) ≤ d - degree (cross d) (p 3) := hmono (Fin.le_last i)
          refine h5.trans ?_
          rcases ht with ht | ⟨_,ht | ⟨_,_,_,m3,_⟩ | ⟨_,_,_,m3,_⟩ | ⟨_,_,_,m3,_⟩⟩
          · exact (ht 3).le.trans (by omega)
          · exact (ht.1 3).le.trans (by omega)
          all_goals exact m3.le.trans (by omega)
        omega
      obtain ⟨z,hz⟩ := card_pos.mp hdeg
      obtain ⟨hz1,hz2⟩ := mem_filter.mp hz
      have hzn : ‖z‖ ≤ 1 := by
        obtain ⟨k,rfl | rfl⟩ := mem_cross.mp hz1
        · exact axis_unit k
        · rw [norm_neg]; exact axis_unit k
      have : ‖p i‖ ≤ ‖p i - z‖ + ‖z‖ := by simpa using norm_add_le (p i - z) z
      rw [← dist_eq_norm, hz2] at this
      linarith
  choose q hq hqb using hlab
  have hsep : ∀ m, SepL (withCore (q m)) := by
    intro m i j hij
    have hinj : Function.Injective (withCore (q m)) := by
      have : (univ.image (withCore (q m))).card = (univ : Finset (Fin (2*d+3+1))).card := by
        rw [← hq, (hY m).1, card_univ, Fintype.card_fin]
      exact fun a b h => card_image_iff.mp this (mem_univ a) (mem_univ b) h
    exact (hY m).2.1 (by rw [hq]; exact mem_image_of_mem _ (mem_univ i))
      (by rw [hq]; exact mem_image_of_mem _ (mem_univ j)) fun h => hij (hinj h)
  have hcard : ∀ m, (pairsL 0 (withCore (q m))).card = fourValue d := fun m => by
    rw [← (hsep m).contacts, ← hq, (hY m).2.2.2]
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact hyperfilter_le_cofinite
  obtain ⟨q₀,_,hq₀⟩ := (isCompact_closedBall (0 : Fin 4 → E d) 2).ultrafilter_le_nhds (F.map q) (by
    rw [le_principal_iff]
    refine Filter.mem_map.mpr (Eventually.of_forall fun m => ?_)
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    exact hqb m)
  have hlim := withCore_tendsto (F := F) (q := q) hq₀
  have hs0 : SepL (withCore q₀) := fun i j hij =>
    ge_of_tendsto (tendsto_dist F hlim i j) (Eventually.of_forall fun m => hsep m i j hij)
  have hsub : ∀ᶠ m : ℕ in F, ∀ a, a ∈ pairsL 0 (withCore (q m)) → a ∈ pairsL 0 (withCore q₀) := by
    refine eventually_all.mpr fun a => ?_
    by_cases ha : a ∈ pairsL 0 (withCore q₀)
    · exact Eventually.of_forall fun _ _ => ha
    by_cases hl : a.1 < a.2
    swap
    · exact Eventually.of_forall fun m hm => absurd (mem_pairsL.mp hm).1 hl
    have h1 : 1 + 0 < dist (withCore q₀ a.1) (withCore q₀ a.2) ^ 2 := by
      by_contra! h
      exact ha (mem_pairsL.mpr ⟨hl,h⟩)
    filter_upwards [((tendsto_dist F hlim a.1 a.2).pow 2).eventually_const_lt h1] with m hm hmem
    exact absurd (mem_pairsL.mp hmem).2 (not_le.mpr hm)
  have hc0 : ContainsCross (univ.image (withCore q₀)) := by
    refine ⟨IsometryEquiv.refl _,?_⟩
    rw [withCore_image]
    intro z hz
    refine mem_union_left _ ?_
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    exact hy
  have hf0 : (pairsL 0 (withCore q₀)).card = fourValue d := by
    refine le_antisymm ?_ ?_
    · rw [← hs0.contacts]
      exact core_four_upper hd (image_cardL hs0) (image_packing hs0).2 hc0
    · obtain ⟨m,hm⟩ := hsub.exists
      rw [← hcard m]
      exact card_le_card hm
  have hr := (second_iff hs0.injective).mp (four_second hd (image_cardL hs0) (image_packing hs0).2 hc0
    (hs0.contacts.trans hf0))
  have hiso := isolated_of_second hs0 hf0 hr F _ hlim (Eventually.of_forall fun m => ⟨hsep m,hcard m⟩)
  obtain ⟨m,g,hg⟩ := hiso.exists
  obtain ⟨m',⟨g',hg'⟩,hlt⟩ := (hiso.and (hF (eventually_gt_atTop m))).exists
  refine hne m m' hlt ⟨g.symm.trans g',?_⟩
  rw [hq, hq, hg, hg', image_image]
  congr 1
  ext i : 1
  simp

theorem fourValue_all (hd : 8 ≤ d) : allValue d 4 = fourValue d := by
  unfold fourValue
  have h : allValue d 4 = 2*d^2+2*d+2+4*ind d := by
    unfold allValue
    split <;> first | omega | rfl | exact (‹4 = 4 → False› rfl).elim
  rw [h, ind]
  split <;> omega

theorem four_max (hd : 8 ≤ d) : IsMaxContacts d (2*d+4) (fourValue d) :=
  fourValue_all hd ▸ all_dimensions d 4 (by omega) (by omega) le_rfl

theorem four_has_core (hd : 18 ≤ d) (hn : X.card = 2*d+4) (hX : Separated X) (hf : contacts X = fourValue d) :
    ContainsCross X := by
  obtain ⟨S,⟨h1,h2⟩,_⟩ := four_maximizer_core hd hn hX hf.ge
  exact (containsCross_iff X).mpr ⟨S,h1,h2⟩

/-- At `2d+4` points and `d ≥ 18` there are finitely many maximizers up to congruence. -/
theorem four_list_finite (hd : 18 ≤ d) : FinitelyMany d (2*d+4) (fourValue d) := by
  obtain ⟨S,hS⟩ := four_finite (d := d) (by omega)
  exact ⟨S,fun X h1 h2 h3 => hS X h1 h2 (four_has_core hd h1 h2 h3) h3⟩

/-- Third assertion of Theorem `th:allsecond`. -/
theorem four_half (hd : 18 ≤ d) : Works (1/2) d (2*d+4) (fourValue d) :=
  works_half_of_second (n := 2*d+3) (four_max (by omega)) fun _ h1 h2 h3 =>
    four_second (by omega) h1 h2 (four_has_core hd h1 h2 h3) h3

/-- Second assertion of Theorem `th:dichotomy`, dimensions that are not odd squares. -/
theorem four_one (hd : 18 ≤ d) (hs : ¬ ∃ s : ℕ, Odd s ∧ d = s^2) : Works 1 d (2*d+4) (fourValue d) :=
  works_one_of_rigid (n := 2*d+3) (four_max (by omega)) fun _ h1 h2 h3 =>
    four_rigid (by omega) hs h1 h2 (four_has_core hd h1 h2 h3) h3

#print axioms four_finite
#print axioms four_half
#print axioms four_one

end ContactProofs.PaperA
