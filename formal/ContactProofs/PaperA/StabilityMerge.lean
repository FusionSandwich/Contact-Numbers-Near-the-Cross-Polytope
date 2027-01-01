/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Rigidity

/-! # Labelled separated sets, their short pairs, and merging of components

The combinatorial half of Section `sec:stability`. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n : ℕ}

/-- A labelled separated set. -/
def SepL (p : Fin n → E d) : Prop := ∀ i j, i ≠ j → 1 ≤ dist (p i) (p j)

/-- The pairs whose squared distance is at most `1 + δ`. -/
def pairsL (δ : ℝ) (p : Fin n → E d) : Finset (Fin n × Fin n) :=
  univ.filter fun a => a.1 < a.2 ∧ dist (p a.1) (p a.2) ^ 2 ≤ 1 + δ

theorem mem_pairsL {δ : ℝ} {p : Fin n → E d} {a : Fin n × Fin n} :
    a ∈ pairsL δ p ↔ a.1 < a.2 ∧ dist (p a.1) (p a.2) ^ 2 ≤ 1 + δ := by
  simp [pairsL]

theorem SepL.contact {p : Fin n → E d} (hp : SepL p) {i j : Fin n} (hij : i ≠ j) :
    dist (p i) (p j) ^ 2 ≤ 1 + 0 ↔ dist (p i) (p j) = 1 := by
  rw [contact_sq, add_zero]
  have := (sep_sq _ _).mp (hp i j hij)
  constructor <;> intro h <;> linarith

/-- A symmetric relation on an injective family: half of the ordered pairs are increasing. -/
theorem half_offDiag {p : Fin n → E d} (hp : Function.Injective p) (R : E d → E d → Prop)
    (hR : ∀ x y, R x y ↔ R y x) :
    ((univ.image p).offDiag.filter fun a => R a.1 a.2).card / 2 =
      (univ.filter fun a : Fin n × Fin n => a.1 < a.2 ∧ R (p a.1) (p a.2)).card := by
  set S := univ.filter fun a : Fin n × Fin n => a.1 < a.2 ∧ R (p a.1) (p a.2)
  have h1 : (univ.image p).offDiag.filter (fun a => R a.1 a.2) =
      (S ∪ S.image Prod.swap).image (Prod.map p p) := by
    ext ⟨x,y⟩
    simp only [mem_filter, mem_offDiag, mem_image, mem_univ, true_and, S, mem_union]
    constructor
    · rintro ⟨⟨⟨i,rfl⟩,⟨j,rfl⟩,hne⟩,hr⟩
      have hij : i ≠ j := fun h => hne (congrArg p h)
      refine ⟨(i,j),?_,rfl⟩
      rcases lt_or_gt_of_ne hij with h | h
      · exact Or.inl ⟨h,hr⟩
      · exact Or.inr ⟨(j,i),⟨h,(hR _ _).mp hr⟩,rfl⟩
    · rintro ⟨⟨i,j⟩,h,he⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      rcases h with ⟨h,hr⟩ | ⟨⟨a,b⟩,⟨h,hr⟩,he⟩
      · exact ⟨⟨⟨i,rfl⟩,⟨j,rfl⟩,fun hh => h.ne (hp hh)⟩,hr⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨⟨⟨_,rfl⟩,⟨_,rfl⟩,fun hh => h.ne' (hp hh)⟩,(hR _ _).mp hr⟩
  have h2 : Disjoint S (S.image Prod.swap) := by
    rw [disjoint_left]
    rintro ⟨i,j⟩ h h'
    obtain ⟨⟨a,b⟩,h3,he⟩ := mem_image.mp h'
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    simp only [S, mem_filter, mem_univ, true_and] at h h3
    exact lt_asymm h.1 h3.1
  rw [h1, card_image_of_injective _ (hp.prodMap hp), card_union_of_disjoint h2,
    card_image_of_injective _ Prod.swap_injective]
  omega

theorem SepL.injective {p : Fin n → E d} (hp : SepL p) : Function.Injective p :=
  (image_packing hp).1

theorem SepL.contacts {p : Fin n → E d} (hp : SepL p) :
    contacts (univ.image p) = (pairsL 0 p).card := by
  rw [ContactProofs.contacts, half_offDiag hp.injective (fun x y => dist x y = 1)
    (fun x y => by rw [dist_comm])]
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and, pairsL]
  constructor
  · rintro ⟨h,hh⟩
    exact ⟨h,(hp.contact h.ne).mpr hh⟩
  · rintro ⟨h,hh⟩
    exact ⟨h,(hp.contact h.ne).mp hh⟩

/-- No cut of the labels is free of short pairs. -/
def ShortConn (δ : ℝ) (p : Fin n → E d) : Prop :=
  ∀ A : Finset (Fin n), A.Nonempty → Aᶜ.Nonempty →
    ∃ i ∈ A, ∃ j ∈ Aᶜ, dist (p i) (p j) ^ 2 ≤ 1 + δ

/-- Translating one side of a cut towards the other creates a new contact and keeps all
old short pairs. -/
theorem merge {δ : ℝ} (hδ : 0 ≤ δ) {p : Fin n → E d} (hp : SepL p) (hc : ¬ ShortConn δ p) :
    ∃ q : Fin n → E d, SepL q ∧ (pairsL δ p).card < (pairsL δ q).card := by
  simp only [ShortConn, not_forall, not_exists, not_and, not_le] at hc
  obtain ⟨A,hA1,hA2,hA⟩ := hc
  obtain ⟨i0,hi0⟩ := hA1
  obtain ⟨j0,hj0⟩ := hA2
  let v := p j0 - p i0
  have hne : (A ×ˢ Aᶜ).Nonempty := ⟨(i0,j0),by exact mem_product.mpr ⟨hi0,hj0⟩⟩
  let D : ℝ → Fin n × Fin n → ℝ := fun t a => dist (p a.1 + t • v) (p a.2)
  let g : ℝ → ℝ := fun t => (A ×ˢ Aᶜ).inf' hne (D t)
  have hD : ∀ a, Continuous fun t => D t a := fun a =>
    ((continuous_const.add (continuous_id.smul continuous_const)).dist continuous_const)
  have hg : Continuous g := Continuous.finset_inf'_apply hne fun a _ => hD a
  have h0 : 1 ≤ g 0 := by
    apply le_inf'
    intro a ha
    obtain ⟨h1,h2⟩ := mem_product.mp ha
    simp only [D]
    rw [zero_smul, add_zero]
    exact hp _ _ fun h => (mem_compl.mp h2) (h ▸ h1)
  have h1 : g 1 ≤ 1 := by
    refine (inf'_le (D 1) (b := (i0,j0)) (mem_product.mpr ⟨hi0,hj0⟩)).trans ?_
    simp [D, v]
  obtain ⟨t,_,ht⟩ : ∃ t ∈ Set.Icc (0:ℝ) 1, g t = 1 :=
    intermediate_value_Icc' zero_le_one hg.continuousOn ⟨h1,h0⟩
  obtain ⟨⟨a,b⟩,hab,hmin⟩ := exists_mem_eq_inf' hne (D t)
  have hcross : ∀ i ∈ A, ∀ j ∉ A, 1 ≤ dist (p i + t • v) (p j) := by
    intro i hi j hj
    rw [← ht]
    exact inf'_le (D t) (b := (i,j))
      (mem_product.mpr ⟨hi,mem_compl.mpr hj⟩)
  let q : Fin n → E d := fun i => if i ∈ A then p i + t • v else p i
  have hq : ∀ i j, (i ∈ A ↔ j ∈ A) → dist (q i) (q j) = dist (p i) (p j) := by
    intro i j hij
    by_cases hi : i ∈ A
    · simp [q, hi, hij.mp hi]
    · have hj : j ∉ A := fun h => hi (hij.mpr h)
      simp [q, hi, hj]
  have hqs : SepL q := by
    intro i j hij
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · rw [hq i j (by simp [hi,hj])]
      exact hp i j hij
    · simpa [q, hi, hj] using hcross i hi j hj
    · rw [dist_comm]
      simpa [q, hi, hj] using hcross j hj i hi
    · rw [hq i j (by simp [hi,hj])]
      exact hp i j hij
  refine ⟨q,hqs,card_lt_card ?_⟩
  have hold : ∀ i j, dist (p i) (p j) ^ 2 ≤ 1 + δ → (i ∈ A ↔ j ∈ A) := by
    intro i j h
    by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
    · simp [hi,hj]
    · exact absurd h (not_le.mpr (hA i hi j (mem_compl.mpr hj)))
    · rw [dist_comm] at h
      exact absurd h (not_le.mpr (hA j hj i (mem_compl.mpr hi)))
    · simp [hi,hj]
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  simp only at ha hb
  have hbA := mem_compl.mp hb
  have hnew : dist (q a) (q b) = 1 := by
    have : dist (q a) (q b) = dist (p a + t • v) (p b) := by simp [q, ha, hbA]
    rw [this]
    exact hmin.symm.trans ht
  have habne : a ≠ b := fun h => hbA (h ▸ ha)
  have hbad := hA a ha b hb
  rw [ssubset_iff_of_subset]
  · rcases lt_or_gt_of_ne habne with h | h
    · refine ⟨(a,b),mem_pairsL.mpr ⟨h,?_⟩,fun hh => not_le.mpr hbad (mem_pairsL.mp hh).2⟩
      simp only [hnew]
      linarith
    · refine ⟨(b,a),mem_pairsL.mpr ⟨h,?_⟩,fun hh => ?_⟩
      · simp only [dist_comm (q b), hnew]
        linarith
      · have := (mem_pairsL.mp hh).2
        simp only [dist_comm (p b)] at this
        exact not_le.mpr hbad this
  · intro x hx
    obtain ⟨h1,h2⟩ := mem_pairsL.mp hx
    exact mem_pairsL.mpr ⟨h1,by rw [hq _ _ (hold _ _ h2)]; exact h2⟩

/-- A bound for connected short graphs holds for all of them, and equality forces connectedness. -/
theorem merge_bound {δ : ℝ} (hδ : 0 ≤ δ) {f : ℕ}
    (h : ∀ p : Fin n → E d, SepL p → ShortConn δ p → (pairsL δ p).card ≤ f) :
    ∀ p : Fin n → E d, SepL p → (pairsL δ p).card ≤ f ∧ (f ≤ (pairsL δ p).card → ShortConn δ p) := by
  have key : ∀ k : ℕ, ∀ p : Fin n → E d, SepL p →
      Fintype.card (Fin n × Fin n) - (pairsL δ p).card = k → (pairsL δ p).card ≤ f := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro p hp hk
      by_cases hc : ShortConn δ p
      · exact h p hp hc
      · obtain ⟨q,hq,hlt⟩ := merge hδ hp hc
        have hle : (pairsL δ q).card ≤ Fintype.card (Fin n × Fin n) := card_le_univ _
        exact hlt.le.trans (ih _ (by omega) q hq rfl)
  intro p hp
  refine ⟨key _ p hp rfl,fun hf => ?_⟩
  by_contra hc
  obtain ⟨q,hq,hlt⟩ := merge hδ hp hc
  have := key _ q hq rfl
  omega

/-- A connected short graph has bounded diameter. -/
theorem ShortConn.bounded {δ : ℝ} (hδ : δ ≤ 3) {p : Fin n → E d} (hc : ShortConn δ p) (o i : Fin n) :
    dist (p i) (p o) ≤ 2 * n := by
  by_contra! hi
  let A : ℕ → Finset (Fin n) := fun k => univ.filter fun j => dist (p j) (p o) ≤ 2 * k
  have hA : ∀ k : ℕ, k ≤ n → k + 1 ≤ (A k).card := by
    intro k
    induction k with
    | zero =>
      intro _
      exact card_pos.mpr ⟨o,by simp [A]⟩
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      obtain ⟨a,ha,b,hb,hab⟩ := hc (A k) (card_pos.mp (by omega)) ⟨i,by
        simp only [A, mem_compl, mem_filter, mem_univ, true_and, not_le]
        have : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
        linarith⟩
      have h2 : dist (p a) (p b) ≤ 2 := by
        nlinarith [dist_nonneg (x := p a) (y := p b)]
      simp only [A, mem_compl, mem_filter, mem_univ, true_and, not_le] at ha hb
      have h3 : A k ⊂ A (k+1) := by
        rw [ssubset_iff_of_subset]
        · refine ⟨b,?_,?_⟩
          · simp only [A, mem_filter, mem_univ, true_and]
            have := dist_triangle (p b) (p a) (p o)
            rw [dist_comm (p b) (p a)] at this
            push_cast
            linarith
          · simp only [A, mem_filter, mem_univ, true_and, not_le]
            exact hb
        · intro x hx
          simp only [A, mem_filter, mem_univ, true_and] at hx ⊢
          push_cast
          linarith
      have := card_lt_card h3
      omega
  have h1 := hA n le_rfl
  have h2 := card_le_univ (A n)
  rw [Fintype.card_fin] at h2
  omega

#print axioms merge_bound
#print axioms ShortConn.bounded
#print axioms SepL.contacts

end ContactProofs.PaperA
