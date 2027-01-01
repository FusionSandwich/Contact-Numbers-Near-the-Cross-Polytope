/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.SixLevels
import ContactProofs.PaperA.FiveDegree
import ContactProofs.PaperA.FiveExtend
import ContactProofs.PaperA.FiveThirteen
import ContactProofs.PaperA.Stability

/-! # The unique maximizer for thirteen points in dimension five

Theorem `th:fiveall`: up to congruence the maximizer is the exception with the last row of the
table adjoined; exactly one deletion leaves a maximizing twelve-point set; the contact framework
is infinitesimally rigid; and the maximum is stable. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {X : Finset (E 5)}

/-- The thirteen points of the table. -/
def extended : Finset (E 5) := exceptionSet (id : Fin 13 → Fin 13)

theorem extended_spec : extended.card = 13 ∧ Separated extended ∧ contacts extended = 57 := by
  have h := exception_spec (f := id) Function.injective_id
  rw [raw_thirteen] at h
  exact h

theorem extended_eq : extended = insert (exceptionPoint 12) exceptional := by
  ext y
  simp only [extended,exceptional,exceptionSet,mem_insert,mem_image,mem_univ,true_and,id]
  constructor
  · rintro ⟨i,rfl⟩
    refine Fin.lastCases (Or.inl rfl) (fun i => Or.inr ⟨i,rfl⟩) i
  · rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨12,rfl⟩
    · exact ⟨_,rfl⟩

theorem last_fresh : exceptionPoint 12 ∉ exceptional := by
  intro h
  obtain ⟨i,-,hi⟩ := mem_image.mp h
  have h1 := exception_sep i.castSucc 12 (by
    intro h
    have := congrArg Fin.val h
    have h2 := i.isLt
    change i.val = 12 at this
    omega)
  rw [hi,dist_self] at h1
  norm_num at h1

theorem contacts_erase' {x : E 5} (hx : x ∈ X) :
    contacts X = contacts (X.erase x) + degree X x := by
  have h := contacts_insert (notMem_erase x X)
  rw [insert_erase hx] at h
  rw [h]
  congr 1
  unfold degree
  congr 1
  ext y
  simp only [mem_filter,mem_erase]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun h' => ?_,h.1⟩,h.2⟩⟩
  have := h.2
  rw [h',dist_self] at this
  norm_num at this

theorem noncontacts_erase {x : E 5} (hX : Separated X) (hx : x ∈ X) :
    noncontacts X = noncontacts (X.erase x) + (neighbors X x).card := by
  have h := noncontacts_insert (notMem_erase x X)
  rw [insert_erase hx] at h
  rw [h]
  congr 1
  unfold misses neighbors
  congr 1
  ext y
  simp only [mem_filter,mem_erase]
  constructor
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨h2,lt_of_le_of_ne (hX hx h2 h1.symm) h3.symm⟩
  · rintro ⟨h1,h2⟩
    refine ⟨⟨fun h => ?_,h1⟩,h2.ne'⟩
    rw [h,dist_self] at h2
    norm_num at h2

/-- A maximizer is the exception and one more point. -/
theorem five_split (hn : X.card = 13) (hX : Separated X) (hc : contacts X = 57) :
    ∃ x ∈ X, Congruent exceptional (X.erase x) := by
  have he : noncontacts X = 21 := by
    rw [noncontacts,hn,hc]; decide
  have hno : ¬ ContainsCross X := by
    rintro ⟨f,hf⟩
    have ho : ¬ Values.OddSquare 5 := by
      rintro ⟨m,hm,h⟩
      nlinarith
    have h : noncontacts X = (3+1)*5+(3-1) :=
      (many_survivors (j := 3) (by decide) hn hX ho f hf (by omega)).1
    omega
  obtain ⟨x,hx,h5⟩ := five_degree_of Search.small13 hn hX he.le hno
  refine ⟨x,hx,?_⟩
  have hd := noncontacts_erase hX hx
  have hn' : (X.erase x).card = 2*5+2 := by rw [card_erase_of_mem hx,hn]
  rcases containment 5 (by decide) _ hn' (separated_subset hX (erase_subset x X)) (by omega)
    with h | h
  · obtain ⟨f,hf⟩ := h
    exact (hno ⟨f,hf.trans (erase_subset _ _)⟩).elim
  · exact h.2

theorem five_unique : (X.card = 13 ∧ Separated X ∧ contacts X = 57) ↔ Congruent extended X := by
  constructor
  · rintro ⟨hn,hX,hc⟩
    obtain ⟨x,hx,f,hf⟩ := five_split hn hX hc
    have hfx : f (f.symm x) = x := f.apply_symm_apply x
    have hdist (y : E 5) : dist (f.symm x) y = dist x (f y) := by
      rw [← f.isometry.dist_eq,hfx]
    have hsep : ∀ y ∈ exceptional, 1 ≤ dist (f.symm x) y := fun y hy => by
      have h1 : f y ∈ X.erase x := hf ▸ mem_image_of_mem f hy
      rw [hdist]
      exact hX hx (mem_of_mem_erase h1) (ne_of_mem_erase h1).symm
    have hdeg : contacts (insert (f.symm x) exceptional) = 57 := by
      rw [← contacts_isometry _ f,image_insert,hf,hfx,insert_erase hx,hc]
    rw [contacts_insert (fresh hsep),exceptional_spec.2.2] at hdeg
    obtain ⟨g,hg,hg'⟩ := seven_unique hsep (by omega)
    refine ⟨g.symm.trans f,?_⟩
    have h1 : extended = (insert (f.symm x) exceptional).image g := by
      rw [extended_eq,image_insert,hg,hg']
    rw [h1,image_image]
    have : (g.symm.trans f) ∘ g = f := by funext y; simp
    rw [this,image_insert,hf,hfx,insert_erase hx]
  · rintro ⟨f,rfl⟩
    refine ⟨by rw [card_image_of_injective _ f.injective,extended_spec.1],?_,
      by rw [contacts_isometry,extended_spec.2.2]⟩
    intro a ha b hb hab
    obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
    obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
    rw [f.isometry.dist_eq]
    exact extended_spec.2.1 ha' hb' fun h => hab (h ▸ rfl)

theorem raw_seven : ∀ i : Fin 13, (univ.filter fun j => rawSq i j = 200).card = 7 ↔ i = 12 := by
  decide +kernel

theorem extended_label (i : Fin 13) : degree extended (exceptionPoint i) =
    (univ.filter fun j => rawSq i j = 200).card := by
  have hinj : Function.Injective exceptionPoint := (image_packing exception_sep).1
  have h : (extended.filter fun y => dist (exceptionPoint i) y = 1) =
      (univ.filter fun j => rawSq i j = 200).image exceptionPoint := by
    rw [extended,exceptionSet,filter_image]
    exact congrArg (Finset.image _) (filter_congr fun j _ => exception_contact i j)
  rw [degree,h,card_image_of_injective _ hinj]

theorem extended_deletion : ∃! x, x ∈ extended ∧ contacts (extended.erase x) = 50 := by
  have key (i : Fin 13) : contacts (extended.erase (exceptionPoint i)) = 50 ↔ i = 12 := by
    have h := contacts_erase' (X := extended) (x := exceptionPoint i)
      (mem_image_of_mem _ (mem_univ i))
    rw [extended_spec.2.2,extended_label] at h
    rw [← raw_seven i]
    omega
  refine ⟨exceptionPoint 12,⟨mem_image_of_mem _ (mem_univ (12 : Fin 13)),(key 12).mpr rfl⟩,?_⟩
  rintro y ⟨hy,h⟩
  obtain ⟨i,-,rfl⟩ := mem_image.mp hy
  rw [(key i).mp h]
  rfl

theorem extended_rigid : Rigid extended := by
  intro v hv
  have hsub : exceptional ⊆ extended := by rw [extended_eq]; exact subset_insert _ _
  obtain ⟨b,W,hW,hb⟩ := exceptional_rigid v fun x hx y hy => hv x (hsub hx) y (hsub hy)
  refine ⟨b,W,hW,fun x hx => ?_⟩
  rw [extended_eq] at hx
  rcases mem_insert.mp hx with rfl | hx
  swap
  · exact hb x hx
  have hm := hv.sub_trivial b W hW
  set u := v (exceptionPoint 12) - (b + W (exceptionPoint 12)) with hu
  have h (j : Fin 12) (hj : rawSq 12 j.castSucc = 200) :
      ∑ k, ((exceptionRows 12 k : ℝ) - exceptionRows j.castSucc k)*u k = 0 := by
    have hmem : exceptionPoint j.castSucc ∈ exceptional := mem_image_of_mem _ (mem_univ j)
    have h1 := hm (exceptionPoint 12) (mem_image_of_mem _ (mem_univ (12 : Fin 13))) _
      (hsub hmem) ((exception_contact _ _).mpr hj)
    beta_reduce at h1
    rw [← hu] at h1
    rw [hb _ hmem,sub_self,sub_zero,PiLp.inner_apply] at h1
    have h2 := congrArg (fun z => z * (10 * Real.sqrt 2)) h1
    simp only [zero_mul,sum_mul] at h2
    rw [← h2]
    refine sum_congr rfl fun k _ => ?_
    simp only [RCLike.inner_apply,conj_trivial,PiLp.sub_apply,exceptionPoint,site_apply]
    have : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  have h5 := h 5 (by decide)
  have h6 := h 10 (by decide)
  simp [exceptionRows,Fin.sum_univ_succ] at h0 h1 h2 h3 h4 h5 h6
  have : u = 0 := by
    ext k
    fin_cases k <;> simp <;> linarith
  exact sub_eq_zero.mp this

/-- Theorem `th:fiveall`. -/
theorem five_all :
    (∀ X : Finset (E 5), (X.card = 13 ∧ Separated X ∧ contacts X = 57) ↔ Congruent extended X) ∧
    (∀ X : Finset (E 5), X.card = 13 → Separated X → contacts X = 57 →
      (∃! x, x ∈ X ∧ contacts (X.erase x) = 50) ∧ Rigid X) ∧
    Stable 5 13 57 := by
  have hr : ∀ X : Finset (E 5), X.card = 13 → Separated X → contacts X = 57 → Rigid X :=
    fun X h1 h2 h3 => extended_rigid.congruent (five_unique.mp ⟨h1,h2,h3⟩)
  refine ⟨fun X => five_unique,fun X h1 h2 h3 => ⟨?_,hr X h1 h2 h3⟩,
    stable_of_rigid (n := 12) five_thirteen hr⟩
  obtain ⟨f,rfl⟩ := five_unique.mp ⟨h1,h2,h3⟩
  obtain ⟨x,⟨hx,hc⟩,hu⟩ := extended_deletion
  have he (y : E 5) : ((extended.image f).erase (f y)) = (extended.erase y).image f :=
    (image_erase f.injective _ _).symm
  refine ⟨f x,⟨mem_image_of_mem f hx,by rw [he,contacts_isometry,hc]⟩,?_⟩
  rintro y ⟨hy,h⟩
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  rw [he,contacts_isometry] at h
  rw [hu z ⟨hz,h⟩]

#print axioms five_all
end ContactProofs.PaperA
