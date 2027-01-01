/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Balance

/-! # Next values §2, the support lemma

The two alternatives include their spectral information. The kernel
alternative also gives the two connected sets after *any* singleton
stripping sequence, including the empty sequence. -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {d : ℕ} {X Y S P Q : Finset (E d)} {f : E d → ℝ} {c : ℝ}

/-- The common exterior neighbourhood and the coupled/uncoupled test. -/
structure PairOption (X S P Q : Finset (E d)) : Prop where
  left : P ⊆ S
  right : Q ⊆ S
  disj : Disjoint P Q
  connectedLeft : Linked P
  connectedRight : Linked Q
  sizeLeft : 2 ≤ P.card
  sizeRight : 2 ≤ Q.card
  same : ∀ x ∈ X, x ∉ P → x ∉ Q → (Hits x P ↔ Hits x Q)
  spectral :
    (Crosses P Q ∧ Supercritical (N P) univ ∧ Supercritical (N Q) univ) ∨
    (¬ Crosses P Q ∧ Critical (N P) univ ∧ Critical (N Q) univ ∧
      ∃ o, Balanced P o ∧ Balanced Q o)

/-- The sign argument for any nonzero zero-sum kernel vector. -/
theorem sign_pair (hs : Separated X) (h : Dependence X S f 0) :
    ∃ P Q, PairOption X S P Q := by
  have hneg := h.neg
  rw [neg_zero] at hneg
  have hr : ∀ x ∈ X, row X f x ≤ 0 := fun x hx => (h.rows x hx).le
  have hr' : ∀ x ∈ X, row X (-f) x ≤ 0 := fun x hx => (hneg.rows x hx).le
  by_cases he : Crosses (positives X f) (positives X (-f))
  · obtain ⟨p,hp⟩ := coupled_side hs h.rows he
    obtain ⟨q,hq⟩ := coupled_side hs hneg.rows (by rw [neg_neg]; exact he.symm)
    refine ⟨_, _, positives_sub h, positives_sub hneg, sign_disjoint X f,
      p.part.linked, q.part.linked, p.two hs hr, q.two hs hr', ?_, Or.inl ⟨he,hp,hq⟩⟩
    intro x hx ha hb
    have hz := (off_sign hx ha).antisymm (off_sign_neg hx hb)
    constructor
    · intro hit
      apply exterior hs hx (show (-f) x = 0 by simp [hz]) (hr' x hx)
      exact Or.inr (by rw [neg_neg]; exact hit)
    · exact fun hit => exterior hs hx hz (hr x hx) (.inr hit)
  · obtain ⟨a,ha,ha'⟩ := h.pos
    obtain ⟨b,hb,hb'⟩ := hneg.pos
    obtain ⟨P,hp,_⟩ := part_at (show a ∈ positives X f from mem_filter.mpr ⟨ha,ha'⟩)
    obtain ⟨Q,hq,_⟩ := part_at (show b ∈ positives X (-f) from mem_filter.mpr ⟨hb,hb'⟩)
    have p : Side X f P := ⟨hp⟩
    have q : Side X (-f) Q := ⟨hq⟩
    have hd : Disjoint P Q := (sign_disjoint X f).mono hp.sub hq.sub
    have hc : ¬ Crosses P Q := by
      rintro ⟨x,hx,y,hy,hxy⟩
      exact he ⟨x,hp.sub hx,y,hq.sub hy,hxy⟩
    obtain ⟨o,ho⟩ := p.balance hs h.rows he
    obtain ⟨o',ho'⟩ := q.balance hs hneg.rows
      (by rw [neg_neg]; exact fun e => he e.symm)
    have heq := ho.same ho' hs p.sub q.sub hd hc
    subst o'
    refine ⟨P,Q,hp.sub.trans (positives_sub h),hq.sub.trans (positives_sub hneg),
      hd,hp.linked,hq.linked,p.two hs hr,q.two hs hr',?_,
      Or.inr ⟨hc,ho.critical,ho'.critical,o,ho,ho'⟩⟩
    intro x hx hn hn'
    exact (ho.hits_iff hs p.sub hx hn).trans (ho'.hits_iff hs q.sub hx hn').symm

/-- Alternative 1. A component in the induced graph meets every outside row. -/
def Dominating (X Y : Finset (E d)) : Prop :=
  ∃ P, Part Y P ∧ 2 ≤ P.card ∧ Supercritical (N P) univ ∧
    ∀ x ∈ X, x ∉ Y → Hits x P

/-- Alternative 2. The matrix equation is on the full configuration. -/
def KernelOption (X Y : Finset (E d)) : Prop :=
  ∃ u : X → ℝ, u ≠ 0 ∧ (∑ i, u i) = 0 ∧ (1 - N X) *ᵥ u = 0 ∧
    (∀ i : X, i.val ∉ Y → u i = 0) ∧
    ∀ S, Strips X Y S →
      (∀ i : X, i.val ∉ S → u i = 0) ∧ ∃ P Q, PairOption X S P Q

theorem kernel_option (hs : Separated X) (hy : Y ⊆ X) (h : Dependence X Y f 0) :
    KernelOption X Y := by
  refine ⟨fun i => f i.val, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨a,ha,hne⟩ := h.nonzero
    exact fun he => hne (congrFun he ⟨a,ha⟩)
  · simpa only [← X.sum_attach f, attach_eq_univ] using h.total
  · funext i
    rw [← row_matrix]
    exact h.rows _ i.property
  · exact fun i hi => Classical.byContradiction fun hn => hi (h.lives _ i.property hn)
  · intro S he
    have hl := he.preserves hy h.lives h.rows
    exact ⟨fun i hi => Classical.byContradiction fun hn => hi (hl _ i.property hn),
      sign_pair hs (show Dependence X S f 0 from ⟨hl,h.nonzero,h.total,h.rows⟩)⟩

theorem dominating (hs : Separated X) (hy : Y ⊆ X) (h : Dependence X Y f c)
    (hc : c < 0) : Dominating X Y := by
  obtain ⟨a,ha,hp⟩ := h.pos
  have ha' : a ∈ positives X f := mem_filter.mpr ⟨ha,hp⟩
  obtain ⟨P,hP,hx⟩ := part_at ha'
  have s : Side X f P := ⟨hP⟩
  have hr : ∀ x ∈ X, row X f x ≤ 0 := fun x hx => (h.rows x hx).trans_le hc.le
  have hh := s.heavy hs hr hx ((s.row_le hs hx).trans_lt ((h.rows a ha).trans_lt hc))
  have hwhole := s.whole hs hr hh
  let i : Y := ⟨a,positives_sub h ha'⟩
  let C := piece (N Y) i
  have hsub : P ⊆ partPoints C := hP.linked.subset_piece
    (hP.sub.trans (positives_sub h)) (i := i) hx
  obtain ⟨u,_,hu⟩ := hh
  refine ⟨partPoints C, ⟨C,piece_mem _ _,rfl⟩, (s.two hs hr).trans (card_le_card hsub),
    ⟨fun j => atPoint u j.val, fun j hj => (hj (mem_univ j)).elim, ?_⟩, ?_⟩
  · rwa [extend_energy hsub]
  · intro x hx hn
    have hz : f x = 0 := Classical.byContradiction fun he => hn (h.lives x hx he)
    obtain ⟨y,hy',he⟩ := exterior hs hx hz (hr x hx) (.inl ((h.rows x hx).trans_lt hc))
    exact ⟨y,hsub (hwhole ▸ hy'),he⟩

/-- Next values §2, support lemma at d+2 (and any larger size). -/
theorem support (hs : Separated X) (hy : Y ⊆ X) (hn : d + 2 ≤ Y.card) :
    Dominating X Y ∨ KernelOption X Y := by
  obtain ⟨f,c,h,hc⟩ := affine_rows hy hn
  rcases hc.eq_or_lt with rfl | hlt
  · exact Or.inr (kernel_option hs hy h)
  · exact Or.inl (dominating hs hy h hlt)

/-- Next values §2, the unconditional kernel alternative at d+3. -/
theorem support_plus (hs : Separated X) (hy : Y ⊆ X) (hn : d + 3 ≤ Y.card) :
    KernelOption X Y := by
  obtain ⟨f,h⟩ := zero_rows hy hn
  exact kernel_option hs hy h

theorem support_pair (hs : Separated X) (hy : Y ⊆ X) (hn : d + 3 ≤ Y.card) :
    ∃ P Q, PairOption X Y P Q := by
  obtain ⟨_,_,_,_,_,h⟩ := support_plus hs hy hn
  exact (h Y .refl).2

#print axioms sign_pair
#print axioms support
#print axioms support_plus

end ContactProofs.Next
