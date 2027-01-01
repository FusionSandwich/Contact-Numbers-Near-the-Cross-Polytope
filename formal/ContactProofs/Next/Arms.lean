/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Section

/-! # Eleven §2, the spare edge on the seven-point sphere -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next.SectionData
open PaperA

variable {S Z : Points} {x a b d p q r t : E 4}

theorem Arm.mem (ha : Arm Z x a p) : ({a,p} : Points) ⊆ Z :=
  insert_subset ha.miss (singleton_subset_iff.mpr ha.hit)

theorem Arm.size (ha : Arm Z x a p) : ({a,p} : Points).card = 2 := by
  have hn : a ≠ p := by
    intro he
    have := ha.edge
    norm_num [he] at this
  simp [hn]

theorem Apart.all (h : Apart a p b q) :
    ∀ y ∈ ({a,p} : Points), ∀ z ∈ ({b,q} : Points), dist y z = 1 := by
  intro y hy z hz
  simp only [mem_insert,mem_singleton] at hy hz
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

theorem Apart.disj (h : Apart a p b q) : Disjoint ({a,p} : Points) {b,q} := by
  refine disjoint_left.mpr fun z hz hz' => ?_
  have := h.all z hz z hz'
  simp at this

private theorem add_pair (ha : Arm Z x a p) {F : Points} (hd : Disjoint F {a,p}) :
    noncontacts F + 1 ≤ noncontacts (F ∪ {a,p}) := by
  have hsub : insert a (insert p F) ⊆ F ∪ {a,p} := by
    apply insert_subset (mem_union_right _ (by simp))
    exact insert_subset (mem_union_right _ (by simp)) subset_union_left
  have hn : a ∉ insert p F := by
    intro h
    rcases mem_insert.mp h with he | he
    · have := ha.edge
      norm_num [he] at this
    · exact disjoint_left.mp hd he (by simp)
  have ht := noncontacts_step hn ⟨p,mem_insert_self _ _,ha.edge.ne'⟩
  exact (Nat.add_le_add (noncontacts_mono (subset_insert p F)) le_rfl).trans (ht.trans (noncontacts_mono hsub))

def Avoids (t a p : E 4) : Prop := dist t a = 1 ∧ dist t p = 1

/-- Relabel the three pairs so the extra edge, if incident to the
seventh point, can only run to the first pair. -/
structure Layout (Z : Points) (x a p b q d r t : E 4) : Prop where
  one : Arm Z x a p
  two : Arm Z x b q
  three : Arm Z x d r
  ab : Apart a p b q
  ad : Apart a p d r
  bd : Apart b q d r
  inside : t ∈ Z
  hit : dist x t = 1
  cover : ∀ z ∈ Z, z = a ∨ z = p ∨ z = b ∨ z = q ∨ z = d ∨ z = r ∨ z = t
  tb : Avoids t b q
  td : Avoids t d r
  single : dist t p ≠ 1 → dist t a = 1
  different : t ≠ a
  distinct : t ≠ p

private theorem avoids_of_other {F : Points}
    (hu : ∀ y ∈ F, ∀ z ∈ F, dist t y ≠ 1 → dist t z ≠ 1 → y = z)
    (ha : ({a,p} : Points) ⊆ F) (hb : ({b,q} : Points) ⊆ F)
    (hd : Apart a p b q) (hn : ¬ Avoids t a p) : Avoids t b q := by
  have he : ∃ y ∈ ({a,p} : Points), dist t y ≠ 1 := by
    by_contra! h
    exact hn ⟨h a (by simp),h p (by simp)⟩
  obtain ⟨y,hy,he⟩ := he
  have hit (z : E 4) (hz : z ∈ ({b,q} : Points)) : dist t z = 1 := by
    by_contra hm
    have h := hu y (ha hy) z (hb hz) he hm
    exact disjoint_left.mp hd.disj hy (h.symm ▸ hz)
  exact ⟨hit _ (by simp),hit _ (by simp)⟩

set_option maxHeartbeats 800000 in
/-- Eleven §2. Three disjoint pairs occupy six sites. The last site can
miss at most one of those six, in the pair put first. -/
theorem layout (h : SectionData S Z) (hx : x ∈ S \ Z) :
    ∃ a p b q d r t, Layout Z x a p b q d r t := by
  obtain ⟨a,p,b,q,d,r,ha,hb,hd,ab,ad,bd⟩ := h.three_arms hx
  let A : Points := {a,p}
  let B : Points := {b,q}
  let D : Points := {d,r}
  let F := (A ∪ B) ∪ D
  have hdj : Disjoint (A ∪ B) D := disjoint_union_left.mpr ⟨ad.disj,bd.disj⟩
  have hf : F ⊆ Z := union_subset (union_subset ha.mem hb.mem) hd.mem
  have hfa : A ⊆ F := subset_union_left.trans subset_union_left
  have hfb : B ⊆ F := subset_union_right.trans subset_union_left
  have hfd : D ⊆ F := subset_union_right
  have hsize : F.card = 6 := by
    dsimp only [F,A,B,D]
    rw [card_union_of_disjoint hdj,card_union_of_disjoint ab.disj,ha.size,hb.size,hd.size]
  have hk : 3 ≤ noncontacts F := by
    have h1 : 1 ≤ noncontacts A := by
      have ht := add_pair ha (F := ∅) (by simp)
      rw [empty_union] at ht
      change 1 ≤ noncontacts {a,p}
      omega
    have h2 : noncontacts A + 1 ≤ noncontacts (A ∪ B) := add_pair hb ab.disj
    have h3 : noncontacts (A ∪ B) + 1 ≤ noncontacts F := add_pair hd hdj
    omega
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (Z \ F).card by
    rw [card_sdiff_of_subset hf,h.size,hsize]; decide)
  obtain ⟨ht,htf⟩ := mem_sdiff.mp ht
  have hall : insert t F = Z :=
    eq_of_subset_of_card_le (insert_subset ht hf)
      (by rw [card_insert_of_notMem htf,hsize,h.size])
  have hcost := noncontacts_insert htf
  rw [hall,h.edges] at hcost
  have hu (y : E 4) (hy : y ∈ F) (z : E 4) (hz : z ∈ F)
      (ey : dist t y ≠ 1) (ez : dist t z ≠ 1) : y = z :=
    card_le_one.mp (show (F.filter (fun v => dist t v ≠ 1)).card ≤ 1 from
      (show misses F t ≤ 1 by omega)) y (mem_filter.mpr ⟨hy,ey⟩) z (mem_filter.mpr ⟨hz,ez⟩)
  have hcov (z : E 4) (hz : z ∈ Z) : z = a ∨ z = p ∨ z = b ∨ z = q ∨ z = d ∨ z = r ∨ z = t := by
    rw [← hall] at hz
    simp only [F,A,B,D,mem_insert,mem_union,mem_singleton] at hz
    rw [or_comm] at hz
    simpa only [or_assoc] using hz
  have tne (z : E 4) (hz : z ∈ F) : t ≠ z := fun he => htf (he ▸ hz)
  have hxt : dist x t = 1 := by
    let M := Z.filter fun z => dist x z ≠ 1
    have hm : M.card = 3 := h.cost x hx
    have haa : a ∈ M := mem_filter.mpr ⟨ha.miss,ha.far.ne'⟩
    have hbb : b ∈ M := mem_filter.mpr ⟨hb.miss,hb.far.ne'⟩
    have hdd : d ∈ M := mem_filter.mpr ⟨hd.miss,hd.far.ne'⟩
    have hab : a ≠ b := by intro e; have := ab.1; simp [e] at this
    have had : a ≠ d := by intro e; have := ad.1; simp [e] at this
    have hbd : b ≠ d := by intro e; have := bd.1; simp [e] at this
    have hsub : M ⊆ F := by
      have eq : ({a,b,d} : Points) = M := eq_of_subset_of_card_le
        (insert_subset haa (insert_subset hbb (singleton_subset_iff.mpr hdd)))
        (by simp [hab,had,hbd,hm])
      rw [← eq]
      exact insert_subset (hfa (by simp [A])) (insert_subset (hfb (by simp [B]))
        (singleton_subset_iff.mpr (hfd (by simp [D]))))
    exact Classical.byContradiction fun no => htf (hsub (mem_filter.mpr ⟨ht,no⟩))
  have unique {u v : E 4} (arm : Arm Z x u v) (hs : ({u,v} : Points) ⊆ F)
      (hv : dist t v ≠ 1) : dist t u = 1 := by
    by_contra hn
    have he := hu u (hs (by simp)) v (hs (by simp)) hn hv
    have := arm.edge
    norm_num [he] at this
  by_cases htb : Avoids t b q
  · by_cases htd : Avoids t d r
    · exact ⟨a,p,b,q,d,r,t,ha,hb,hd,ab,ad,bd,ht,hxt,hcov,htb,htd,unique ha hfa,
        tne a (hfa (by simp [A])),tne p (hfa (by simp [A]))⟩
    · have hta := avoids_of_other hu hfd hfa ad.symm htd
      refine ⟨d,r,a,p,b,q,t,hd,ha,hb,ad.symm,bd.symm,ab,ht,hxt,?_,hta,htb,unique hd hfd,
        tne d (hfd (by simp [D])),tne r (hfd (by simp [D]))⟩
      intro z hz
      simpa only [or_assoc,or_left_comm,or_comm] using hcov z hz
  · have hta := avoids_of_other hu hfb hfa ab.symm htb
    have htd := avoids_of_other hu hfb hfd bd htb
    refine ⟨b,q,a,p,d,r,t,hb,ha,hd,ab.symm,bd,ad,ht,hxt,?_,hta,htd,unique hb hfb,
      tne b (hfb (by simp [B])),tne q (hfb (by simp [B]))⟩
    intro z hz
    simpa only [or_assoc,or_left_comm,or_comm] using hcov z hz

#print axioms layout
end ContactProofs.Next.SectionData
