/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FinalTrees

/-! # Cutting a retained tree between its two branch points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {T : Finset (E d)} {a b : E d}

theorem Linked.single (a : E d) : Linked ({a} : Finset (E d)) := by
  refine ⟨singleton_nonempty a,?_⟩
  rintro R ⟨y,hy,hyR⟩ hn
  rw [mem_singleton] at hy
  subst y
  exact (hn (singleton_subset_iff.mpr hyR)).elim

theorem Linked.grow {A : Finset (E d)} (h : Linked A) {p q : E d} (hp : p ∈ A)
    (hd : 1 < dist p q) : Linked (insert q A) := by
  refine ⟨⟨p,mem_insert_of_mem hp⟩,?_⟩
  rintro R ⟨y,hy,hyR⟩ hn
  by_cases hA : A ⊆ R
  · have hq : q ∉ R := fun hq => hn (insert_subset hq hA)
    exact ⟨q,mem_insert_self _ _,hq,p,mem_insert_of_mem hp,hA hp,by rwa [dist_comm]⟩
  by_cases hm : ∃ z ∈ A, z ∈ R
  · obtain ⟨x,hx,hxR,z,hz,hzR,hh⟩ := h.2 R hm hA
    exact ⟨x,mem_insert_of_mem hx,hxR,z,mem_insert_of_mem hz,hzR,hh⟩
  push Not at hm
  have hyq : y = q := (mem_insert.mp hy).resolve_right fun h => hm y h hyR
  subst y
  exact ⟨p,mem_insert_of_mem hp,hm p hp,q,mem_insert_self _ _,hyR,hd⟩

/-- A connected tree has a one-edge cut separating any two vertices. -/
theorem tree_cut (hs : Separated T) (hl : Linked T) (ht : T.card = noncontacts T + 1)
    (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b) :
    ∃ A ⊆ T, a ∈ A ∧ b ∉ A ∧ A.card = noncontacts A + 1 ∧ misses A b = 1 ∧
      ∀ p ∈ A, ∀ q ∈ T, q ∉ A → dist p q ≠ 1 → q = b := by
  let L := (T.erase b).powerset.filter fun A => a ∈ A ∧ Linked A
  have hL : L.Nonempty := ⟨{a},mem_filter.mpr ⟨mem_powerset.mpr
    (singleton_subset_iff.mpr (mem_erase.mpr ⟨hne,ha⟩)),mem_singleton_self a,Linked.single a⟩⟩
  obtain ⟨A,hA,hmax⟩ := exists_max_image L card hL
  obtain ⟨hp,haA,hAl⟩ := mem_filter.mp hA
  have hAe := mem_powerset.mp hp
  have hAT := hAe.trans (erase_subset b T)
  have hbA : b ∉ A := fun h => (mem_erase.mp (hAe h)).1 rfl
  have hc (p) (hp : p ∈ A) (q) (hq : q ∈ T) (hqA : q ∉ A) (hd : dist p q ≠ 1) : q = b := by
    by_contra hqb
    have hlt : 1 < dist p q := lt_of_le_of_ne
      (hs (hAT hp) hq (fun h => hqA (h ▸ hp))) (Ne.symm hd)
    have hh := hmax (insert q A) (mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (mem_erase.mpr ⟨hqb,hq⟩) hAe),mem_insert_of_mem haA,hAl.grow hp hlt⟩)
    rw [card_insert_of_notMem hqA] at hh
    omega
  have h1 : 1 ≤ misses A b := by
    obtain ⟨x,hx,hxA,y,_,hyA,hd⟩ := hl.2 A ⟨a,ha,haA⟩ (fun h => hbA (h hb))
    have hxb := hc y hyA x hx hxA (by rw [dist_comm]; exact hd.ne')
    subst x
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hyA,hd.ne'⟩⟩
  have h2 := hAl.tree_bound
  have h3 := hl.cycle_mono (insert_subset hb hAT) ⟨b,mem_insert_self _ _⟩
  rw [noncontacts_insert hbA,card_insert_of_notMem hbA] at h3
  exact ⟨A,hAT,haA,hbA,by omega,by omega,hc⟩

/-- An attachment to a connected set has its foot in that set. -/
theorem BlockFamily.project_mem {S U : Finset (E d)} {D : E d → Finset (E d)}
    (F : BlockFamily S U D) (hl : Linked T) (hu : T ⊆ U) (hm : (T ∩ central S D).Nonempty)
    {x : E d} (hx : x ∈ T) : F.project x ∈ T ∩ central S D := by
  refine mem_inter.mpr ⟨?_,(F.project_spec (hu hx)).1⟩
  let R := T.filter fun y => F.project y = F.project x
  by_cases h : T ⊆ R
  · obtain ⟨y,hy⟩ := hm
    obtain ⟨hyt,hyb⟩ := mem_inter.mp hy
    have he := (mem_filter.mp (h hyt)).2
    rw [F.project_self hyb] at he
    exact he ▸ hyt
  obtain ⟨u,huT,huR,v,hvT,hvR,he⟩ := hl.2 R ⟨x,hx,mem_filter.mpr ⟨hx,rfl⟩⟩ h
  have hv := (mem_filter.mp hvR).2
  have hne : F.project v ≠ F.project u :=
    fun h => huR (mem_filter.mpr ⟨huT,h.symm.trans hv⟩)
  have hproj := F.crossing (hu hvT) (hu huT) (by rwa [dist_comm]) hne
  rwa [← hv,← hproj]

namespace TreeStage
variable {Z S U : Finset (E d)} {C : Finset Z} {D : E d → Finset (E d)} {c : E d}

/-- Two outsiders attach on either side of the cut. -/
theorem cut (H : TreeStage Z S U D c)
    (he : noncontacts (central S D) + 3 ≤ (central S D).card + 2*(S \ Z).card)
    (hm : (S \ Z).card = 4)
    (hu : ∀ y ∈ central S D, (neighbors (central S D) y).card ≤ 3)
    (hc : C ∈ criticalParts (N Z)) :
    ∃ A B : Finset Z, ∃ a ∈ A, ∃ b ∈ B, Disjoint A B ∧ A ∪ B = C ∧
      (∀ i ∈ A, ∀ j ∈ B, dist i.val j.val ≠ 1 → i = a ∧ j = b) ∧
      ((S \ Z).filter fun x => ∃ i ∈ A, dist x i.val ≠ 1).card = 2 := by
  let P := central S D
  let T := branchSet P C
  let F := H.del.family
  have hd := H.branch_degrees he (by omega) hu hc
  have hT : T.card = noncontacts T + 1 := H.tree he hc
  have hTl : Linked T := H.branch_linked hc
  have hTs : Separated T := separated_subset H.del.central_sep inter_subset_right
  obtain ⟨a,b,hab,hL⟩ := card_eq_two.mp (show (T.filter fun x =>
    (neighbors P x).card = 3).card = 2 from
    Nat.add_right_cancel (m := 2) (hd.1.trans hm))
  have ha := mem_filter.mp (show a ∈ T.filter fun x => (neighbors P x).card = 3 by simp [hL])
  have hb := mem_filter.mp (show b ∈ T.filter fun x => (neighbors P x).card = 3 by simp [hL])
  obtain ⟨K,hKT,haK,hbK,hK,hmb,hcr⟩ := tree_cut hTs hTl hT ha.1 hb.1 hab
  have hTC : T ⊆ partPoints C := inter_subset_left
  have hCU : partPoints C ⊆ U :=
    H.del.root.intact H.del.sep H.sep hc ((partPoints_subset C).trans H.sub)
  have hproj {x} (hx : x ∈ partPoints C) : F.project x ∈ T :=
    F.project_mem (component_linked (mem_filter.mp hc).1) hCU ⟨a,ha.1⟩ hx
  -- the unique end of the crossing edge
  obtain ⟨e,heK⟩ := card_eq_one.mp hmb
  have heK' := mem_filter.mp (show e ∈ K.filter fun y => dist b y ≠ 1 by rw [heK]; simp)
  have hKZ : K ⊆ Z := (hKT.trans hTC).trans (partPoints_subset C)
  have hbZ : b ∈ Z := partPoints_subset C (hTC hb.1)
  let A := C.filter fun i => F.project i.val ∈ K
  let B := C.filter fun i => F.project i.val ∉ K
  have hself {x} (hx : x ∈ T) : F.project x = x := F.project_self (mem_inter.mp hx).2
  let e' : Z := ⟨e,hKZ heK'.1⟩
  let b' : Z := ⟨b,hbZ⟩
  have heC : e' ∈ C := (mem_partPoints e').mp (hTC (hKT heK'.1))
  have hbC : b' ∈ C := (mem_partPoints b').mp (hTC hb.1)
  refine ⟨A,B,e',mem_filter.mpr ⟨heC,by rw [hself (hKT heK'.1)]; exact heK'.1⟩,
    b',mem_filter.mpr ⟨hbC,by rw [hself hb.1]; exact hbK⟩,
    disjoint_filter_filter_not _ _ _,filter_union_filter_not_eq _ _,?_,?_⟩
  · intro i hi j hj hij
    obtain ⟨hiC,hiK⟩ := mem_filter.mp hi
    obtain ⟨hjC,hjK⟩ := mem_filter.mp hj
    have hiP := (mem_partPoints i).mpr hiC
    have hjP := (mem_partPoints j).mpr hjC
    have hne : F.project i.val ≠ F.project j.val := fun h => hjK (h ▸ hiK)
    have hij' : i.val ≠ j.val := fun h => hne (by rw [h])
    have hlt : 1 < dist i.val j.val :=
      lt_of_le_of_ne (H.sep i.property j.property hij') (Ne.symm hij)
    have h1 := F.crossing (hCU hiP) (hCU hjP) hlt hne
    have h2 := F.crossing (hCU hjP) (hCU hiP) (by rwa [dist_comm]) hne.symm
    rw [← h1] at hiK
    rw [← h2] at hjK
    have hjT : j.val ∈ T := h2 ▸ hproj hjP
    have hjb := hcr _ hiK _ hjT hjK hij
    have hie : i.val ∈ K.filter fun y => dist b y ≠ 1 :=
      mem_filter.mpr ⟨hiK,by rw [dist_comm,← hjb]; exact hij⟩
    rw [heK,mem_singleton] at hie
    exact ⟨Subtype.ext hie,Subtype.ext hjb⟩
  -- count the attachments on this side
  have hfil : (S \ Z).filter (fun x => ∃ i ∈ A, dist x i.val ≠ 1) =
      (S \ Z).filter fun x => ∃ y ∈ K, dist x y ≠ 1 := by
    refine filter_congr fun x hx => ⟨?_,?_⟩
    · rintro ⟨i,hi,hxi⟩
      obtain ⟨hiC,hiK⟩ := mem_filter.mp hi
      have hP := H.retained hx hc ((mem_partPoints i).mpr hiC) hxi
      rw [F.project_self hP] at hiK
      exact ⟨_,hiK,hxi⟩
    · rintro ⟨y,hy,hxy⟩
      have hyC := hTC (hKT hy)
      refine ⟨⟨y,hKZ hy⟩,mem_filter.mpr ⟨(mem_partPoints ⟨y,hKZ hy⟩).mp hyC,?_⟩,hxy⟩
      rw [hself (hKT hy)]
      exact hy
  rw [hfil]
  have hone (x) (hx : x ∈ S \ Z) : (∑ y ∈ K, if dist x y ≠ 1 then (1:ℕ) else 0) =
      if ∃ y ∈ K, dist x y ≠ 1 then 1 else 0 := by
    have hh : misses T x = 1 := H.single_miss he hx hc
    have hle := misses_mono hKT x
    rw [← sum_filter,sum_const,smul_eq_mul,mul_one]
    change misses K x = _
    split_ifs with h
    · obtain ⟨y,hy,h⟩ := h
      have : 0 < misses K x := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,h⟩⟩
      omega
    · push Not at h
      exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun y hy => by simp [h y hy])
  have hnb (x) (hx : x ∈ K) : (neighbors T x).card =
      (neighbors K x).card + if dist b x ≠ 1 then 1 else 0 := by
    have hsplit : neighbors T x = neighbors K x ∪ if dist b x ≠ 1 then {b} else ∅ := by
      ext y
      rw [mem_union,neighbor_mem,neighbor_mem]
      constructor
      · rintro ⟨hy,hxy⟩
        by_cases hyK : y ∈ K
        · exact Or.inl ⟨hyK,hxy⟩
        have := hcr x hx y hy hyK hxy.ne'
        subst y
        right
        rw [if_pos (by rw [dist_comm]; exact hxy.ne')]
        exact mem_singleton_self _
      · rintro (⟨h,h'⟩|h)
        · exact ⟨hKT h,h'⟩
        split_ifs at h with hh
        · rw [mem_singleton] at h
          subst y
          refine ⟨hb.1,?_⟩
          rw [dist_comm]
          exact lt_of_le_of_ne (hTs hb.1 (hKT hx) (fun e => hbK (e ▸ hx))) (Ne.symm hh)
        · simp at h
    rw [hsplit,card_union_of_disjoint]
    · split_ifs <;> simp
    · split_ifs
      · exact disjoint_singleton_right.mpr fun h => hbK (neighbor_mem.mp h).1
      · exact disjoint_empty_right _
  have hsum : (∑ x ∈ K, (neighbors P x).card) = 2*noncontacts K + 1 +
      ∑ x ∈ S \ Z, if ∃ y ∈ K, dist x y ≠ 1 then 1 else 0 := by
    calc
      _ = ∑ x ∈ K, (((neighbors K x).card + if dist b x ≠ 1 then 1 else 0) +
          ∑ y ∈ S \ Z, if dist y x ≠ 1 then 1 else 0) := sum_congr rfl fun x hx => by
        rw [← hnb x hx]
        exact H.split_degree hc (hKT hx)
      _ = _ := by
        rw [sum_add_distrib,sum_add_distrib,degree_handshake (separated_subset hTs hKT),sum_comm,
          sum_congr rfl hone]
        have : (∑ x ∈ K, if dist b x ≠ 1 then (1:ℕ) else 0) = 1 := by
          rw [← sum_filter,sum_const,smul_eq_mul,mul_one]; exact hmb
        rw [this]
  have hdeg : (∑ x ∈ K, (neighbors P x).card) = 2*K.card + 1 := by
    have hh : ∀ x ∈ K, (neighbors P x).card = 2 + if x = a then 1 else 0 := by
      intro x hx
      by_cases hxa : x = a
      · subst x; rw [if_pos rfl]; exact ha.2
      rw [if_neg hxa]
      refine (hd.2 x (hKT hx)).resolve_right fun h => ?_
      have : x ∈ T.filter fun x => (neighbors P x).card = 3 := mem_filter.mpr ⟨hKT hx,h⟩
      rw [hL,mem_insert,mem_singleton] at this
      exact this.elim hxa fun e => hbK (e ▸ hx)
    rw [sum_congr rfl hh,sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq' K a,if_pos haK]
    omega
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at hsum
  omega

end TreeStage
#print axioms TreeStage.cut

end ContactProofs.PaperA
