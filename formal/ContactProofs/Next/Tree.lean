/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Count
import ContactProofs.Next.MissCounts
import ContactProofs.PaperA.Sphere
import ContactProofs.Next.Prereq.IndependentSide
import ContactProofs.Next.Rigidity
import ContactProofs.Next.Prereq.Growth

/-! # Eleven §5, the heavy tree and its four short sites -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {S U X T G : Points} {v u p q x y z a b : E 4}

theorem short_of_bound (hs : Separated X) (hx : x ∈ X) (hy : y ∈ X)
    (hne : x ≠ y) (hd : sqd x y ≤ 2) : Short x y :=
  ⟨by unfold sqd; nlinarith [hs hx hy hne],hd⟩

theorem Bad.short (bad : Bad X) (hx : x ∈ X) (hy : y ∈ X) (hne : x ≠ y)
    (mx : ¬ Mark X x) (my : ¬ Mark X y) : Short x y :=
  short_of_bound bad.sep hx hy hne (le_of_not_gt fun hd =>
    (bad.long_mark hx hy hd).elim mx my)

theorem two_of_sqd (hd : sqd x y = 2) : 1 < dist x y := by
  unfold sqd at hd
  nlinarith [dist_nonneg (x := x) (y := y)]

theorem no_triangle (hu : Linked U) (hn : U.card = 5) (he : noncontacts U ≤ 4)
    (hx : x ∈ U) (hy : y ∈ U) (hz : z ∈ U)
    (hxy : 1 < dist x y) (hxz : 1 < dist x z) (hyz : 1 < dist y z) : False := by
  have h : ({x,y,z} : Points) ⊆ U :=
    insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz))
  have ht := cycle_mono hu h ⟨x,mem_insert_self _ _⟩
  have nxy : x ≠ y := by rintro rfl; norm_num at hxy
  have nxz : x ≠ z := by rintro rfl; norm_num at hxz
  have nyz : y ≠ z := by rintro rfl; norm_num at hyz
  have hk : noncontacts {x,y,z} = 3 := by
    rw [noncontacts_insert (show x ∉ ({y,z} : Points) by simp [nxy,nxz]),
      noncontacts_insert (show y ∉ ({z} : Points) by simp [nyz])]
    have hh : noncontacts {z} = 0 := by simp [noncontacts,Values.edge_one]
    rw [hh, misses_insert x (show y ∉ ({z} : Points) by simp [nyz]),
      misses_singleton y z, misses_singleton x z,
      if_neg hxy.ne', if_neg hyz.ne', if_neg hxz.ne']
  rw [hk,show ({x,y,z} : Points).card = 3 by simp [nxy,nxz,nyz]] at ht
  omega

theorem fourth (hn : 4 ≤ G.card) (x y z : E 4) :
    ∃ t ∈ G, x ≠ t ∧ y ≠ t ∧ z ≠ t := by
  by_contra hh
  have h : G ⊆ {x,y,z} := by
    intro t ht
    by_contra he
    simp only [mem_insert,mem_singleton,not_or] at he
    exact hh ⟨t,ht,Ne.symm he.1,Ne.symm he.2.1,Ne.symm he.2.2⟩
  have h1 := card_le_card h
  have h2 := card_insert_le x ({y,z} : Points)
  have h3 := card_insert_le y ({z} : Points)
  rw [card_singleton] at h3
  omega

structure ShortLink (a b : E 4) (G : Points) : Prop where
  size : 4 ≤ G.card
  unit : sqd a b = 1
  left : ∀ x ∈ G, sqd x a = 1
  right : ∀ x ∈ G, sqd x b = 1
  short : ∀ x ∈ G, ∀ y ∈ G, x ≠ y → Short x y

theorem ShortLink.triple (h : ShortLink a b G) (hx : x ∈ G) (hy : y ∈ G) (hz : z ∈ G)
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) :
    (sqd x y = 1 ∨ sqd x y = 2) ∧
    (sqd x z = 1 → sqd y z = 1 → sqd x y = 2) ∧
    (sqd x z ≠ 1 → sqd y z ≠ 1 → sqd x y = 2) := by
  obtain ⟨t,ht,nxt,nyt,nzt⟩ := fourth h.size x y z
  exact Link.rigid (a := a) (b := b) (t := t) ⟨h.unit,h.left _ hx,h.right _ hx,
    h.left _ hy,h.right _ hy,h.left _ hz,h.right _ hz,h.left _ ht,h.right _ ht,
    h.short _ hx _ hy nxy,h.short _ hx _ hz nxz,h.short _ hx _ ht nxt,
    h.short _ hy _ hz nyz,h.short _ hy _ ht nyt,h.short _ hz _ ht nzt⟩

theorem ShortLink.pair (h : ShortLink a b G) : ∃ x ∈ G, ∃ y ∈ G, sqd x y = 2 := by
  have := h.size
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp (show 1 < G.card by omega)
  obtain ⟨z,hz,hxz,hyz,_⟩ := fourth h.size x y y
  have he := h.triple hx hy hz hxy hxz hyz
  rcases (h.triple hx hz hy hxz hxy hyz.symm).1 with h1 | h1
  · rcases (h.triple hy hz hx hyz hxy.symm hxz.symm).1 with h2 | h2
    · exact ⟨x,hx,y,hy,he.2.1 h1 h2⟩
    · exact ⟨y,hy,z,hz,h2⟩
  · exact ⟨x,hx,z,hz,h1⟩

theorem ShortLink.isolated (h : ShortLink a b G) (hs : Separated G)
    (hg : G ⊆ U) (hu : Linked U) (hn : U.card = 5) (he : noncontacts U ≤ 4)
    (hx : x ∈ G) (hy : y ∈ G) (hxy : sqd x y = 2)
    (hz : z ∈ G) (hxz : x ≠ z) (hyz : y ≠ z) : dist x z = 1 := by
  have hd := two_of_sqd hxy
  have nxy : y ≠ x := by rintro rfl; norm_num at hd
  rcases (hs hx hz hxz).eq_or_lt with hh | hh
  · exact hh.symm
  have hyx : sqd y x ≠ 1 := by rw [sqd_comm,hxy]; norm_num
  have hzx : sqd z x ≠ 1 := by rw [sqd_comm]; exact (square_long hh).ne'
  have ht := (h.triple hy hz hx hyz nxy hxz.symm).2.2 hyx hzx
  exact (no_triangle hu hn he (hg hx) (hg hy) (hg hz) hd hh (two_of_sqd ht)).elim

/-- Points touching both ends of a diameter, and the ends themselves,
lie on the sphere about its midpoint. -/
theorem diameter_sphere (hd : sqd x y = 2) (he : dist z x ^ 2 + dist z y ^ 2 = 2) :
    dist z ((1/2 : ℝ) • (x+y)) ^ 2 = 1/2 := by
  unfold sqd at hd
  rw [Values.dist_formula,Values.dist_formula] at he
  rw [Values.dist_formula] at hd
  rw [Values.dist_formula,norm_smul,Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2),mul_pow,norm_add_sq_real,
    real_inner_smul_right,inner_add_right]
  linarith

set_option maxHeartbeats 600000 in
/-- Every short four-subset of the tree contains a pair at squared
distance two touched by both other sites and by both anchors. -/
theorem tree_pair (bad : Bad X) (ht : T ⊆ X) (hnt : T.card = 7)
    (hk : noncontacts T = 4) (hu : HeavyPart T U) (hn : U.card = 5)
    (hg : G ⊆ U) (hc : 4 ≤ G.card) (hm : ∀ x ∈ G, ¬ Mark X x) :
    G ≠ U ∧ ∃ x ∈ G, ∃ y ∈ G, sqd x y = 2 ∧
      OnSphere (G ∪ (T \ U)) ((1/2 : ℝ) • (x+y)) := by
  have hs := Values.sep_sub bad.sep ht
  have he := noncontacts_mono hu.subset
  have hle := he.trans_eq hk
  have hlo := tree_bound hu.linked
  have heq : noncontacts U = noncontacts T := by omega
  obtain ⟨a,b,hab,he'⟩ := card_eq_two.mp (show (T \ U).card = 2 by
    rw [card_sdiff_of_subset hu.subset,hnt,hn])
  have ha : a ∈ T \ U := by rw [he']; simp
  have hb : b ∈ T \ U := by rw [he']; simp
  have hgt := hg.trans hu.subset
  have hgx := hgt.trans ht
  have hlink : ShortLink a b G :=
    ⟨hc,sqd_unit (outside_touches hs hu.subset heq (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2
      (mem_sdiff.mp hb).1 hab),
      fun _ hx => sqd_unit (hu.touches hs (hg hx) ha),
      fun _ hx => sqd_unit (hu.touches hs (hg hx) hb),
      fun _ hx _ hy hne => bad.short (hgx hx) (hgx hy) hne (hm _ hx) (hm _ hy)⟩
  obtain ⟨x,hx,y,hy,hd⟩ := hlink.pair
  have hgs := Values.sep_sub hs hgt
  have both (z : E 4) (hz : z ∈ G ∪ (T \ U)) (nx : x ≠ z) (ny : y ≠ z) :
      dist x z = 1 ∧ dist y z = 1 := by
    rcases mem_union.mp hz with hz | hz
    · exact ⟨hlink.isolated hgs hg hu.linked hn hle hx hy hd hz nx ny,
        hlink.isolated hgs hg hu.linked hn hle hy hx ((sqd_comm y x).trans hd) hz ny nx⟩
    · exact ⟨hu.touches hs (hg hx) hz,hu.touches hs (hg hy) hz⟩
  constructor
  · intro hgu
    have nsub : ¬ U ⊆ {x,y} := by
      intro h
      have h' := card_le_card h
      have h'' := card_insert_le x ({y} : Points)
      rw [card_singleton] at h''
      omega
    obtain ⟨z,hz,hz',w,_,hw,hd'⟩ := hu.linked.2 {x,y}
      ⟨x,hg hx,mem_insert_self _ _⟩ nsub
    simp only [mem_insert,mem_singleton,not_or] at hz'
    have hh := both z (mem_union_left _ (hgu.symm ▸ hz)) (Ne.symm hz'.1) (Ne.symm hz'.2)
    rw [dist_comm] at hd'
    rcases mem_insert.mp hw with hwx | hwy
    · rw [hwx] at hd'
      exact hd'.ne' hh.1
    · rw [mem_singleton.mp hwy] at hd'
      exact hd'.ne' hh.2
  · refine ⟨x,hx,y,hy,hd,?_⟩
    intro z hz
    have he : dist z x ^ 2 + dist z y ^ 2 = 2 := by
      by_cases nx : x = z
      · subst z
        rw [dist_self]
        unfold sqd at hd
        linarith
      by_cases ny : y = z
      · subst z
        rw [dist_self,dist_comm y x]
        unfold sqd at hd
        linarith
      obtain ⟨h1,h2⟩ := both z hz nx ny
      rw [dist_comm z x,dist_comm z y,h1,h2]
      norm_num
    exact diameter_sphere hd he

#print axioms tree_pair
end ContactProofs.Next
