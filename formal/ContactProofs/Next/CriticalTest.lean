/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.GraphSupport
import ContactProofs.Values.Dependence

/-! # NEXT §2. The signs forced by one critical support -/

open Classical Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {d : ℕ} {P : Finset (E d)} {o a b x : E d}

/-- Twice the mean squared distance measured from the midpoint. -/
theorem mid_identity (a b x : E d) :
    2 * dist x ((1/2 : ℝ) • (a+b)) ^ 2 =
      dist x a ^ 2 + dist x b ^ 2 - dist a b ^ 2 / 2 := by
  simp only [Values.dist_formula, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0:ℝ) < 1/2), mul_pow, norm_add_sq_real,
    real_inner_smul_right, inner_add_right]
  ring

/-- Diameter bound on a critical sphere. Equality identifies the centre. -/
theorem diameter_bound (ha : dist a o ^ 2 = 1 / 2) (hb : dist b o ^ 2 = 1 / 2) :
    dist a b ^ 2 ≤ 2 ∧
    (dist a b ^ 2 = 2 → o = (1/2 : ℝ) • (a+b)) := by
  have e := mid_identity a b o
  rw [dist_comm o a, dist_comm o b, ha, hb] at e
  constructor
  · nlinarith [sq_nonneg (dist o ((1/2 : ℝ) • (a+b)))]
  · intro he
    exact dist_eq_zero.mp (by nlinarith)

/-- A diameter in a connected critical block uses up the entire block. -/
theorem Balanced.inside (h : Balanced P o) (hl : Linked P) (hs : Separated P)
    (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b) (hn : P.card ≠ 2) :
    dist a b ^ 2 < 2 := by
  obtain ⟨hle,he⟩ := diameter_bound (h.sphere _ ha) (h.sphere _ hb)
  refine lt_of_le_of_ne hle fun heq => ?_
  have hnot : ¬ P ⊆ {a,b} := by
    intro sub
    have ht : P = {a,b} := Subset.antisymm sub (by simp [insert_subset_iff,ha,hb])
    exact hn (by simp [ht,hne])
  obtain ⟨y,hy,hny,z,_,hz,hd⟩ := hl.2 {a,b} ⟨a,ha,by simp⟩ hnot
  have hya : y ≠ a := fun h => hny (by simp [h])
  have hyb : y ≠ b := fun h => hny (by simp [h])
  have hi := mid_identity a b y
  rw [← he heq, h.sphere _ hy, heq] at hi
  simp only [mem_insert,mem_singleton] at hz
  rcases hz with rfl | rfl <;> nlinarith [hs hy ha hya,hs hy hb hyb]

/-- Positive masses on a two-point kernel are both one half. -/
theorem Balanced.two (h : Balanced P o) (ha : a ∈ P) (hb : b ∈ P) (hne : a ≠ b)
    (hn : P.card = 2) : dist a b ^ 2 = 2 := by
  have hp : P = {a,b} := (eq_of_subset_of_card_le
    (show ({a,b} : Finset (E d)) ⊆ P by simp [insert_subset_iff,ha,hb]) (by simp [hn,hne])).symm
  have s := h.sphere
  obtain ⟨u,_,ht,hk,_⟩ := h
  have he (x : E d) : atPoint u a * (dist x a ^ 2 - 1) +
      atPoint u b * (dist x b ^ 2 - 1) = dist x o ^ 2 - 1/2 := by
    have hsum : ∑ y ∈ P, atPoint u y * (dist x y ^ 2 - 1) = dist x o ^ 2 - 1/2 := by
      rw [← P.sum_attach,attach_eq_univ]
      simp only [atPoint_val]
      rw [s.weighted_excess hk x, ht, one_mul]
    -- Avoid rewriting the type of the coefficients.
    have hpair (f : E d → ℝ) : ∑ y ∈ P, f y = f a + f b := by
      rw [hp, sum_insert (by simp [hne]), sum_singleton]
    rwa [hpair] at hsum
  have ht' : atPoint u a + atPoint u b = 1 := by
    have hsum : ∑ y ∈ P, atPoint u y = 1 := by
      rw [← P.sum_attach,attach_eq_univ]
      simpa only [atPoint_val] using ht
    have hpair (f : E d → ℝ) : ∑ y ∈ P, f y = f a + f b := by
      rw [hp,sum_insert (by simp [hne]),sum_singleton]
    rwa [hpair] at hsum
  have ea := he a
  have eb := he b
  rw [s _ ha, dist_self] at ea
  rw [s _ hb, dist_self, dist_comm b a] at eb
  linear_combination ea + eb - (dist a b ^ 2 - 2) * ht'

/-- Every mass of a connected critical block with more than two sites
is strictly smaller than a half. Use the row at that site. -/
theorem mass_lt_half (h : Balanced P o) (hl : Linked P) (hs : Separated P)
    (hn : P.card ≠ 2) {u : P → ℝ} (hu : ∀ i, 0 < u i)
    (ht : ∑ i, u i = 1) (hk : (1 - N P) *ᵥ u = 0) (i : P) :
    u i < 1/2 := by
  have he := h.sphere.weighted_excess hk i.val
  rw [ht,h.sphere _ i.property,sub_self,mul_zero] at he
  have hn' : 2 ≤ P.card := by
    by_contra! hh
    have hi (j : P) : j = i := Subtype.ext (card_le_one.mp (by omega) _ j.property _ i.property)
    rw [sum_eq_single_of_mem i (mem_univ _) (fun j _ hj => (hj (hi j)).elim),
      dist_self] at he
    linarith [hu i]
  obtain ⟨b,hb⟩ := hl.has_neighbor hn' i.property
  let j : P := ⟨b,(neighbor_mem.mp hb).1⟩
  have hj : j ≠ i := by
    intro heq
    have he' : b = i.val := congrArg Subtype.val heq
    exact neighbor_self P i.val (he' ▸ hb)
  have e : (∑ k ∈ univ.erase i, u k * (dist i.val k.val ^ 2 - 1)) <
      ∑ k ∈ univ.erase i, u k := by
    have step (k : P) (hk' : k ∈ univ.erase i) :
        u k * (dist i.val k.val ^ 2 - 1) < u k := by
      have hne := Subtype.val_injective.ne (Ne.symm (mem_erase.mp hk').1)
      have hlt := h.inside hl hs i.property k.property hne hn
      linarith only [mul_lt_mul_of_pos_left hlt (hu k)]
    have hj' : j ∈ univ.erase i := mem_erase.mpr ⟨hj,mem_univ _⟩
    exact sum_lt_sum (fun k hk' => (step k hk').le) ⟨j,hj',step j hj'⟩
  rw [← add_sum_erase _ _ (mem_univ i),dist_self] at he
  rw [← add_sum_erase _ _ (mem_univ i)] at ht
  linarith

/-- If the weighted excess is one half, a single incidence to a larger
critical support has to be long. -/
theorem Balanced.single (h : Balanced P o) (hl : Linked P) (hs : Separated P)
    (hn : P.card ≠ 2) (hx : dist x o ^ 2 = 1) (ha : a ∈ P)
    (hrest : ∀ b ∈ P, b ≠ a → dist x b = 1) : 2 < dist x a ^ 2 := by
  have h' := h
  obtain ⟨u,hu,ht,hk,_⟩ := h'
  let i : P := ⟨a,ha⟩
  have hlt := mass_lt_half h hl hs hn hu ht hk i
  have he := h.sphere.weighted_excess hk x
  rw [ht,hx,sum_eq_single_of_mem i (mem_univ i)] at he
  · change u i * (dist x a ^ 2 - 1) = _ at he
    by_contra! hle
    nlinarith [hu i]
  · intro j _ hne
    rw [hrest _ j.property (Subtype.val_injective.ne hne)]
    ring

/-- A heavy pair has squared length greater than two. -/
theorem super_pair (hs : Separated P) (hn : P.card = 2)
    (hh : Supercritical (N P) univ) :
    ∃ a ∈ P, ∃ b ∈ P, 2 < dist a b ^ 2 := by
  obtain ⟨a,b,hne,hp⟩ := card_eq_two.mp hn
  obtain ⟨u,_,hu⟩ := hh
  let f := atPoint u
  have he : (∑ z ∈ P, f z * row P f z) < 0 := by
    rw [← P.sum_attach,attach_eq_univ]
    have h : (fun i : P => f i.val) = u := funext (atPoint_val u)
    simp only [row_matrix]
    change energy (N P) (fun i : P => f i.val) < 0
    rwa [h]
  have hd : 1 ≤ dist a b := hs (by rw [hp]; simp) (by rw [hp]; simp) hne
  refine ⟨a,by rw [hp]; simp,b,by rw [hp]; simp,?_⟩
  by_contra! hle
  unfold row at he
  have switch (s : Finset (E d)) (hs' : s = {a,b}) (v : E d → ℝ) :
      ∑ z ∈ s, v z = v a + v b := by
    rw [hs',sum_insert (by simp [hne]),sum_singleton]
  simp only [switch _ hp,dist_self,dist_comm b a] at he
  have h1 : 0 ≤ (dist a b ^ 2 - 1) * (f a - f b)^2 :=
    mul_nonneg (by nlinarith) (sq_nonneg _)
  have h2 : 0 ≤ (2 - dist a b ^ 2) * ((f a)^2 + (f b)^2) :=
    mul_nonneg (by linarith) (by positivity)
  linarith only [he,h1,h2]

#print axioms Balanced.single
#print axioms super_pair

end ContactProofs.Next
