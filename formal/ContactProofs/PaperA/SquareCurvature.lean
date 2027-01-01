/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourSquare
import ContactProofs.PaperA.SiteBounds
import ContactProofs.PaperA.PointStrain
import ContactProofs.PaperA.PathConstant

/-! # The curvature of the odd-square example

Second-order residuals of the four free velocities, Proposition `prop:projection`. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n : ℕ}

/-- Sum over ordered contact pairs of the squared second-order residuals of `(u,w)`. -/
def bend (X : Finset (E d)) (u w : E d → E d) : ℝ :=
  ∑ a ∈ X.offDiag, if dist a.1 a.2 = 1 then
    (‖u a.1 - u a.2‖^2 + 2*⟪a.1 - a.2, w a.1 - w a.2⟫)^2 else 0

theorem bend_star {X T : Finset (E d)} {x : E d} (hx : x ∈ X) (hT : T ⊆ X)
    (h1 : ∀ y ∈ T, dist x y = 1) (u w : E d → E d) :
    2 * ∑ y ∈ T, (‖u x - u y‖^2 + 2*⟪x - y, w x - w y⟫)^2 ≤ bend X u w := by
  have hne : ∀ y ∈ T, x ≠ y := fun y hy h => by
    have := h1 y hy; rw [h,dist_self] at this; norm_num at this
  let A := T.image fun y => (x,y)
  let B := T.image fun y => (y,x)
  have hd : Disjoint A B := by
    rw [disjoint_left]
    rintro a ha hb
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,h⟩ := mem_image.mp hb
    exact hne z hz (Prod.mk.inj h).1.symm
  have hs : A ∪ B ⊆ X.offDiag := by
    intro a ha
    rcases mem_union.mp ha with h | h
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_offDiag.mpr ⟨hx,hT hy,hne y hy⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_offDiag.mpr ⟨hT hy,hx,(hne y hy).symm⟩
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hs fun a _ _ => by
    split_ifs <;> positivity)
  rw [sum_union hd,sum_image (fun a _ b _ h => (Prod.mk.inj h).2),
    sum_image (fun a _ b _ h => (Prod.mk.inj h).1),two_mul]
  congr 1 <;> refine sum_congr rfl fun y hy => ?_
  · rw [if_pos (h1 y hy)]
  · rw [if_pos (by rw [dist_comm]; exact h1 y hy),← neg_sub x,← neg_sub (w x),inner_neg_neg,norm_sub_rev]

theorem bend_label {p : Fin n → E d} (hp : SepL p) (u w : E d → E d) :
    bend (univ.image p) u w = 2 * ‖edgeForm (pairsL 0 p) (WithLp.toLp 2 fun i => u (p i)) (WithLp.toLp 2 fun i => u (p i)) +
      edgeMap p (WithLp.toLp 2 fun i => w (p i))‖^2 := by
  have : (univ.image p).offDiag = (univ : Finset (Fin n)).offDiag.image (Prod.map p p) := by
    ext ⟨a,b⟩
    simp only [mem_offDiag,mem_image,Prod.exists,Prod.map_apply,Prod.mk.injEq,mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,h⟩
      exact ⟨a,b,fun h' => h (h' ▸ rfl),rfl,rfl⟩
    · rintro ⟨a,b,h,rfl,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩,fun h' => h (hp.injective h')⟩
  rw [bend,this,sum_image fun a _ b _ h => (hp.injective.prodMap hp.injective) h]
  simp only [Prod.map_fst,Prod.map_snd]
  rw [half_pairs (fun i j => if dist (p i) (p j) = 1 then
      (‖u (p i) - u (p j)‖^2 + 2*⟪p i - p j, w (p i) - w (p j)⟫)^2 else 0)
    fun i j => by
      rw [dist_comm,← neg_sub (p j),← neg_sub (w (p j)),inner_neg_neg,norm_sub_rev]]
  rw [PiLp.norm_sq_eq_of_L2]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [PiLp.add_apply,edgeMap_apply,edgeForm_apply,Real.norm_eq_abs,sq_abs]
  by_cases ha : a.1 < a.2
  · have : a ∈ pairsL 0 p ↔ dist (p a.1) (p a.2) = 1 := by
      rw [mem_pairsL,hp.contact ha.ne]; simp [ha]
    rw [if_pos ha]
    simp only [this]
    split_ifs
    · rw [real_inner_self_eq_norm_sq]
    · ring
  · have : a ∉ pairsL 0 p := fun h => ha (mem_pairsL.mp h).1
    rw [if_neg ha,if_neg this,if_neg this]; ring

/-- Four numbers for which all six forms `(x²+y²)/s - 2xy` are small are small. -/
theorem four_small {s F : ℝ} (hs : 5 ≤ s) {b : Fin 4 → ℝ}
    (h : ∀ i j, i ≠ j → |(b i^2 + b j^2)/s - 2*b i*b j| ≤ F) (i : Fin 4) : b i^2 ≤ 8*s^2*F := by
  obtain ⟨m,-,hm⟩ := exists_max_image univ (fun i => b i^2) ⟨i,mem_univ i⟩
  refine (hm i (mem_univ i)).trans ?_
  by_contra! hF
  have hs0 : 0 < s := by linarith
  obtain ⟨j,k,hj,hk,hjk⟩ : ∃ j k : Fin 4, m ≠ j ∧ m ≠ k ∧ j ≠ k :=
    (by decide : ∀ m : Fin 4, ∃ j k : Fin 4, m ≠ j ∧ m ≠ k ∧ j ≠ k) m
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (h m j hj)
  have hB : 0 < b m^2 := lt_of_le_of_lt (by positivity) hF
  have hb : b m ≠ 0 := fun h => by rw [h] at hB; norm_num at hB
  set G := F/b m^2 with hG
  have hG1 : G*(8*s^2) < 1 := by
    rw [hG, div_mul_eq_mul_div, div_lt_one hB]; linarith
  have hG0 : 0 ≤ G := by positivity
  -- multiply out by `s`
  have key : ∀ j, m ≠ j → 7/16 ≤ s*(b j/b m) ∧ s*(b j/b m) ≤ 9/16 := by
    intro j hj
    have h1 := h m j hj
    set x := b j/b m with hx
    have hxb : b j = x*b m := by rw [hx]; field_simp
    have hx1 : x^2 ≤ 1 := by
      rw [hx, div_pow, div_le_one hB]; exact hm j (mem_univ j)
    have h2 : |(1+x^2) - 2*(s*x)| ≤ s*G := by
      have e : (b m^2 + b j^2)/s - 2*b m*b j = ((1+x^2) - 2*(s*x))*(b m^2/s) := by
        rw [hxb]; field_simp
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < b m^2/s)] at h1
      have : F = s*G*(b m^2/s) := by rw [hG]; field_simp
      rw [this] at h1
      exact le_of_mul_le_mul_right h1 (by positivity)
    have h3 : s*G ≤ 1/40 := by nlinarith
    obtain ⟨h4,h5⟩ := abs_le.mp h2
    set y := s*x with hy
    have hy1 : 7/16 ≤ y := by nlinarith [sq_nonneg x]
    have hy2 : y ≤ 17/16 := by linarith
    have hx2 : x^2 ≤ 1/20 := by
      have : 25*x^2 ≤ y^2 := by
        rw [hy, mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg x)
      nlinarith
    exact ⟨hy1,by linarith⟩
  obtain ⟨x1,x2⟩ := key j hj
  obtain ⟨y1,y2⟩ := key k hk
  have h1 := h j k hjk
  set x := b j/b m with hx
  set y := b k/b m with hy
  have hxb : b j = x*b m := by rw [hx]; field_simp
  have hyb : b k = y*b m := by rw [hy]; field_simp
  have e : (b j^2 + b k^2)/s - 2*b j*b k = (((s*x)^2+(s*y)^2)/s - 2*(s*x)*(s*y))*(b m^2/s^2) := by
    rw [hxb, hyb]; field_simp
  rw [e, abs_mul, abs_of_pos (by positivity : 0 < b m^2/s^2)] at h1
  have : F = s^2*G*(b m^2/s^2) := by rw [hG]; field_simp
  rw [this] at h1
  have h2 := (abs_le.mp (le_of_mul_le_mul_right h1 (by positivity))).1
  have h3 : s^2*G < 1/8 := by linarith
  have h4 : ((s*x)^2+(s*y)^2)/s ≤ (81/256+81/256)/5 := by
    refine div_le_div₀ (by norm_num) ?_ (by norm_num) hs
    nlinarith
  have h5 : 49/256 ≤ (s*x)*(s*y) := by nlinarith
  nlinarith

#print axioms bend_star
#print axioms bend_label
#print axioms four_small

end ContactProofs.PaperA
