/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CompanionStrain

/-! # The soft field at a companion

Theorem `th:conditioning`: with a companion the least positive singular value is at most
`10/√d`. The test field moves only the companion, normal to its pole rows. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n : ℕ} {X Y : Finset (E d)}

/-- A field with small strain at distance from the trivial fields. -/
def Soft (X : Finset (E d)) (a c : ℝ) : Prop := ∃ v : E d → E d, strain X v ≤ a ∧
  ∀ (b : E d) (W : E d →ₗ[ℝ] E d), (∀ x, ⟪W x, x⟫ = 0) → c ≤ ∑ x ∈ X, ‖v x - (b + W x)‖^2

theorem strain_image (f : E d ≃ᵢ E d) (v : E d → E d) : strain (X.image f) v =
    strain X fun x => f.toRealAffineIsometryEquiv.linearIsometryEquiv.symm (v (f x)) := by
  let L := f.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hF : ∀ x y, f x - f y = L (x - y) := by
    intro x y
    have := f.toRealAffineIsometryEquiv.map_vsub x y
    simpa [L] using this.symm
  have : (X.image f).offDiag = X.offDiag.image (Prod.map f f) := by
    ext ⟨a,b⟩
    simp only [mem_offDiag,mem_image,Prod.exists,Prod.map_apply,Prod.mk.injEq]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,h⟩
      exact ⟨a,b,⟨ha,hb,fun h' => h (h' ▸ rfl)⟩,rfl,rfl⟩
    · rintro ⟨a,b,⟨ha,hb,h⟩,rfl,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩,fun h' => h (f.injective h')⟩
  rw [strain,this,sum_image fun a _ b _ h => (f.injective.prodMap f.injective) h]
  refine sum_congr rfl fun a _ => ?_
  simp only [Prod.map_fst,Prod.map_snd,f.isometry.dist_eq]
  rw [hF,← L.inner_map_map (a.1-a.2),map_sub L (L.symm _),L.apply_symm_apply,
    L.apply_symm_apply]

theorem Soft.congruent {a c : ℝ} (h : Soft X a c) (g : Congruent X Y) : Soft Y a c := by
  obtain ⟨f,rfl⟩ := g
  obtain ⟨v,h1,h2⟩ := h
  let L := f.toRealAffineIsometryEquiv.linearIsometryEquiv
  have hF : ∀ x y, f x - f y = L (x - y) := by
    intro x y
    have := f.toRealAffineIsometryEquiv.map_vsub x y
    simpa [L] using this.symm
  refine ⟨fun y => L (v (f.symm y)),?_,fun b W hW => ?_⟩
  · rw [strain_image]
    simpa [L] using h1
  · let V : E d →ₗ[ℝ] E d := L.symm.toLinearEquiv.toLinearMap ∘ₗ W ∘ₗ L.toLinearEquiv.toLinearMap
    have hV : ∀ x, ⟪V x, x⟫ = 0 := by
      intro x
      have := hW (L x)
      rw [← L.symm.inner_map_map,L.symm_apply_apply] at this
      exact this
    refine (h2 (L.symm (b + W (f 0))) V hV).trans (le_of_eq ?_)
    rw [sum_image fun a _ b _ h => f.injective h]
    refine sum_congr rfl fun x _ => ?_
    beta_reduce
    rw [f.symm_apply_apply,← L.norm_map]
    congr 2
    have h3 : f x = L x + f 0 := by
      have := hF x 0
      rw [sub_zero] at this
      rw [← this]; abel
    rw [map_sub,map_add,L.apply_symm_apply,h3,map_add]
    change _ - (b + W (f 0) + L (L.symm (W (L x)))) = _
    rw [L.apply_symm_apply]; abel

/-- For a rigid framework a soft field gives a small positive singular value. -/
theorem Soft.singular {a c : ℝ} {p : Fin n → E d} (h : Soft (univ.image p) a c) (hp : SepL p)
    (hr : Rigid (univ.image p)) (hc : 0 < c) :
    ∃ z ∈ (LinearMap.ker (edgeMap p))ᗮ, z ≠ 0 ∧ ‖edgeMap p z‖^2 ≤ 2*a/c*‖z‖^2 := by
  obtain ⟨v,h1,h2⟩ := h
  let w : Vel d n := WithLp.toLp 2 fun i => v (p i)
  obtain ⟨t,ht,z,hz,hw⟩ := (LinearMap.ker (edgeMap p)).exists_add_mem_mem_orthogonal w
  have ht' : ∃ (b : E d) (W : E d →ₗ[ℝ] E d), (∀ x, ⟪W x, x⟫ = 0) ∧ ∀ i, t i = b + W (p i) := by
    have := (edgeMap_zero hp).mp ht
    obtain ⟨b,W,hW,hb⟩ := hr (Function.extend p (fun i => t i) 0) (by
      intro x hx y hy hxy
      obtain ⟨i,-,rfl⟩ := mem_image.mp hx
      obtain ⟨j,-,rfl⟩ := mem_image.mp hy
      rw [hp.injective.extend_apply,hp.injective.extend_apply]
      exact this i j hxy)
    refine ⟨b,W,hW,fun i => ?_⟩
    rw [← hb _ (mem_image_of_mem p (mem_univ i)),hp.injective.extend_apply]
  obtain ⟨b,W,hW,hb⟩ := ht'
  have h3 : c ≤ ‖z‖^2 := by
    refine (h2 b W hW).trans (le_of_eq ?_)
    rw [sum_image fun a _ b _ h => hp.injective h,PiLp.norm_sq_eq_of_L2]
    refine sum_congr rfl fun i _ => ?_
    have : z i = w i - t i := by rw [hw]; simp
    rw [this,hb]
  refine ⟨z,hz,?_,?_⟩
  · rintro rfl
    rw [norm_zero] at h3; norm_num at h3; linarith
  · have h4 : ‖edgeMap p z‖^2 = 2 * strain (univ.image p) v := by
      have : edgeMap p z = edgeMap p w := by
        rw [hw,map_add,LinearMap.mem_ker.mp ht,zero_add]
      rw [this,← strain_label hp v]
    rw [h4]
    have h0 := (strain_nonneg (univ.image p) v).trans h1
    have h5 : 2*a/c*c ≤ 2*a/c*‖z‖^2 := mul_le_mul_of_nonneg_left h3 (by positivity)
    rw [div_mul_cancel₀ _ hc.ne'] at h5
    linarith

/-- The strain of a field supported at one point. -/
theorem strain_single {x m : E d} {T : Finset (E d)} {B : ℝ}
    (hT : ∀ y ∈ X, dist x y = 1 → y ∉ T → ⟪x - y, m⟫ = 0) (hB : ∀ y ∈ T, ⟪x - y, m⟫^2 ≤ B) :
    strain X (fun y => if y = x then m else 0) ≤ 2*(T.card*B) := by
  let g : E d → ℝ := fun y => if y ∈ T then ⟪x - y, m⟫^2 else 0
  let F : E d × E d → ℝ := fun a => (if a.1 = x then g a.2 else 0) + if a.2 = x then g a.1 else 0
  have hg (y) : 0 ≤ g y := by simp only [g]; split_ifs <;> positivity
  have key : ∀ a ∈ X.offDiag, (if dist a.1 a.2 = 1 then ⟪a.1 - a.2,
      (if a.1 = x then m else 0) - (if a.2 = x then m else 0)⟫^2 else 0) ≤ F a := by
    intro a ha
    obtain ⟨h1,h2,h3⟩ := mem_offDiag.mp ha
    have hF : 0 ≤ F a := by
      simp only [F]; refine add_nonneg ?_ ?_ <;> split_ifs <;> first | exact hg _ | exact le_rfl
    split_ifs with hd h4 h5 h5
    · exact (h3 (h4.trans h5.symm)).elim
    · rw [sub_zero,h4]
      simp only [F,h4,if_true,if_neg h5,add_zero,g]
      split_ifs with h6
      · exact le_rfl
      · rw [hT a.2 h2 (h4 ▸ hd) h6]; norm_num
    · rw [zero_sub,h5,← neg_sub x,inner_neg_neg]
      simp only [F,h5,if_true,if_neg h4,zero_add,g]
      split_ifs with h6
      · exact le_rfl
      · rw [hT a.1 h1 (by rw [dist_comm]; exact h5 ▸ hd) h6]; norm_num
    · rw [sub_zero,inner_zero_right]; simpa using hF
    · exact hF
  have tot : ∑ y ∈ X, g y ≤ T.card*B := by
    calc ∑ y ∈ X, g y = ∑ y ∈ X.filter (· ∈ T), ⟪x - y, m⟫^2 := by rw [sum_filter]
      _ ≤ ∑ y ∈ T, ⟪x - y, m⟫^2 := sum_le_sum_of_subset_of_nonneg
          (fun y hy => (mem_filter.mp hy).2) fun _ _ _ => sq_nonneg _
      _ ≤ _ := by
          refine (sum_le_sum hB).trans (le_of_eq ?_)
          rw [sum_const,nsmul_eq_mul]
  have one : ∑ a ∈ X ×ˢ X, (if a.1 = x then g a.2 else 0) ≤ ∑ y ∈ X, g y := by
    rw [sum_product]
    by_cases hx : x ∈ X
    · rw [sum_eq_single x (fun b _ hb => by simp [hb]) (fun h => (h hx).elim)]
      simp
    · rw [sum_eq_zero fun b hb => sum_eq_zero fun c _ => if_neg fun h => hx ((show b = x from h) ▸ hb)]
      exact sum_nonneg fun y _ => hg y
  have two : ∑ a ∈ X ×ˢ X, (if a.2 = x then g a.1 else 0) ≤ ∑ y ∈ X, g y := by
    rw [sum_product_right]
    by_cases hx : x ∈ X
    · rw [sum_eq_single x (fun b _ hb => by simp [hb]) (fun h => (h hx).elim)]
      simp
    · rw [sum_eq_zero fun b hb => sum_eq_zero fun c _ => if_neg fun h => hx ((show b = x from h) ▸ hb)]
      exact sum_nonneg fun y _ => hg y
  calc strain X (fun y => if y = x then m else 0) ≤ ∑ a ∈ X.offDiag, F a := sum_le_sum key
    _ ≤ ∑ a ∈ X ×ˢ X, F a := by
        refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun a _ _ => ?_
        · obtain ⟨h1,h2,-⟩ := mem_offDiag.mp ha
          exact mem_product.mpr ⟨h1,h2⟩
        · simp only [F]; refine add_nonneg ?_ ?_ <;> split_ifs <;> first | exact hg _ | exact le_rfl
    _ ≤ _ := by
        simp only [F,sum_add_distrib]
        linarith

/-- The trivial fields stay away from a unit velocity at the companion. -/
theorem trivial_far (hd : 5 ≤ d) (e : Fin d) (k : ℕ) {m b : E d} (hm : ‖m‖ = 1)
    (W : E d →ₗ[ℝ] E d) (ht : 0 < hybridT d k) :
    1/3 ≤ ∑ y ∈ cross d, ‖b + W y‖^2 + ‖m - (b + W (hybrid e k))‖^2 := by
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  set A := ∑ i : Fin d, ‖W (axis i)‖^2 with hA
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ => sq_nonneg _
  have h1 : ∑ y ∈ cross d, ‖b + W y‖^2 = 2*d*‖b‖^2 + 2*A := by
    rw [cross,sum_image fun a _ b _ h => vertex_injective d h,Fintype.sum_prod_type]
    have : ∀ i : Fin d, ∑ s : Bool, ‖b + W (vertex (i,s))‖^2 = 2*‖b‖^2 + 2*‖W (axis i)‖^2 := by
      intro i
      rw [Fintype.sum_bool]
      simp only [vertex,if_true,Bool.false_eq_true,if_false,map_neg,← sub_eq_add_neg]
      rw [norm_add_sq_real,norm_sub_sq_real]; ring
    rw [sum_congr rfl fun i _ => this i,sum_add_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,← mul_sum,← hA]
    ring
  have h2 : hybrid e k = ∑ i, hybridVector e k i • axis i := by
    ext j
    simp only [hybrid,site_apply,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,axis_apply,smul_eq_mul,
      mul_ite,mul_zero,sum_ite_eq,mem_univ,if_true]
    ring
  have h3 : hybridT d k ≤ 1 := by
    have h := hybrid_equation (show 2 ≤ d by omega) k
    nlinarith [sq_nonneg (hybridU d k),mul_le_mul_of_nonneg_right hdR (sq_nonneg (hybridT d k))]
  have h4 : ‖W (hybrid e k)‖^2 ≤ 3*A := by
    have a1 : ‖W (hybrid e k)‖ ≤ ∑ i, |hybridVector e k i| * ‖W (axis i)‖ := by
      rw [h2,map_sum]
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun i _ => ?_))
      rw [map_smul,norm_smul,Real.norm_eq_abs]
    have a2 := pow_le_pow_left₀ (norm_nonneg _) a1 2
    have a3 := sum_mul_sq_le_sq_mul_sq univ (fun i => |hybridVector e k i|) fun i => ‖W (axis i)‖
    simp only [sq_abs] at a3
    rw [hybrid_norm (by omega)] at a3
    refine (a2.trans a3).trans (mul_le_mul_of_nonneg_right (by linarith) hA0)
  rw [h1]
  set q := ‖b + W (hybrid e k)‖ with hq
  have h5 : q ≤ ‖b‖ + ‖W (hybrid e k)‖ := norm_add_le _ _
  have h6 : 1 - q ≤ ‖m - (b + W (hybrid e k))‖ := by rw [← hm]; exact norm_sub_norm_le _ _
  have h7 : q^2 ≤ 2*(2*d*‖b‖^2 + 2*A) := by
    have a1 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    have a2 := mul_le_mul_of_nonneg_right hdR (sq_nonneg ‖b‖)
    nlinarith [sq_nonneg (3*‖b‖ - ‖W (hybrid e k)‖),sq_nonneg ‖b‖]
  have hq0 : 0 ≤ q := norm_nonneg _
  have hn := norm_nonneg (m - (b + W (hybrid e k)))
  rcases le_total q 1 with h | h
  · have a1 := pow_le_pow_left₀ (by linarith) h6 2
    nlinarith [sq_nonneg (3*q - 2)]
  · nlinarith [sq_nonneg ‖m - (b + W (hybrid e k))‖]

theorem companion_soft (hd : 5 ≤ d) (e : Fin d) (s : Finset (Fin d)) (he : e ∉ s)
    (hk : threshold d - 1 < s.card ∧ (s.card:ℝ) < threshold d) {C : Finset (E d)}
    (hC : C.card ≤ 2) (hCs : ∀ q ∈ C, ∃ t : Finset (Fin d), e ∉ t ∧ t.card = s.card ∧ q = cap t)
    (hc : cross d ⊆ X) (hx : hybrid e s.card ∈ X)
    (hX : X ⊆ insert (hybrid e s.card) (cross d ∪ C)) : Soft X (25/(2*d)) (1/3) := by
  have hd2 : 2 ≤ d := by omega
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  have r2 : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  have r0 : Real.sqrt 2 ≠ 0 := by positivity
  set x := hybrid e s.card with hxd
  obtain ⟨-,N,-,h1,-,h3,h4,-⟩ := companion_normal hd2 e s he hk
  have hN : 0 < ‖N‖ := by
    have : 0 < ‖N‖^2 := by rw [h3]; positivity
    exact lt_of_le_of_ne (norm_nonneg _) fun h => by rw [← h] at this; norm_num at this
  let m := ‖N‖⁻¹ • N
  have hm : ‖m‖ = 1 := by
    simp only [m,norm_smul,norm_inv,norm_norm]; exact inv_mul_cancel₀ hN.ne'
  have hrow (i : Free e) : ⟪poleRow e s.card i, m⟫ = 0 := by
    simp only [m]; rw [inner_smul_right,h1,mul_zero]
  have hxc : x ∉ cross d := fun h => by
    have := hybrid_separated hd2 hk e _ h
    rw [dist_self] at this; norm_num at this
  refine ⟨fun y => if y = x then m else 0,?_,fun b W _ => ?_⟩
  · set c := capUnit d
    have hcb : c ≤ 3/4 := by
      have hr : 7/3 ≤ capRoot d := by
        have := root_sq d
        have h0 := root_gt_one (show 1 ≤ d by omega)
        nlinarith
      have h5 : c*(capRoot d - 1) = 1 := unit_mul (by omega)
      have h6 : 0 < c := unit_pos (by omega)
      nlinarith
    have hc0 : 0 < c := unit_pos (by omega)
    refine (strain_single (T := C) (B := (1+2*c)^2/(2*d)) ?_ ?_).trans ?_
    · intro y hy hd1 hyC
      rcases mem_insert.mp (hX hy) with rfl | hy'
      · rw [dist_self] at hd1; norm_num at hd1
      rcases mem_union.mp hy' with hy' | hy'
      · obtain ⟨i,rfl | rfl⟩ := mem_cross.mp hy'
        · have hi := ((hybrid_incidence hd2 hk e i).2.2).mp hd1
          have := hrow ⟨i,hi⟩
          rw [poleRow,real_inner_smul_left] at this
          exact (mul_eq_zero.mp this).resolve_left r0
        · exact absurd hd1 (hybrid_incidence hd2 hk e i).2.1.ne'
      · exact absurd hy' hyC
    · intro q hq
      obtain ⟨t,ht,htc,rfl⟩ := hCs q hq
      obtain ⟨γ,M,hM,-,-,g3,g4,g5⟩ := companion_normal hd2 e t ht (by rw [htc]; exact hk)
      have a1 : ⟪capRow e t, m⟫ = ⟪M, m⟫ := by
        rw [hM,inner_sub_left,sum_inner,sum_eq_zero,sub_zero]
        intro i _
        rw [real_inner_smul_left,htc,hrow,mul_zero]
      have a2 := abs_real_inner_le_norm M m
      rw [hm,mul_one] at a2
      have a3 := pow_le_pow_left₀ (abs_nonneg _) a2 2
      rw [sq_abs,g3,← a1,capRow,real_inner_smul_left,mul_pow,r2,htc] at a3
      have a4 : (capRoot d - 2*capUnit d*s.card)^2 ≤ (1+2*c)^2 := by
        rw [← htc]; exact pow_le_pow_left₀ (by linarith) g5.le 2
      have a5 := a3.trans (div_le_div_of_nonneg_right a4 (by linarith : (0:ℝ) ≤ d))
      rw [show (1+2*c)^2/(2*d) = (1+2*c)^2/d/2 by field_simp]
      linarith
    · have a1 : (C.card:ℝ) ≤ 2 := by exact_mod_cast hC
      have a2 : (1+2*c)^2 ≤ 25/4 := by nlinarith
      have a3 : (1+2*c)^2/(2*d) ≤ 25/4/(2*d) := div_le_div_of_nonneg_right a2 (by positivity)
      have a4 : 0 ≤ (1+2*c)^2/(2*d) := by positivity
      calc 2*((C.card:ℝ)*((1+2*c)^2/(2*d))) ≤ 2*(2*(25/4/(2*d))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul a1 a3 a4 (by norm_num)) (by norm_num)
        _ = _ := by ring
  · refine (trivial_far hd e s.card (b := b) hm W (hybrid_interior hd2 hk).1).trans ?_
    have h5 : insert x (cross d) ⊆ X := insert_subset hx hc
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg h5 fun _ _ _ => sq_nonneg _)
    rw [sum_insert hxc,add_comm]
    beta_reduce
    rw [if_pos rfl]
    have h6 : ∑ y ∈ cross d, ‖b + W y‖^2 =
        ∑ y ∈ cross d, ‖(if y = x then m else 0) - (b + W y)‖^2 := by
      refine sum_congr rfl fun y hy => ?_
      have h7 : y ≠ x := fun h => hxc (h ▸ hy)
      rw [if_neg h7,zero_sub,norm_neg]
    rw [h6]

#print axioms companion_soft
#print axioms Soft.congruent
#print axioms Soft.singular
#print axioms strain_single
end ContactProofs.PaperA
