/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.AffineEnergy
import ContactProofs.PaperA.Locus

/-! # Coordinates around mutually touching points

The shifted squared distances to `d` or `d+1` mutually touching points determine the shifted
squared distance of any two points, up to one further coordinate when there are `d` points. -/

open Classical Finset Submodule
open scoped InnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d b : ℕ}

/-- The shifted squared distances to the anchors and one plus their sum. -/
def gap (p : Fin b → E d) (x : E d) (k : Fin b) : ℝ := dist x (p k) ^ 2 - 1
def load (p : Fin b → E d) (x : E d) : ℝ := 1 + ∑ k, gap p x k

section
variable {p : Fin b → E d} (hp : ∀ i j, i ≠ j → dist (p i) (p j) = 1) (hb : 0 < b)

def middle (p : Fin b → E d) : E d := (b:ℝ)⁻¹ • ∑ k, p k

include hb in
theorem middle_sum : ∑ k, (p k - middle p) = 0 := by
  have : (b:ℝ) ≠ 0 := by positivity
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,middle,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,mul_inv_cancel₀ this,one_smul,sub_self]

include hb in
theorem middle_inner (u : E d) : ∑ k, ⟪u,p k - middle p⟫_ℝ = 0 := by
  rw [← inner_sum,middle_sum hb,inner_zero_right]

theorem dist_split (x : E d) (k : Fin b) : dist x (p k) ^ 2 =
    ‖x - middle p‖^2 - 2*⟪x - middle p,p k - middle p⟫_ℝ + ‖p k - middle p‖^2 := by
  rw [dist_eq_norm,show x - p k = (x - middle p) - (p k - middle p) by abel]
  exact norm_sub_sq_real _ _

include hp hb in
theorem middle_radius (i : Fin b) : ‖p i - middle p‖^2 = ((b:ℝ)-1)/(2*b) := by
  have h0 : (b:ℝ) ≠ 0 := by positivity
  set T := ∑ k, ‖p k - middle p‖^2 with hT
  have h (i : Fin b) : (b:ℝ) - 1 = b*‖p i - middle p‖^2 + T := by
    have h1 : ∑ k, dist (p i) (p k)^2 = (b:ℝ) - 1 := by
      have : ∀ k, dist (p i) (p k)^2 = 1 - if i = k then (1:ℝ) else 0 := fun k => by
        split_ifs with h
        · rw [h]; simp
        · rw [hp i k h]; ring
      rw [sum_congr rfl fun k _ => this k,sum_sub_distrib]
      simp
    rw [← h1,sum_congr rfl fun k _ => dist_split (p i) k,sum_add_distrib,sum_sub_distrib,
      ← mul_sum,middle_inner hb]
    simp [hT]
  have h3 : T = ∑ _k : Fin b, ((b:ℝ)-1-T)/b := by
    rw [hT]
    refine sum_congr rfl fun k _ => ?_
    rw [← hT,eq_div_iff h0]
    linarith [h k]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_div_cancel₀ _ h0] at h3
  rw [eq_div_iff (by positivity)]
  linarith [h i]

include hp hb in
theorem frame_diff (i j : Fin b) (z : E d) :
    ∑ k, ⟪p i - p j,p k - middle p⟫_ℝ * ⟪z,p k - middle p⟫_ℝ = ⟪p i - p j,z⟫_ℝ/2 := by
  have h (k : Fin b) : ⟪p i - p j,p k - middle p⟫_ℝ =
      ((if i = k then (1:ℝ) else 0) - if j = k then 1 else 0)/2 := by
    have h1 (i : Fin b) : dist (p i) (p k)^2 = 1 - if i = k then (1:ℝ) else 0 := by
      split_ifs with h
      · rw [h]; simp
      · rw [hp i k h]; ring
    have h2 := h1 i
    have h3 := h1 j
    rw [dist_split,middle_radius hp hb] at h2 h3
    rw [show p i - p j = (p i - middle p) - (p j - middle p) by abel,inner_sub_left]
    linarith
  rw [sum_congr rfl fun k _ => by rw [h k]]
  have h4 (i : Fin b) : ∑ k, (if i = k then (1:ℝ) else 0) * ⟪z,p k - middle p⟫_ℝ =
      ⟪z,p i - middle p⟫_ℝ := by simp
  have h5 : ∑ k, ((if i = k then (1:ℝ) else 0) - if j = k then 1 else 0)/2 *
      ⟪z,p k - middle p⟫_ℝ = (⟪z,p i - middle p⟫_ℝ - ⟪z,p j - middle p⟫_ℝ)/2 := by
    rw [← h4 i,← h4 j,← sum_sub_distrib,sum_div]
    exact sum_congr rfl fun k _ => by ring
  rw [h5,← inner_sub_right,real_inner_comm]
  congr 2
  abel

/-- The span of the differences of the anchors. -/
def spread' (p : Fin b → E d) : Submodule ℝ (E d) :=
  span ℝ (Set.range fun q : Fin b × Fin b => p q.1 - p q.2)

include hp hb in
theorem frame_span {u : E d} (hu : u ∈ spread' p) (z : E d) :
    ∑ k, ⟪u,p k - middle p⟫_ℝ * ⟪z,p k - middle p⟫_ℝ = ⟪u,z⟫_ℝ/2 := by
  refine span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨q,rfl⟩
    exact frame_diff hp hb q.1 q.2 z
  · simp
  · intro x y _ _ hx hy
    simp only [inner_add_left,add_mul,sum_add_distrib,hx,hy]
    ring
  · intro a x _ hx
    simp only [real_inner_smul_left,mul_assoc,← mul_sum,hx]
    ring

include hb in
theorem site_mem (k : Fin b) : p k - middle p ∈ spread' p := by
  have h0 : (b:ℝ) ≠ 0 := by positivity
  have : p k - middle p = (b:ℝ)⁻¹ • ∑ j, (p k - p j) := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ,smul_smul,inv_mul_cancel₀ h0,one_smul,middle]
  rw [this]
  exact smul_mem _ _ (sum_mem fun j _ => subset_span ⟨(k,j),rfl⟩)

include hp hb in
/-- The contact relation in terms of the shifted distances to the anchors. -/
theorem chart (x y : E d) : ∑ k, gap p x k * gap p y k +
    ⟪(spread' p)ᗮ.starProjection (x - middle p),(spread' p)ᗮ.starProjection (y - middle p)⟫_ℝ * 2 =
      load p x * load p y / b + (1 - dist x y^2) := by
  have h0 : (b:ℝ) ≠ 0 := by positivity
  set V := spread' p
  set u := x - middle p with hu
  set v := y - middle p with hv
  have hsplit (z : E d) : V.starProjection z + Vᗮ.starProjection z = z :=
    starProjection_add_starProjection_orthogonal z
  have hk (z : E d) (k : Fin b) : ⟪V.starProjection z,p k - middle p⟫_ℝ = ⟪z,p k - middle p⟫_ℝ := by
    conv_rhs => rw [← hsplit z,inner_add_left]
    rw [inner_left_of_mem_orthogonal (site_mem hb k) (starProjection_apply_mem _ z),add_zero]
  have h1 : ∑ k, ⟪u,p k - middle p⟫_ℝ * ⟪v,p k - middle p⟫_ℝ =
      (⟪u,v⟫_ℝ - ⟪Vᗮ.starProjection u,Vᗮ.starProjection v⟫_ℝ)/2 := by
    have h0 : ∑ k, ⟪u,p k - middle p⟫_ℝ * ⟪v,p k - middle p⟫_ℝ =
        ∑ k, ⟪V.starProjection u,p k - middle p⟫_ℝ * ⟪v,p k - middle p⟫_ℝ :=
      sum_congr rfl fun k _ => by rw [hk u k]
    rw [h0,frame_span hp hb (starProjection_apply_mem V u) v]
    have h2 : ⟪u,v⟫_ℝ = ⟪V.starProjection u,v⟫_ℝ + ⟪Vᗮ.starProjection u,Vᗮ.starProjection v⟫_ℝ := by
      conv_lhs => rw [← hsplit u,inner_add_left]
      congr 1
      conv_lhs => rw [← hsplit v,inner_add_right]
      rw [inner_left_of_mem_orthogonal (starProjection_apply_mem V v) (starProjection_apply_mem _ u),
        zero_add]
    rw [h2]; ring
  have hg (z : E d) (k : Fin b) : gap p z k =
      (‖z - middle p‖^2 + ((b:ℝ)-1)/(2*b) - 1) - 2*⟪z - middle p,p k - middle p⟫_ℝ := by
    rw [gap,dist_split,middle_radius hp hb]; ring
  have hl (z : E d) : load p z = 1 + b*(‖z - middle p‖^2 + ((b:ℝ)-1)/(2*b) - 1) := by
    rw [load,sum_congr rfl fun k _ => hg z k,sum_sub_distrib,← mul_sum,middle_inner hb,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have h3 : ∑ k, gap p x k * gap p y k = b*((‖u‖^2 + ((b:ℝ)-1)/(2*b) - 1) *
      (‖v‖^2 + ((b:ℝ)-1)/(2*b) - 1)) + 4*∑ k, ⟪u,p k - middle p⟫_ℝ * ⟪v,p k - middle p⟫_ℝ := by
    set A := ‖u‖^2 + ((b:ℝ)-1)/(2*b) - 1
    set B := ‖v‖^2 + ((b:ℝ)-1)/(2*b) - 1
    have (k : Fin b) : gap p x k * gap p y k = A*B - 2*B*⟪u,p k - middle p⟫_ℝ -
        2*A*⟪v,p k - middle p⟫_ℝ + 4*(⟪u,p k - middle p⟫_ℝ * ⟪v,p k - middle p⟫_ℝ) := by
      rw [hg,hg]; ring
    rw [sum_congr rfl fun k _ => this k,sum_add_distrib,sum_sub_distrib,sum_sub_distrib,sum_const,
      ← mul_sum,← mul_sum,← mul_sum,middle_inner hb,middle_inner hb,card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_zero,mul_zero,sub_zero,sub_zero]
  have h4 : dist x y^2 = ‖u‖^2 - 2*⟪u,v⟫_ℝ + ‖v‖^2 := by
    rw [dist_eq_norm,show x - y = u - v by rw [hu,hv]; abel]
    exact norm_sub_sq_real _ _
  rw [h3,h1,hl,hl,h4]
  field_simp
  ring

include hp hb in
theorem spread_dim : Module.finrank ℝ (spread' p) = b - 1 := by
  have hinj : Function.Injective p := fun i j h => by
    by_contra hne
    have := hp i j hne
    rw [h,dist_self] at this
    exact zero_ne_one this
  let W : Finset (E d) := univ.image p
  have hW : W.card = b := by rw [card_image_of_injective _ hinj]; simp
  have hm (i : Fin b) : p i ∈ W := mem_image_of_mem _ (mem_univ i)
  have hs : ∀ x ∈ W, ∀ y ∈ W, x ≠ y → dist x y = 1 := by
    intro x hx y hy hne
    obtain ⟨i,-,rfl⟩ := mem_image.mp hx
    obtain ⟨j,-,rfl⟩ := mem_image.mp hy
    exact hp i j fun h => hne (by rw [h])
  let a : W := ⟨p ⟨0,hb⟩,hm _⟩
  have h : spread' p = directions a := by
    refine le_antisymm (span_le.mpr ?_) (span_le.mpr ?_)
    · rintro _ ⟨q,rfl⟩
      have := sub_mem (direction_mem a ⟨p q.1,hm _⟩) (direction_mem a ⟨p q.2,hm _⟩)
      simpa using this
    · rintro _ ⟨⟨⟨w,hw⟩,_⟩,rfl⟩
      obtain ⟨i,-,rfl⟩ := mem_image.mp hw
      exact subset_span ⟨(i,⟨0,hb⟩),rfl⟩
  rw [h,directions_dim a (simplex_affine hs),hW]

include hp in
/-- With `d` or `d+1` anchors one more coordinate is enough, and it vanishes for `d+1`. -/
theorem exists_height (hd : 0 < d) (hbd : b = d ∨ b = d+1) : ∃ l : E d → ℝ, (b = d+1 → ∀ x, l x = 0) ∧
    ∀ x y, ∑ k, gap p x k * gap p y k + l x * l y = load p x * load p y / b + (1 - dist x y^2) := by
  have hb : 0 < b := by omega
  have h1 := spread_dim hp hb
  have h2 := finrank_add_finrank_orthogonal (spread' p)
  rw [h1,show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin] at h2
  have hs : (0:ℝ) ≤ 2 := by norm_num
  rcases hbd with rfl | rfl
  · obtain ⟨n,hn0,hn⟩ := finrank_eq_one_iff'.mp (show Module.finrank ℝ (spread' p)ᗮ = 1 by omega)
    let P := (spread' p)ᗮ.starProjection
    have hex (z : E b) : ∃ c : ℝ, P z = c • n.val := by
      obtain ⟨c,hc⟩ := hn ⟨P z,starProjection_apply_mem _ z⟩
      exact ⟨c,(congrArg Subtype.val hc).symm⟩
    choose c hc using hex
    refine ⟨fun x => Real.sqrt 2 * ‖n.val‖ * c (x - middle p),fun h => by omega,fun x y => ?_⟩
    rw [← chart hp hb]
    congr 1
    change _ = ⟪P _,P _⟫_ℝ * 2
    rw [hc,hc,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    linear_combination c (x - middle p) * c (y - middle p) * ‖n.val‖^2 * Real.mul_self_sqrt hs
  · refine ⟨fun _ => 0,fun _ _ => rfl,fun x y => ?_⟩
    have h3 : (spread' p)ᗮ = ⊥ := finrank_eq_zero.mp (by omega)
    rw [← chart hp hb]
    have h4 : (spread' p)ᗮ.starProjection (x - middle p) = 0 := by
      have h5 := starProjection_apply_mem (spread' p)ᗮ (x - middle p)
      exact (Submodule.eq_bot_iff _).mp h3 _ h5
    rw [h4]
    simp

end

#print axioms exists_height
end ContactProofs.PaperA
