/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.EnergyBound

/-! # The strain of the regular cross-polytope

After subtracting one trivial field, twice the squared norm of the pole velocities is at most the
strain (Theorem `th:conditioning`). -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

theorem strain_sub_trivial (X : Finset (E d)) (v : E d → E d) (b : E d) (W : E d →ₗ[ℝ] E d)
    (hW : ∀ x, ⟪W x, x⟫ = 0) : strain X (fun x => v x - (b + W x)) = strain X v := by
  refine sum_congr rfl fun a _ => ?_
  have h2 : v a.1 - (b + W a.1) - (v a.2 - (b + W a.2)) = (v a.1 - v a.2) - W (a.1 - a.2) := by
    rw [map_sub]; abel
  rw [h2, inner_sub_right, real_inner_comm (W _), hW, sub_zero]

theorem strain_cross (v : E d → E d) : strain (cross d) v =
    ∑ i, ∑ j, if i = j then 0 else ∑ s : Bool, ∑ t : Bool,
      ⟪vertex (i,s) - vertex (j,t), v (vertex (i,s)) - v (vertex (j,t))⟫^2 := by
  have h1 : (cross d).offDiag = ((univ : Finset (Fin d × Bool)).offDiag).image
      (Prod.map vertex vertex) := by
    ext ⟨a,b⟩
    simp only [mem_offDiag,mem_image,Prod.exists,Prod.map_apply,Prod.mk.injEq,mem_univ,true_and,
      cross]
    constructor
    · rintro ⟨⟨i,s,rfl⟩,⟨j,t,rfl⟩,h⟩
      exact ⟨i,s,j,t,fun h' => h (congrArg vertex h'),rfl,rfl⟩
    · rintro ⟨i,s,j,t,h,rfl,rfl⟩
      exact ⟨⟨i,s,rfl⟩,⟨j,t,rfl⟩,fun h' => h ((vertex_injective d) h')⟩
  rw [strain,h1,sum_image fun a _ b _ h => ((vertex_injective d).prodMap (vertex_injective d)) h]
  have h2 : (univ : Finset (Fin d × Bool)).offDiag = univ.filter fun a => a.1 ≠ a.2 := by
    ext a; simp
  rw [h2,sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    refine sum_eq_zero fun s _ => sum_eq_zero fun t _ => ?_
    simp [vertex_contact]
  · rw [if_neg hij]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    simp only [Prod.map_fst,Prod.map_snd]
    rw [if_pos (fun h => hij (congrArg Prod.fst h)),if_pos ((vertex_contact i j s t).mpr (Ne.symm hij))]

theorem square_pairs (hd : 3 ≤ d) (a : Fin d → ℝ) :
    2 * ∑ i, a i^2 ≤ ∑ i, ∑ j, if i = j then 0 else (a i + a j)^2 := by
  have h1 : ∑ i, ∑ j, (if i = j then 0 else (a i + a j)^2) =
      ∑ i, ∑ j, ((a i^2 + a j^2 + 2*(a i * a j)) - if i = j then 4*a i^2 else 0) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with h
    · subst h; ring
    · ring
  rw [h1]
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_sum,← sum_mul]
  have h2 : (3:ℝ) ≤ d := by exact_mod_cast hd
  have h3 : 0 ≤ ∑ i, a i^2 := sum_nonneg fun i _ => sq_nonneg _
  nlinarith [sq_nonneg (∑ i, a i),mul_le_mul_of_nonneg_right h2 h3]

theorem cross_strain (hd : 3 ≤ d) (v : E d → E d) :
    ∃ (b : E d) (W : E d →ₗ[ℝ] E d), (∀ x, ⟪W x, x⟫ = 0) ∧
      2 * ∑ x ∈ cross d, ‖v x - (b + W x)‖^2 ≤ strain (cross d) v := by
  have r0 : Real.sqrt 2 ≠ 0 := by positivity
  have r2 : Real.sqrt 2^2 = 2 := Real.sq_sqrt (by norm_num)
  let p := fun i => v (axis i)
  let m := fun i => v (-axis i)
  let b : E d := WithLp.toLp 2 fun i => (p i i + m i i)/2
  let w : Fin d → Fin d → ℝ := fun j i => Real.sqrt 2 * ((p i j - m i j) - (p j i - m j i))/4
  let W := skewMap w
  have hW : ∀ x, ⟪W x, x⟫ = 0 := skewMap_skew w fun k l => by simp only [w]; ring
  refine ⟨b,W,hW,?_⟩
  let β : Fin d → Fin d → ℝ := fun i j => (p i j + m i j)/2 - (p j j + m j j)/2
  let α : Fin d → Fin d → ℝ := fun i j => ((p i j - m i j) + (p j i - m j i))/4
  have hax (i j) : W (axis i) j = ((p i j - m i j) - (p j i - m j i))/4 := by
    change skewMap w (axis i) j = _
    rw [skewMap_apply,sum_eq_single i]
    · rw [axis_apply,if_pos rfl]; simp only [w]; field_simp
    · intro k _ hk
      rw [axis_apply,if_neg hk,mul_zero]
    · simp
  let u : E d → E d := fun x => v x - (b + W x)
  have hu (i : Fin d) (s : Bool) (j : Fin d) :
      u (vertex (i,s)) j = β i j + (if s then 1 else -1) * α i j := by
    cases s
    · simp only [u,vertex,Bool.false_eq_true,if_false,PiLp.sub_apply,PiLp.add_apply,map_neg,
        PiLp.neg_apply,hax]
      simp only [b,β,α,p,m]; ring
    · simp only [u,vertex,if_true,PiLp.sub_apply,PiLp.add_apply,hax]
      simp only [b,β,α,p,m]; ring
  have hβ (i) : β i i = 0 := by simp only [β]; ring
  have hα (i j) : α i j = α j i := by simp only [α]; ring
  have ax : ∀ (x : E d) (k : Fin d), ⟪axis k, x⟫ = x k / Real.sqrt 2 := by
    intro x k
    rw [real_inner_comm, axis_inner]
    ring
  have vx (x : E d) (k : Fin d) (s : Bool) :
      ⟪vertex (k,s), x⟫ = (if s then (1:ℝ) else -1) * x k / Real.sqrt 2 := by
    cases s <;> simp [vertex,inner_neg_left,ax,neg_div]
  have four (i j : Fin d) : ∑ s : Bool, ∑ t : Bool,
      ⟪vertex (i,s) - vertex (j,t), u (vertex (i,s)) - u (vertex (j,t))⟫^2 =
      2*((α i i + α j j)^2 + β i j^2 + β j i^2 + 4*α i j^2) := by
    have key (s t : Bool) : ⟪vertex (i,s) - vertex (j,t), u (vertex (i,s)) - u (vertex (j,t))⟫^2 =
        ((if s then (1:ℝ) else -1)*(u (vertex (i,s)) i - u (vertex (j,t)) i) -
          (if t then (1:ℝ) else -1)*(u (vertex (i,s)) j - u (vertex (j,t)) j))^2/2 := by
      have : ⟪vertex (i,s) - vertex (j,t), u (vertex (i,s)) - u (vertex (j,t))⟫ =
          ((if s then (1:ℝ) else -1)*(u (vertex (i,s)) i - u (vertex (j,t)) i) -
          (if t then (1:ℝ) else -1)*(u (vertex (i,s)) j - u (vertex (j,t)) j))/Real.sqrt 2 := by
        generalize u (vertex (i,s)) = y
        generalize u (vertex (j,t)) = z
        rw [inner_sub_left,vx,vx]
        simp only [PiLp.sub_apply]
        ring
      rw [this,div_pow,r2]
    simp only [key,Fintype.sum_bool,hu,hβ,hα j i]
    simp
    ring
  have hn : ∑ x ∈ cross d, ‖v x - (b + W x)‖^2 = 2 * ∑ i, ∑ j, (β i j^2 + α i j^2) := by
    rw [cross,sum_image fun a _ b _ h => (vertex_injective d) h,Fintype.sum_prod_type,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    change ‖u _‖^2 + ‖u _‖^2 = _
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hu,hu]; simp; ring
  rw [hn,← strain_sub_trivial (cross d) v b W hW,strain_cross]
  change _ ≤ ∑ i, ∑ j, if i = j then 0 else ∑ s : Bool, ∑ t : Bool,
      ⟪vertex (i,s) - vertex (j,t), u (vertex (i,s)) - u (vertex (j,t))⟫^2
  simp only [four]
  have h1 : ∑ i, ∑ j, (if i = j then 0 else
      2*((α i i + α j j)^2 + β i j^2 + β j i^2 + 4*α i j^2)) =
      2*(∑ i, ∑ j, if i = j then 0 else (α i i + α j j)^2) + 2*(∑ i, ∑ j, β i j^2) +
      2*(∑ i, ∑ j, β j i^2) + 8*(∑ i, ∑ j, α i j^2) - 8*(∑ i, α i i^2) := by
    have : ∑ i, α i i^2 = ∑ i, ∑ j, if i = j then α i j^2 else 0 := by simp
    rw [this]
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with h
    · subst h; rw [hβ]; ring
    · ring
  rw [h1,sum_comm (f := fun i j => β j i^2)]
  simp only [sum_add_distrib]
  have h2 := square_pairs hd fun i => α i i
  have h3 : ∑ i, α i i^2 ≤ ∑ i, ∑ j, α i j^2 :=
    sum_le_sum fun i _ => single_le_sum (f := fun j => α i j^2) (fun j _ => sq_nonneg _) (mem_univ i)
  linarith

#print axioms cross_strain
end ContactProofs.PaperA
