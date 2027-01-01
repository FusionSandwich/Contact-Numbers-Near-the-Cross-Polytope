/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FieldConstant
import ContactProofs.PaperA.TripleClassification

/-! # The corrected companion field

Moving the companion normal to its pole rows leaves one common residual on its caps. A symmetric
matrix with zero diagonal, applied with one sign to the poles and the other to the additions,
removes that residual and changes only the rows between poles. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n f : ℕ} {X : Finset (E d)}

/-- The average of the coordinates in `S`, as a vector. -/
def avgVec (S : Finset (Fin d)) : E d := WithLp.toLp 2 fun i => if i ∈ S then (S.card:ℝ)⁻¹ else 0

theorem avgVec_inner {S : Finset (Fin d)} (hS : 0 < S.card) {y : E d} {c : ℝ} (h : ∀ i ∈ S, y i = c) :
    ⟪avgVec S, y⟫ = c := by
  rw [real_inner_comm, PiLp.inner_apply]
  simp only [avgVec, RCLike.inner_apply, conj_trivial, ite_mul, zero_mul, sum_ite_mem, univ_inter]
  rw [sum_congr rfl fun i hi => by rw [h i hi], sum_const, nsmul_eq_mul]
  have : (S.card:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  field_simp

theorem avgVec_apply (S : Finset (Fin d)) (i : Fin d) :
    avgVec S i = if i ∈ S then (S.card:ℝ)⁻¹ else 0 := rfl

/-- The symmetric operator `y ↦ ω (⟪a,y⟫ b + ⟪b,y⟫ a)`. -/
def pairOp (ω : ℝ) (a b y : E d) : E d := ω • (⟪a, y⟫ • b + ⟪b, y⟫ • a)

theorem pairOp_inner (ω : ℝ) (a b y z : E d) :
    ⟪z, pairOp ω a b y⟫ = ω * (⟪a, y⟫ * ⟪b, z⟫ + ⟪b, y⟫ * ⟪a, z⟫) := by
  rw [pairOp, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right,
    real_inner_comm b z, real_inner_comm a z]

theorem inner_vertex_abs (a : E d) (i : Fin d) (σ : Bool) : |⟪a, vertex (i,σ)⟫| = |a i| / Real.sqrt 2 := by
  have h : ⟪a, axis i⟫ = a i / Real.sqrt 2 := by
    rw [axis, EuclideanSpace.inner_single_right]; simp [div_eq_mul_inv, mul_comm]
  have h2 : (0:ℝ) < Real.sqrt 2 := by positivity
  cases σ <;> simp [vertex, h, abs_div, abs_of_pos h2]

/-- Poles move by `H`, additions by `-H`, and `x` has the extra velocity `m`. -/
def twist (ω : ℝ) (a b x m : E d) (y : E d) : E d :=
  if y ∈ cross d then pairOp ω a b y else (if y = x then m else 0) - pairOp ω a b y

variable {ω N : ℝ} {a b x m : E d}

theorem twist_poles (h0 : 0 < N) (hab : ∀ i, a i * b i = 0) (ha : ∀ i, |a i| ≤ 1/N) (hb : ∀ i, |b i| ≤ 1/N)
    {y z : E d} (hy : y ∈ cross d) (hz : z ∈ cross d) :
    |⟪y - z, twist ω a b x m y - twist ω a b x m z⟫| ≤ 2*|ω|/N^2 := by
  obtain ⟨⟨i,σ⟩,-,rfl⟩ := mem_image.mp hy
  obtain ⟨⟨j,τ⟩,-,rfl⟩ := mem_image.mp hz
  rw [twist, twist, if_pos hy, if_pos hz]
  have hv : ∀ (i : Fin d) (σ : Bool), ⟪a, vertex (i,σ)⟫ * ⟪b, vertex (i,σ)⟫ = 0 := fun i σ => by
    rw [← abs_eq_zero, abs_mul, inner_vertex_abs, inner_vertex_abs, div_mul_div_comm, ← abs_mul, hab]
    simp
  have r2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc : ∀ (i j : Fin d) (σ τ : Bool), |⟪a, vertex (i,σ)⟫ * ⟪b, vertex (j,τ)⟫| ≤ 1/(2*N^2) := by
    intro i j σ τ
    rw [abs_mul, inner_vertex_abs, inner_vertex_abs, div_mul_div_comm, r2,
      show 1/(2*N^2) = 1/N*(1/N)/2 by field_simp]
    exact div_le_div_of_nonneg_right (mul_le_mul (ha i) (hb j) (abs_nonneg _) (by positivity)) two_pos.le
  have h1 := hv i σ
  have h2 := hv j τ
  have h3 := hc i j σ τ
  have h4 := hc j i τ σ
  simp only [inner_sub_left, inner_sub_right, pairOp_inner]
  set ay := ⟪a, vertex (i,σ)⟫
  set az := ⟪a, vertex (j,τ)⟫
  set by' := ⟪b, vertex (i,σ)⟫
  set bz := ⟪b, vertex (j,τ)⟫
  have e1 : ω*(ay*by' + by'*ay) - ω*(ay*bz + by'*az) - (ω*(az*by' + bz*ay) - ω*(az*bz + bz*az)) =
      -(2*ω)*(ay*bz + az*by') + 2*ω*(ay*by') + 2*ω*(az*bz) := by ring
  rw [e1, h1, h2, mul_zero, add_zero, add_zero, abs_mul, abs_neg, abs_mul, abs_two,
    show 2*|ω|/N^2 = 2 * |ω| * (1/(2*N^2) + 1/(2*N^2)) by field_simp; ring]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h3 h4)) (by positivity)

theorem twist_mixed (hab : ∀ i, a i * b i = 0) {y z : E d} (hy : y ∉ cross d)
    (h : ⟪a, y⟫ * ⟪b, y⟫ = 0) (hz : z ∈ cross d) :
    ⟪y - z, twist ω a b x m y - twist ω a b x m z⟫ = ⟪y - z, if y = x then m else 0⟫ := by
  obtain ⟨⟨j,τ⟩,-,rfl⟩ := mem_image.mp hz
  rw [twist, twist, if_neg hy, if_pos hz]
  have hv : ⟪a, vertex (j,τ)⟫ * ⟪b, vertex (j,τ)⟫ = 0 := by
    rw [← abs_eq_zero, abs_mul, inner_vertex_abs, inner_vertex_abs, div_mul_div_comm, ← abs_mul, hab]
    simp
  rw [sub_sub, inner_sub_right, sub_eq_self, inner_add_right]
  simp only [inner_sub_left, pairOp_inner]
  linear_combination 2*ω*h - 2*ω*hv

theorem twist_additions {y z : E d} (hy : y ∉ cross d) (hz : z ∉ cross d) :
    ⟪y - z, twist ω a b x m y - twist ω a b x m z⟫ =
      ⟪y - z, (if y = x then m else 0) - if z = x then m else 0⟫ -
        2*ω*(⟪a, y⟫ - ⟪a, z⟫)*(⟪b, y⟫ - ⟪b, z⟫) := by
  rw [twist, twist, if_neg hy, if_neg hz]
  simp only [inner_sub_left, inner_sub_right, pairOp_inner]
  ring

/-- The lower bound for a set. -/
theorem set_constant (hn : X.card = n+1) (hX : Separated X) (hf : contacts X = f) (hr : Rigid X)
    {v : E d → E d} {κ M : ℝ} (hκ : 0 < κ) (hκM : 48*κ ≤ M)
    (hc : ∀ x ∈ X, ∀ y ∈ X, dist x y = 1 → |⟪x - y, v x - v y⟫| ≤ κ) {a b : E d} (ha : a ∈ X) (hb : b ∈ X)
    (hab : dist a b ^ 2 ≤ 3) (hM : M ≤ |⟪a - b, v a - v b⟫|) {C : ℝ} (h : WorksWith C 1 d (n+1) f) :
    M ≤ 240 * (C * κ) := by
  obtain ⟨p,hp,rfl⟩ := exists_label hn hX
  have hm : ∀ i, p i ∈ univ.image p := fun i => mem_image_of_mem _ (mem_univ i)
  obtain ⟨i,_,rfl⟩ := mem_image.mp ha
  obtain ⟨j,_,rfl⟩ := mem_image.mp hb
  have hf' : (pairsL 0 p).card = f := by rw [← hp.contacts, hf]
  exact linear_constant (u := v ∘ p) hf' hp
    (isolated_of_second hp hf' (rigidL_of_rigid hp.injective hr).second) hκ hκM
    (fun i j hij => hc _ (hm i) _ (hm j) hij) hab hM (h.near p)

#print axioms set_constant
#print axioms twist_poles

end ContactProofs.PaperA
