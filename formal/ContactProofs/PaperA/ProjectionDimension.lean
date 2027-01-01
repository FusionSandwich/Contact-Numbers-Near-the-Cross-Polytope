/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Statements

/-! # Euclidean realization of a projection of given trace -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}

/-- An isometric inclusion of a finite-dimensional inner product space,
padding an orthonormal expansion by zeroes. -/
theorem pad_euclidean {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (h : Module.finrank ℝ V ≤ d) :
    ∃ f : V → E d, Isometry f := by
  let n := Module.finrank ℝ V
  let g := (stdOrthonormalBasis ℝ V).repr
  let e : Fin n → Fin d := fun i => ⟨i.val,lt_of_lt_of_le i.isLt h⟩
  have hinj : Function.Injective e := by
    intro i j he
    exact Fin.ext (congrArg (fun k : Fin d => k.val) he)
  let f := fun x : V => (WithLp.toLp 2 (fun i : Fin d =>
    if hi : i.val < n then g x ⟨i.val,hi⟩ else 0) : E d)
  have he (x : V) (i : Fin n) : f x (e i) = g x i := by
    change (if hi : i.val < n then g x ⟨i.val,hi⟩ else 0) = g x i
    rw [dif_pos i.isLt]
  have hz (x : V) (i : Fin d) (hi : i ∉ Set.range e) : f x i = 0 := by
    have hn : ¬ i.val < n := fun ht => hi ⟨⟨i.val,ht⟩,Fin.ext rfl⟩
    change (if hh : i.val < n then g x ⟨i.val,hh⟩ else 0) = 0
    rw [dif_neg hn]
  refine ⟨f,Isometry.of_dist_eq fun x y => ?_⟩
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← g.isometry.dist_eq x y,EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq]
  symm
  exact Fintype.sum_of_injective e hinj _ _
    (fun i hi => by rw [hz x i hi,hz y i hi,dist_self]; norm_num)
    (fun i => by rw [he,he])

theorem projection_trace (P : Matrix ι ι ℝ) (hp : P * P = P) :
    (Module.finrank ℝ (toEuclideanLin P).range : ℝ) = P.trace := by
  let b := (EuclideanSpace.basisFun ι ℝ).toBasis
  let g := Matrix.toLin b b P
  have hg : LinearMap.IsProj g.range g := by
    constructor
    · intro x
      exact ⟨x,rfl⟩
    · rintro _ ⟨x,rfl⟩
      unfold g
      rw [← Matrix.toLin_mul_apply,hp]
  change (Module.finrank ℝ g.range : ℝ) = P.trace
  rw [← hg.trace,LinearMap.trace_eq_matrix_trace ℝ b]
  exact congrArg Matrix.trace ((Matrix.toLin b b).symm_apply_apply P)

/-- A family of projected coordinate vectors fits into dimension d as soon
as the trace of the projection is at most d. -/
theorem projection_realization (P : Matrix ι ι ℝ) (hp : P * P = P)
    (ht : P.trace ≤ d) :
    ∃ f : ι → E d, ∀ i j, dist (f i) (f j)^2 = ∑ k, (P k i - P k j)^2 := by
  have h : Module.finrank ℝ (toEuclideanLin P).range ≤ d := by
    rw [← projection_trace P hp] at ht
    exact_mod_cast ht
  obtain ⟨g,hg⟩ := pad_euclidean h
  let v : ι → EuclideanSpace ℝ ι := fun i => WithLp.toLp 2 (fun k => P k i)
  have hm (i : ι) : v i ∈ (toEuclideanLin P).range := by
    refine ⟨v i,?_⟩
    ext k
    change (∑ a, P k a * P a i) = P k i
    exact congrFun (congrFun hp k) i
  refine ⟨fun i => g ⟨v i,hm i⟩,fun i j => ?_⟩
  rw [hg.dist_eq]
  change dist (v i) (v j)^2 = _
  rw [EuclideanSpace.dist_sq_eq]
  apply sum_congr rfl
  intro k _
  rw [Real.dist_eq,sq_abs]

#print axioms pad_euclidean
#print axioms projection_trace
#print axioms projection_realization

end ContactProofs.PaperA
