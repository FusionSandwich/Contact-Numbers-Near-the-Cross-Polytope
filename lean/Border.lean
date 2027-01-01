/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.V6Values

/-! A bordered obstruction from a single ordinary line.
The final theorem derives the factorization from Euclidean coordinates and
uses the two canonical incidence tables. Graph generation remains external.
-/
open Matrix
namespace ContactProofs.PaperA.V6.Border
abbrev I := Fin 10
abbrev J := Fin 13

/-- The minors may use different row and column labels. -/
theorem border_minor (B : Matrix I J ℝ) (C : Matrix J I ℝ)
    (D S : Matrix J J ℝ)
    (hS : S = D - C * B) (hr : (fromBlocks 1 B C D).rank ≤ 11)
    (i j b : J) :
    S i j * S b b = S i b * S b j := by
  let u : Fin 2 → J := ![i,b]
  let v : Fin 2 → J := ![j,b]
  let X := (fromBlocks 1 B C D).submatrix (Sum.map (id : I → I) u) (Sum.map (id : I → I) v)
  have hx : X.rank ≤ 11 := (rank_submatrix_le _ _ _).trans hr
  have hz : X.det = 0 := by
    by_contra h
    have hu : IsUnit X := by
      rw [Matrix.isUnit_iff_isUnit_det]
      exact isUnit_iff_ne_zero.mpr h
    rw [rank_of_isUnit X hu] at hx
    norm_num [I] at hx
  have eq : S.submatrix u v =
      D.submatrix u v - C.submatrix u id * B.submatrix id v := by
    rw [hS, ← Matrix.submatrix_mul C B u id v Function.bijective_id]
    rfl
  unfold X at hz
  rw [fromBlocks_submatrix_sumMap, submatrix_id_id, det_fromBlocks_one₁₁, ← eq,
      det_fin_two, sub_eq_zero] at hz
  exact hz

/-- For each of the three incidences, choose two further lines through that
point. The pairwise Schur entries are products with negative sign. -/
def Pencil (S : Matrix J J ℝ) (b i : J) (x : ℝ) : Prop :=
  0 < x ∧ ∃ j k : J, ∃ y z : ℝ, 0 < y ∧ 0 < z ∧
    S i j = -(x*y) ∧ S i k = -(x*z) ∧ S j k = -(y*z) ∧ S j b = S b j

theorem pencil_square {S : Matrix J J ℝ} {b i : J} {x : ℝ}
    (corner : S b b = -10)
    (minor : ∀ a c, S a c * S b b = S a b * S b c)
    (p : Pencil S b i x) : 10*x^2 = (S i b)^2 := by
  obtain ⟨_,j,k,y,z,hy,hz,xy,xz,yz,sym⟩ := p
  have a := minor i j
  have c := minor i k
  have e := minor j k
  rw [xy,corner] at a
  rw [xz,corner] at c
  rw [yz,corner,sym] at e
  have g : 10*y*z*(10*x^2 - (S i b)^2) = 0 := by
    linear_combination (-(x*z)*(-10)) * a + (S i b * S b j) * c - (S i b)^2 * e
  exact sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left (by positivity))

/-- Eleven feature columns and just one ordinary line suffice for both
admissible orders in dimension nine, including the added isolate case. -/
theorem impossible (B : Matrix I J ℝ) (C : Matrix J I ℝ)
    (D S : Matrix J J ℝ) (U : Matrix (I ⊕ J) (Fin 11) ℝ)
    (V : Matrix (Fin 11) (I ⊕ J) ℝ)
    (fac : fromBlocks 1 B C D = U * V) (hS : S = D - C * B)
    (b i : J) (x y z : ℝ)
    (corner : S b b = -10) (sym : S b i = S i b)
    (border : S i b = 1 + x + y + z)
    (diag : S i i = 1 - x^2 - y^2 - z^2)
    (p : Pencil S b i x) (q : Pencil S b i y) (r : Pencil S b i z) : False := by
  have hr : (fromBlocks 1 B C D).rank ≤ 11 := by
    rw [fac]
    exact (rank_mul_le_left _ _).trans (U.rank_le_card_width.trans (by simp))
  have minor := fun a c => border_minor B C D S hS hr a c b
  have a := pencil_square corner minor p
  have c := pencil_square corner minor q
  have e := pencil_square corner minor r
  have g := minor i i
  rw [diag,corner,sym] at g
  have sq : (S i b)^2 = 5 := by nlinarith only [a,c,e,g]
  have big : ∀ t : ℝ, 0 < t → 10*t^2 = (S i b)^2 → 1/2 < t := by
    intro t ht he
    by_contra! hh
    nlinarith only [he,sq,mul_nonneg ht.le (sub_nonneg.mpr hh),hh]
  have lower : 5/2 < S i b := by
    linarith only [border,big _ p.1 a,big _ q.1 c,big _ r.1 e]
  nlinarith only [lower,sq,sq_nonneg (S i b - 5/2)]

#print axioms border_minor
#print axioms pencil_square
#print axioms impossible
end ContactProofs.PaperA.V6.Border

namespace ContactProofs.PaperA.V6.Border
open Finset
abbrev K := I ⊕ J
abbrev b : J := 12
abbrev l : J := 9
def caseIndex (s : Fin 2) : Fin 3 := ⟨s.val, by omega⟩
def inc (s : Fin 2) (i : J) (t : I) : Bool :=
  canonicalAdj (caseIndex s) (9+i.val) (if t = 9 then 21 else t.val)
def join (s : Fin 2) (i j : J) : Bool :=
  canonicalAdj (caseIndex s) (9+i.val) (9+j.val)
def point (s : Fin 2) (p : Fin 3) : I :=
  if p = 0 then 0 else if p = 1 then (if s = 0 then 4 else 6) else (if s = 0 then 7 else 8)
def peer (s : Fin 2) (p : I) (c : ℕ) : J :=
  ⟨(3*c+incidence (caseIndex s) p.val c)%13,Nat.mod_lt _ (by decide)⟩

def UniquePivot (s : Fin 2) (i j : J) (p : I) : Prop :=
  i ≠ b ∧ j ≠ b ∧ i ≠ j ∧ join s i j = false ∧
    inc s i p = true ∧ inc s j p = true ∧
    ∀ t, t ≠ p → inc s i t = false ∨ inc s j t = false
instance (s : Fin 2) (i j : J) (p : I) : Decidable (UniquePivot s i j p) := by
  unfold UniquePivot
  infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem support_table : ∀ s : Fin 2,
    (univ.filter (fun t : I => inc s l t = true)) =
      {point s 0, point s 1, point s 2} ∧
    point s 0 ≠ point s 1 ∧ point s 0 ≠ point s 2 ∧ point s 1 ≠ point s 2 ∧
    ∀ m, let p := point s m
         let j := peer s p 1
         let k := peer s p 2
         UniquePivot s l j p ∧ UniquePivot s l k p ∧ UniquePivot s j k p := by
  decide +kernel

/-- Necessary conditions on the two remaining blocks, with the border at 12. -/
structure Shape (s : Fin 2) (B : Matrix I J ℝ) (D : Matrix J J ℝ) : Prop where
  ones : ∀ t, B t b = 1
  neg : ∀ i, i ≠ b → ∀ t, inc s i t = true → B t i < 0
  zero : ∀ i, i ≠ b → ∀ t, inc s i t = false → B t i = 0
  corner : D b b = 0
  right : ∀ i, i ≠ b → D i b = 1
  bottom : ∀ i, i ≠ b → D b i = 1
  diag : D l l = 1
  off : ∀ i j, i ≠ b → j ≠ b → i ≠ j → join s i j = false → D i j = 0

def residual (B : Matrix I J ℝ) (D : Matrix J J ℝ) : Matrix J J ℝ :=
  D - Bᵀ * B
variable {s : Fin 2} {B : Matrix I J ℝ} {D : Matrix J J ℝ}

theorem residual_entry (H : Shape s B D) {i j : J} {p : I}
    (hp : UniquePivot s i j p) :
    residual B D i j = -((-B p i)*(-B p j)) := by
  obtain ⟨hi,hj,hij,hz,_,_,hu⟩ := hp
  change D i j - (Bᵀ * B) i j = _
  simp only [H.off i j hi hj hij hz, Matrix.mul_apply, transpose_apply]
  rw [sum_eq_single p]
  · ring
  · intro t _ ht
    rcases hu t ht with he|he
    · rw [H.zero i hi t he,zero_mul]
    · rw [H.zero j hj t he,mul_zero]
  · simp

theorem residual_sym (H : Shape s B D) (i : J) (hi : i ≠ b) :
    residual B D b i = residual B D i b := by
  simp [residual, H.right i hi, H.bottom i hi, Matrix.mul_apply, H.ones]

theorem graph_pencil (H : Shape s B D) (m : Fin 3) :
    Pencil (residual B D) b l (-B (point s m) l) := by
  obtain ⟨a,c,e⟩ := (support_table s).2.2.2.2 m
  let p := point s m
  let j := peer s p 1
  let k := peer s p 2
  refine ⟨neg_pos.mpr (H.neg l a.1 p a.2.2.2.2.1),j,k,-B p j,-B p k,
    neg_pos.mpr (H.neg j a.2.1 p a.2.2.2.2.2.1),
    neg_pos.mpr (H.neg k c.2.1 p c.2.2.2.2.2.1), residual_entry H a,
    residual_entry H c,residual_entry H e,(residual_sym H j a.2.1).symm⟩

theorem ordinary_sum (H : Shape s B D) (f : ℝ → ℝ) (hf : f 0 = 0) :
    ∑ t, f (B t l) = f (B (point s 0) l) + f (B (point s 1) l) + f (B (point s 2) l) := by
  obtain ⟨ht,h01,h02,h12,_⟩ := support_table s
  calc
    _ = ∑ t ∈ univ.filter (fun t : I => inc s l t = true), f (B t l) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro t ht' he
      simp only [mem_filter,ht',true_and] at he
      rw [H.zero l (by decide) t (Bool.eq_false_iff.mpr he),hf]
    _ = _ := by simp [ht,h01,h02,h12,add_assoc]

/-- The two reconstructed 22-site graphs, in canonical order with the
tenth pivot the added isolate or the unique special centre. -/
theorem excluded (H : Shape s B D) (U : Matrix K (Fin 11) ℝ) (V : Matrix (Fin 11) K ℝ)
    (fac : fromBlocks 1 B Bᵀ D = U * V) : False := by
  have hn : l ≠ b := by decide
  apply impossible B Bᵀ D (residual B D) U V fac rfl b l
    (-B (point s 0) l) (-B (point s 1) l) (-B (point s 2) l)
  · simp [residual,H.corner,Matrix.mul_apply,H.ones,I]
  · exact residual_sym H l hn
  · change D l b - (Bᵀ * B) l b = _
    simp only [Matrix.mul_apply,transpose_apply,H.ones,H.right l hn,mul_one]
    rw [ordinary_sum H (fun x => x) rfl]
    ring
  · change D l l - (Bᵀ * B) l l = _
    simp only [Matrix.mul_apply,transpose_apply,H.diag]
    rw [ordinary_sum H (fun x => x*x) (by simp)]
    ring
  · exact graph_pencil H 0
  · exact graph_pencil H 1
  · exact graph_pencil H 2

#print axioms support_table
#print axioms excluded
end ContactProofs.PaperA.V6.Border

namespace ContactProofs.PaperA.V6.Border
open Finset
noncomputable section
def score (x y : E 9) : ℝ := 1 - dist x y ^ 2 / 2
def left (x : E 9) : Fin 11 → ℝ :=
  Fin.cons 1 (Fin.cons (‖x‖^2) (fun i : Fin 9 => x i))
def right (x : E 9) : Fin 11 → ℝ :=
  Fin.cons (1-‖x‖^2/2) (Fin.cons (-1/2) (fun i : Fin 9 => x i))
def extraL : Fin 11 → ℝ := Fin.cons 0 (Fin.cons (-2) (fun _ : Fin 9 => 0))
def extraR : Fin 11 → ℝ := Fin.cons 1 (Fin.cons 0 (fun _ : Fin 9 => 0))

theorem feature (x y : E 9) :
    ∑ i, left x i * right y i = score x y := by
  have hd : dist x y ^ 2 = ‖x‖^2 + ‖y‖^2 - 2 * ∑ i, x i * y i := by
    rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq,Finset.mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [Real.dist_eq,sq_abs]
    ring
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [left,right,Fin.cons_zero,Fin.cons_succ,score,hd]
  ring

/-- No Euclidean realization of either canonical terminal, in the normalization
of the article. The dummy value at L b is never used. We impose no constraints
on the distances between two lines joined by a noncontact. -/
theorem no_realization (s : Fin 2) (P : I → E 9) (L : J → E 9)
    (core : ∀ t u, t ≠ u → dist (P t) (P u) ^ 2 = 2)
    (gap : ∀ i, i ≠ b → ∀ t, inc s i t = true → 2 < dist (P t) (L i) ^ 2)
    (touch : ∀ i, i ≠ b → ∀ t, inc s i t = false → dist (P t) (L i) ^ 2 = 2)
    (meet : ∀ i j, i ≠ b → j ≠ b → i ≠ j → join s i j = false →
      dist (L i) (L j) ^ 2 = 2) : False := by
  let B : Matrix I J ℝ := Matrix.of (fun t i => if i = b then 1 else score (P t) (L i))
  let D : Matrix J J ℝ := Matrix.of (fun i j =>
    if i = b then (if j = b then 0 else 1) else if j = b then 1 else score (L i) (L j))
  have H : Shape s B D := by
    constructor
    · intro t; simp [B]
    · intro i hi t h
      simp only [B, of_apply, if_neg hi, score]
      linarith only [gap i hi t h]
    · intro i hi t h
      simp [B,hi,score,touch i hi t h]
    · simp [D]
    · intro i hi; simp [D,hi]
    · intro i hi; simp [D,hi]
    · simp [D,show l ≠ b by decide,score]
    · intro i j hi hj hij hz
      simp [D,hi,hj,score,meet i j hi hj hij hz]
  let U : Matrix K (Fin 11) ℝ := Matrix.of (Sum.elim (fun t => left (P t))
    (fun i => if i = b then extraL else left (L i)))
  let V : Matrix (Fin 11) K ℝ := (Matrix.of (Sum.elim (fun t => right (P t))
    (fun i => if i = b then extraR else right (L i))))ᵀ
  have br (x : E 9) : ∑ i, left x i * extraR i = 1 := by
    simp [left,extraR,Fin.sum_univ_succ]
  have bl (x : E 9) : ∑ i, extraL i * right x i = 1 := by
    simp [right,extraL,Fin.sum_univ_succ]
    <;> norm_num
  have bb : ∑ i, extraL i * extraR i = 0 := by
    simp [extraL,extraR,Fin.sum_univ_succ]
  apply excluded H U V
  ext (t|i) (u|j)
  · simp only [fromBlocks_apply₁₁,Matrix.one_apply,Matrix.mul_apply,U,V,transpose_apply,
      of_apply,Sum.elim_inl,feature]
    by_cases h : t = u
    · simp [h,score]
    · norm_num [h,score,core t u h]
  · by_cases h : j = b <;> simp [B,U,V,Function.swap,Matrix.mul_apply,h,feature,br]
  · by_cases h : i = b
    · simp [B,U,V,Function.swap,Matrix.mul_apply,h,bl]
    · simp [B,U,V,Function.swap,Matrix.mul_apply,h,feature,score,dist_comm]
  · by_cases h : i = b <;> by_cases g : j = b <;>
      simp [D,U,V,Function.swap,h,g,Matrix.mul_apply,feature,bl,br,bb]

#print axioms feature
#print axioms no_realization
end
end ContactProofs.PaperA.V6.Border

