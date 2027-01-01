/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.RateTheorem
import ContactProofs.PaperA.SmallSystem

/-! # Three small arrangements in space: a singular and a regular one of nine balls, and ten balls -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n : ℕ}

/-- The derivative of the squared contact lengths (halved), as a linear map on velocities. -/
def contactMap (p : Fin n → E d) : (Fin n → E d) →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun u a := if dist (p a.1) (p a.2) = 1 then ⟪p a.1 - p a.2, u a.1 - u a.2⟫ else 0
  map_add' u v := by
    ext a
    simp only [Pi.add_apply]
    split_ifs
    · rw [← inner_add_right]; congr 1; abel
    · simp
  map_smul' c u := by
    ext a
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs
    · rw [← inner_smul_right, smul_sub]
    · simp

/-- The rank of the contact framework. -/
def contactRank (p : Fin n → E d) : ℕ := Module.finrank ℝ (LinearMap.range (contactMap p))

theorem contactMap_zero {p u : Fin n → E d} :
    contactMap p u = 0 ↔ ∀ i j, dist (p i) (p j) = 1 → ⟪p i - p j, u i - u j⟫ = 0 := by
  constructor
  · intro h i j hij
    have := congrFun h (i,j)
    simpa [contactMap, hij] using this
  · intro h
    ext a
    simp only [contactMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    split_ifs with h1
    · exact h _ _ h1
    · rfl

/-- If the motions are parametrized linearly and injectively by `ℝ^k`, the rank is `dn - k`. -/
theorem contactRank_of_param {p : Fin n → E d} {k : ℕ} (L : (Fin k → ℝ) →ₗ[ℝ] (Fin n → E d))
    (hL : Function.Injective L) (h1 : ∀ a, contactMap p (L a) = 0)
    (h2 : ∀ u, contactMap p u = 0 → ∃ a, u = L a) : contactRank p + k = n * d := by
  have h3 : LinearMap.ker (contactMap p) = LinearMap.range L := by
    ext u
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    exact ⟨fun h => let ⟨a,ha⟩ := h2 u h; ⟨a,ha.symm⟩,fun ⟨a,ha⟩ => ha ▸ h1 a⟩
  have h4 := LinearMap.finrank_range_add_finrank_ker (contactMap p)
  rw [h3, LinearMap.finrank_range_of_inj hL] at h4
  have h5 : Module.finrank ℝ (Fin n → E d) = n * d := by
    rw [Module.finrank_pi_fintype, sum_congr rfl fun i _ => finrank_euclideanSpace_fin]
    simp
  rw [h5, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h4
  exact h4

namespace Small

/-- An integer table with weights `c` and common denominator `N`. -/
structure Table (n : ℕ) where
  Y : Fin n → Fin 3 → ℤ
  c : Fin 3 → ℕ
  N : ℕ
  hc : ∀ k, 0 < c k
  hN : 0 < N

namespace Table

variable (T : Table n)

def scale (k : Fin 3) : ℝ := Real.sqrt (T.c k / T.N)

theorem scale_pos (k : Fin 3) : 0 < T.scale k := by
  have h1 : (0:ℝ) < T.c k := by exact_mod_cast T.hc k
  have h2 : (0:ℝ) < T.N := by exact_mod_cast T.hN
  exact Real.sqrt_pos.mpr (by positivity)

theorem scale_sq (k : Fin 3) : T.scale k * T.scale k * T.N = T.c k := by
  have h2 : (0:ℝ) < T.N := by exact_mod_cast T.hN
  rw [scale, Real.mul_self_sqrt (by positivity)]
  field_simp

/-- The velocity (or position) with integer-scaled coordinates `x`. -/
def vec (x : Fin 3 → ℝ) : E 3 := WithLp.toLp 2 fun k => T.scale k * x k

theorem vec_apply (x : Fin 3 → ℝ) (k : Fin 3) : T.vec x k = T.scale k * x k := rfl

def pt (i : Fin n) : E 3 := T.vec fun k => T.Y i k

/-- The integer squared distance, times `N`. -/
def sq (i j : Fin n) : ℤ := ∑ k, T.c k * (T.Y i k - T.Y j k)^2

theorem inner_vec (x y : Fin 3 → ℝ) : T.N * ⟪T.vec x, T.vec y⟫ = ∑ k, T.c k * (x k * y k) := by
  rw [PiLp.inner_apply, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [vec_apply, RCLike.inner_apply, conj_trivial]
  rw [← T.scale_sq k]; ring

theorem vec_sub (x y : Fin 3 → ℝ) : T.vec x - T.vec y = T.vec (x - y) := by
  ext k; simp [vec_apply]; ring

theorem pt_sub (i j : Fin n) : T.pt i - T.pt j = T.vec fun k => ((T.Y i k - T.Y j k : ℤ) : ℝ) := by
  rw [pt, pt, vec_sub]; congr 1; ext k; simp

theorem dist_pt (i j : Fin n) : T.N * dist (T.pt i) (T.pt j) ^ 2 = T.sq i j := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, pt_sub, inner_vec, sq]
  push_cast
  exact sum_congr rfl fun k _ => by ring

theorem pt_contact (i j : Fin n) : dist (T.pt i) (T.pt j) = 1 ↔ T.sq i j = T.N := by
  have h2 : (0:ℝ) < T.N := by exact_mod_cast T.hN
  rw [contact_sq]
  have h := T.dist_pt i j
  constructor
  · intro h1
    rw [h1, mul_one] at h
    exact_mod_cast h.symm
  · intro h1
    rw [h1] at h
    have : (T.N:ℝ) * dist (T.pt i) (T.pt j) ^ 2 = T.N * 1 := by rw [h]; push_cast; ring
    exact mul_left_cancel₀ h2.ne' this

theorem pt_sep (h : ∀ i j, i ≠ j → (T.N:ℤ) ≤ T.sq i j) : SepL T.pt := by
  intro i j hij
  have h2 : (0:ℝ) < T.N := by exact_mod_cast T.hN
  rw [sep_sq]
  have h1 := T.dist_pt i j
  have h3 : (T.N:ℝ) ≤ T.sq i j := by exact_mod_cast h i j hij
  rw [← h1] at h3
  exact le_of_mul_le_mul_left (by linarith) h2

theorem pt_pairs (h : ∀ i j, i ≠ j → (T.N:ℤ) ≤ T.sq i j) :
    (pairsL 0 T.pt).card = (univ.filter fun a : Fin n × Fin n => a.1 < a.2 ∧ T.sq a.1 a.2 = T.N).card := by
  congr 1
  ext a
  rw [mem_pairsL, mem_filter, and_iff_right (mem_univ _)]
  exact and_congr_right fun h1 => ((T.pt_sep h).contact h1.ne).trans (T.pt_contact _ _)

/-- Coordinates of a velocity field in the integer scale. -/
def coord (u : Fin n → E 3) (i : Fin n) (k : Fin 3) : ℝ := u i k / T.scale k

theorem vec_coord (u : Fin n → E 3) (i : Fin n) : T.vec (T.coord u i) = u i := by
  ext k
  rw [vec_apply, coord, mul_div_cancel₀ _ (T.scale_pos k).ne']

/-- The first-order equation at one contact in the integer scale. -/
theorem motion_iff (u : Fin n → E 3) (i j : Fin n) : ⟪T.pt i - T.pt j, u i - u j⟫ = 0 ↔
    ∑ k, T.c k * (((T.Y i k - T.Y j k : ℤ) : ℝ) * (T.coord u i k - T.coord u j k)) = 0 := by
  have h2 : (0:ℝ) < T.N := by exact_mod_cast T.hN
  rw [← T.vec_coord u i, ← T.vec_coord u j, vec_sub, pt_sub, ← mul_eq_zero_iff_left h2.ne', inner_vec]
  simp only [T.vec_coord, Pi.sub_apply]

/-- A field that is affine with skew matrix in the integer scale is trivial. -/
theorem trivial_of (u : Fin n → E 3) (b : Fin 3 → ℝ) (w : Fin 3 → Fin 3 → ℝ) (hw : ∀ k l, w k l = -w l k)
    (h : ∀ i k, T.coord u i k = b k + ∑ l, w k l * (T.c l * T.Y i l)) : TrivialL T.pt u := by
  have h2 : (0:ℝ) < T.N := by exact_mod_cast T.hN
  refine ⟨T.vec b,skewMap fun k l => T.N * T.scale k * T.scale l * w k l,skewMap_skew _ fun k l => ?_,fun i => ?_⟩
  · rw [hw k l]; ring
  · ext k
    rw [← T.vec_coord u i, vec_apply, h, PiLp.add_apply, vec_apply, skewMap_apply, mul_add, mul_sum]
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [pt, vec_apply, ← T.scale_sq l]; ring

end Table
end Small

#print axioms contactRank_of_param
#print axioms Small.Table.trivial_of
end ContactProofs.PaperA
