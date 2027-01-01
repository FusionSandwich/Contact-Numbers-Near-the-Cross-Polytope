/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.SmallTables
import ContactProofs.PaperA.AllDimensions
import ContactProofs.PaperA.FourJets

/-! # The three small arrangements: ranks, rigidity and displacement rates (Section `sec:ninesingular`) -/

open Classical Finset Filter Topology
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n : ℕ}

/-- A trivial velocity field changes no contact length. -/
theorem TrivialL.motion {p u : Fin n → E d} (h : TrivialL p u) : contactMap p u = 0 := by
  obtain ⟨b,W,hW,h⟩ := h
  rw [contactMap_zero]
  intro i j _
  rw [h i, h j, add_sub_add_left_eq_sub, ← map_sub, real_inner_comm, hW]

/-- Subtracting a trivial motion from a first-order motion that extends to second order. -/
theorem bent_sub {p u w v : Fin n → E d}
    (h : ∀ i j, dist (p i) (p j) = 1 → ‖u i - u j‖^2 + 2 * ⟪p i - p j, w i - w j⟫ = 0)
    (ht : TrivialL p fun i => u i - v i) :
    ∃ w' : Fin n → E d, ∀ i j, dist (p i) (p j) = 1 → ‖v i - v j‖^2 + 2 * ⟪p i - p j, w' i - w' j⟫ = 0 := by
  obtain ⟨b,W,hW,ht⟩ := ht
  refine ⟨fun i => w i - W (u i) + (1/2:ℝ) • W (W (p i)),fun i j hij => ?_⟩
  have h1 := h i j hij
  have hv : ∀ i, v i = u i - (b + W (p i)) := fun i => by
    have := ht i
    simp only at this
    rw [← this]; abel
  rw [hv i, hv j]
  set D := p i - p j
  set U := u i - u j
  have e1 : u i - (b + W (p i)) - (u j - (b + W (p j))) = U - W D := by
    simp only [U, D, map_sub]; abel
  have e2 : w i - W (u i) + (1/2:ℝ) • W (W (p i)) - (w j - W (u j) + (1/2:ℝ) • W (W (p j))) =
      (w i - w j) - W U + (1/2:ℝ) • W (W D) := by
    simp only [U, D, map_sub, smul_sub]; abel
  rw [e1, e2, norm_sub_sq_real, inner_add_right, inner_sub_right, inner_smul_right]
  have e3 : ⟪D, W U⟫ = -⟪W D, U⟫ := by rw [skew_symm hW]; ring
  have e4 : ⟪D, W (W D)⟫ = -‖W D‖^2 := by
    have := skew_symm hW D (W D)
    rw [real_inner_self_eq_norm_sq] at this; linarith
  rw [e3, e4, real_inner_comm U (W D)]
  linarith

namespace Small
namespace Table

variable (T : Table n)

/-- The skew matrix with entries `a`, `b`, `c` above the diagonal. -/
def skew3 (a b c : ℝ) : Fin 3 → Fin 3 → ℝ := ![![0,a,b],![-a,0,c],![-b,-c,0]]

theorem skew3_skew (a b c : ℝ) : ∀ k l, skew3 a b c k l = -skew3 a b c l k := by
  intro k l; fin_cases k <;> fin_cases l <;> simp [skew3]

/-- The coordinates of the trivial field with parameters `a`. -/
def triv (a : Fin 6 → ℝ) (i : Fin n) (k : Fin 3) : ℝ :=
  ![a 0,a 1,a 2] k + ∑ l, skew3 (a 3) (a 4) (a 5) k l * (T.c l * T.Y i l)

theorem coord_vec (x : Fin n → Fin 3 → ℝ) (i : Fin n) (k : Fin 3) : T.coord (fun i => T.vec (x i)) i k = x i k := by
  rw [coord, vec_apply, mul_div_cancel_left₀ _ (T.scale_pos k).ne']

theorem triv_trivial (a : Fin 6 → ℝ) : TrivialL T.pt fun i => T.vec (T.triv a i) :=
  T.trivial_of _ _ _ (skew3_skew _ _ _) fun i k => by rw [coord_vec]; rfl

/-- Trivial fields, as a linear function of six parameters. -/
def trivMap : (Fin 6 → ℝ) →ₗ[ℝ] (Fin n → E 3) where
  toFun a i := T.vec (T.triv a i)
  map_add' a b := by
    ext i k
    simp only [Pi.add_apply, PiLp.add_apply, vec_apply, triv]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases k <;> simp [skew3] <;> ring
  map_smul' r a := by
    ext i k
    simp only [Pi.smul_apply, PiLp.smul_apply, vec_apply, triv, smul_eq_mul, RingHom.id_apply]
    rw [Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases k <;> simp [skew3] <;> ring

theorem ext_coord {u v : Fin n → E 3} (h : ∀ i k, T.coord u i k = T.coord v i k) : u = v := by
  ext1 i
  rw [← T.vec_coord u i, ← T.vec_coord v i]
  congr 1; ext k; exact h i k

/-- The contact equations in the integer scale. -/
theorem equations {u : Fin n → E 3} (hu : contactMap T.pt u = 0) (i j : Fin n) (h : T.sq i j = T.N) :
    ∑ k, T.c k * (((T.Y i k - T.Y j k : ℤ) : ℝ) * (T.coord u i k - T.coord u j k)) = 0 :=
  (T.motion_iff u i j).mp (contactMap_zero.mp hu i j ((T.pt_contact i j).mpr h))

theorem rigid_of (h : ∀ u, contactMap T.pt u = 0 → ∃ a, u = T.trivMap a) : RigidL T.pt := by
  intro u hu
  obtain ⟨a,rfl⟩ := h u (contactMap_zero.mpr hu)
  exact T.triv_trivial a

end Table

def flexField : Fin 9 → E 3 := fun i => nine.vec fun k => flexTable i k

/-- All motions of the singular arrangement: the trivial ones and the flex. -/
def nineMap : (Fin 7 → ℝ) →ₗ[ℝ] (Fin 9 → E 3) :=
  nine.trivMap.comp (LinearMap.funLeft ℝ ℝ Fin.castSucc) + (LinearMap.proj 6).smulRight flexField

theorem nineMap_apply (a : Fin 7 → ℝ) (i : Fin 9) :
    nineMap a i = nine.vec (nine.triv (fun j => a j.castSucc) i) + a 6 • flexField i := rfl

theorem nineMap_coord (a : Fin 7 → ℝ) (i : Fin 9) (k : Fin 3) :
    nine.coord (nineMap a) i k = nine.triv (fun j => a j.castSucc) i k + a 6 * flexTable i k := by
  have := (nine.scale_pos k).ne'
  rw [Table.coord, nineMap_apply, PiLp.add_apply, PiLp.smul_apply, flexField, Table.vec_apply, Table.vec_apply]
  simp only [smul_eq_mul]
  field_simp

theorem nine_inj : Function.Injective nineMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h : ∀ i k, nine.triv (fun j => a j.castSucc) i k + a 6 * flexTable i k = 0 := fun i k => by
    rw [← nineMap_coord, ha]; simp [Table.coord]
  have h0 := h 0 0
  rw [Table.triv, Fin.sum_univ_three] at h0
  change a 0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 3) * (((3:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 4) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + a 6 * ((0:ℤ):ℝ) = 0 at h0
  push_cast at h0
  have h1 := h 0 1
  rw [Table.triv, Fin.sum_univ_three] at h1
  change a 1 + ((-a 3) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((3:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 5) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + a 6 * ((0:ℤ):ℝ) = 0 at h1
  push_cast at h1
  have h2 := h 0 2
  rw [Table.triv, Fin.sum_univ_three] at h2
  change a 2 + ((-a 4) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-a 5) * (((3:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + a 6 * ((0:ℤ):ℝ) = 0 at h2
  push_cast at h2
  have h3 := h 1 1
  rw [Table.triv, Fin.sum_univ_three] at h3
  change a 1 + ((-a 3) * (((1:ℕ):ℝ) * ((6:ℤ):ℝ)) + (0) * (((3:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 5) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + a 6 * ((0:ℤ):ℝ) = 0 at h3
  push_cast at h3
  have h4 := h 1 2
  rw [Table.triv, Fin.sum_univ_three] at h4
  change a 2 + ((-a 4) * (((1:ℕ):ℝ) * ((6:ℤ):ℝ)) + (-a 5) * (((3:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + a 6 * ((0:ℤ):ℝ) = 0 at h4
  push_cast at h4
  have h5 := h 7 2
  rw [Table.triv, Fin.sum_univ_three] at h5
  change a 2 + ((-a 4) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (-a 5) * (((3:ℕ):ℝ) * ((3:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + a 6 * ((0:ℤ):ℝ) = 0 at h5
  push_cast at h5
  have a0 : a 0 = 0 := by linear_combination (1)*h0
  have a1 : a 1 = 0 := by linear_combination (1)*h1
  have a2 : a 2 = 0 := by linear_combination (1)*h2
  have a3 : a 3 = 0 := by linear_combination ((1/6))*h1 + ((-1/6))*h3
  have a4 : a 4 = 0 := by linear_combination ((1/6))*h2 + ((-1/6))*h4
  have a5 : a 5 = 0 := by linear_combination ((1/18))*h2 + ((1/18))*h4 + ((-1/9))*h5
  have h6 := h 2 2
  rw [Table.triv, Fin.sum_univ_three] at h6
  change a 2 + ((-a 4) * (((1:ℕ):ℝ) * ((-3:ℤ):ℝ)) + (-a 5) * (((3:ℕ):ℝ) * ((3:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + a 6 * ((3:ℤ):ℝ) = 0 at h6
  push_cast at h6
  have a6 : a 6 = 0 := by linear_combination (1/3)*h6 - (1/3)*a2 + (-1)*a4 + (3)*a5 
  ext j
  fin_cases j <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5 | exact a6

theorem nine_param (u : Fin 9 → E 3) (hu : contactMap nine.pt u = 0) : ∃ a, u = nineMap a := by
  obtain ⟨b0,b1,b2,w01,w02,w12,s,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26⟩ := nine_eq (nine.coord u) (nine.equations hu)
  refine ⟨![b0,b1,b2,w01,w02,w12,s],nine.ext_coord fun i k => ?_⟩
  rw [nineMap_coord, Table.triv, Fin.sum_univ_three]
  fin_cases i <;> fin_cases k
  · change nine.coord u 0 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w01) * (((3:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w02) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h0
  · change nine.coord u 0 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((3:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w12) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h1
  · change nine.coord u 0 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-w12) * (((3:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h2
  · change nine.coord u 1 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((6:ℤ):ℝ)) + (w01) * (((3:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w02) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h3
  · change nine.coord u 1 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((6:ℤ):ℝ)) + (0) * (((3:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w12) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h4
  · change nine.coord u 1 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((6:ℤ):ℝ)) + (-w12) * (((3:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h5
  · change nine.coord u 2 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((-3:ℤ):ℝ)) + (w01) * (((3:ℕ):ℝ) * ((3:ℤ):ℝ)) + (w02) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h6
  · change nine.coord u 2 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((-3:ℤ):ℝ)) + (0) * (((3:ℕ):ℝ) * ((3:ℤ):ℝ)) + (w12) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h7
  · change nine.coord u 2 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((-3:ℤ):ℝ)) + (-w12) * (((3:ℕ):ℝ) * ((3:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((3:ℤ):ℝ)
    push_cast
    linear_combination h8
  · change nine.coord u 3 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w01) * (((3:ℕ):ℝ) * ((2:ℤ):ℝ)) + (w02) * (((6:ℕ):ℝ) * ((-2:ℤ):ℝ))) + s * ((-6:ℤ):ℝ)
    push_cast
    linear_combination h9
  · change nine.coord u 3 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((3:ℕ):ℝ) * ((2:ℤ):ℝ)) + (w12) * (((6:ℕ):ℝ) * ((-2:ℤ):ℝ))) + s * ((2:ℤ):ℝ)
    push_cast
    linear_combination h10
  · change nine.coord u 3 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-w12) * (((3:ℕ):ℝ) * ((2:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((-2:ℤ):ℝ))) + s * ((1:ℤ):ℝ)
    push_cast
    linear_combination h11
  · change nine.coord u 4 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (w01) * (((3:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (w02) * (((6:ℕ):ℝ) * ((-2:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h12
  · change nine.coord u 4 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (0) * (((3:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (w12) * (((6:ℕ):ℝ) * ((-2:ℤ):ℝ))) + s * ((4:ℤ):ℝ)
    push_cast
    linear_combination h13
  · change nine.coord u 4 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (-w12) * (((3:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((-2:ℤ):ℝ))) + s * ((-1:ℤ):ℝ)
    push_cast
    linear_combination h14
  · change nine.coord u 5 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (w01) * (((3:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (w02) * (((6:ℕ):ℝ) * ((2:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h15
  · change nine.coord u 5 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (0) * (((3:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (w12) * (((6:ℕ):ℝ) * ((2:ℤ):ℝ))) + s * ((-4:ℤ):ℝ)
    push_cast
    linear_combination h16
  · change nine.coord u 5 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (-w12) * (((3:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((2:ℤ):ℝ))) + s * ((-1:ℤ):ℝ)
    push_cast
    linear_combination h17
  · change nine.coord u 6 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (w01) * (((3:ℕ):ℝ) * ((-3:ℤ):ℝ)) + (w02) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h18
  · change nine.coord u 6 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (0) * (((3:ℕ):ℝ) * ((-3:ℤ):ℝ)) + (w12) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h19
  · change nine.coord u 6 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (-w12) * (((3:ℕ):ℝ) * ((-3:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((-3:ℤ):ℝ)
    push_cast
    linear_combination h20
  · change nine.coord u 7 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (w01) * (((3:ℕ):ℝ) * ((3:ℤ):ℝ)) + (w02) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h21
  · change nine.coord u 7 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (0) * (((3:ℕ):ℝ) * ((3:ℤ):ℝ)) + (w12) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h22
  · change nine.coord u 7 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((3:ℤ):ℝ)) + (-w12) * (((3:ℕ):ℝ) * ((3:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((0:ℤ):ℝ))) + s * ((0:ℤ):ℝ)
    push_cast
    linear_combination h23
  · change nine.coord u 8 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w01) * (((3:ℕ):ℝ) * ((2:ℤ):ℝ)) + (w02) * (((6:ℕ):ℝ) * ((2:ℤ):ℝ))) + s * ((6:ℤ):ℝ)
    push_cast
    linear_combination h24
  · change nine.coord u 8 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((3:ℕ):ℝ) * ((2:ℤ):ℝ)) + (w12) * (((6:ℕ):ℝ) * ((2:ℤ):ℝ))) + s * ((-2:ℤ):ℝ)
    push_cast
    linear_combination h25
  · change nine.coord u 8 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-w12) * (((3:ℕ):ℝ) * ((2:ℤ):ℝ)) + (0) * (((6:ℕ):ℝ) * ((2:ℤ):ℝ))) + s * ((1:ℤ):ℝ)
    push_cast
    linear_combination h26

theorem octa_inj : Function.Injective octa.trivMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h : ∀ i k, octa.triv a i k = 0 := fun i k => by
    rw [← octa.coord_vec (octa.triv a) i k]
    change octa.coord (octa.trivMap a) i k = 0
    rw [ha]; simp [Table.coord]
  have h0 := h 0 0
  rw [Table.triv, Fin.sum_univ_three] at h0
  change a 0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 3) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (a 4) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ))) = 0 at h0
  push_cast at h0
  have h1 := h 0 1
  rw [Table.triv, Fin.sum_univ_three] at h1
  change a 1 + ((-a 3) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (a 5) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ))) = 0 at h1
  push_cast at h1
  have h2 := h 0 2
  rw [Table.triv, Fin.sum_univ_three] at h2
  change a 2 + ((-a 4) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-a 5) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ))) = 0 at h2
  push_cast at h2
  have h3 := h 1 0
  rw [Table.triv, Fin.sum_univ_three] at h3
  change a 0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 3) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 4) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ))) = 0 at h3
  push_cast at h3
  have h4 := h 1 1
  rw [Table.triv, Fin.sum_univ_three] at h4
  change a 1 + ((-a 3) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 5) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ))) = 0 at h4
  push_cast at h4
  have h5 := h 2 0
  rw [Table.triv, Fin.sum_univ_three] at h5
  change a 0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 3) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 4) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ))) = 0 at h5
  push_cast at h5
  have a0 : a 0 = 0 := by linear_combination ((1/2))*h3 + ((1/2))*h5
  have a1 : a 1 = 0 := by linear_combination (1)*h1
  have a2 : a 2 = 0 := by linear_combination (-1)*h1 + (1)*h2 + (1)*h4
  have a3 : a 3 = 0 := by linear_combination (-1)*h0 + ((1/2))*h3 + ((1/2))*h5
  have a4 : a 4 = 0 := by linear_combination ((-1/2))*h3 + ((1/2))*h5
  have a5 : a 5 = 0 := by linear_combination (1)*h1 + (-1)*h4
  ext j
  fin_cases j <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5

theorem octa_param (u : Fin 9 → E 3) (hu : contactMap octa.pt u = 0) : ∃ a, u = octa.trivMap a := by
  obtain ⟨b0,b1,b2,w01,w02,w12,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26⟩ := octa_eq (octa.coord u) (octa.equations hu)
  refine ⟨![b0,b1,b2,w01,w02,w12],octa.ext_coord fun i k => ?_⟩
  change _ = octa.coord (fun i => octa.vec (octa.triv _ i)) i k
  rw [Table.coord_vec, Table.triv, Fin.sum_univ_three]
  fin_cases i <;> fin_cases k
  · change octa.coord u 0 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h0
  · change octa.coord u 0 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h1
  · change octa.coord u 0 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h2
  · change octa.coord u 1 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h3
  · change octa.coord u 1 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h4
  · change octa.coord u 1 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h5
  · change octa.coord u 2 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h6
  · change octa.coord u 2 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h7
  · change octa.coord u 2 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h8
  · change octa.coord u 3 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h9
  · change octa.coord u 3 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h10
  · change octa.coord u 3 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h11
  · change octa.coord u 4 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h12
  · change octa.coord u 4 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h13
  · change octa.coord u 4 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h14
  · change octa.coord u 5 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h15
  · change octa.coord u 5 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h16
  · change octa.coord u 5 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h17
  · change octa.coord u 6 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h18
  · change octa.coord u 6 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h19
  · change octa.coord u 6 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h20
  · change octa.coord u 7 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h21
  · change octa.coord u 7 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h22
  · change octa.coord u 7 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h23
  · change octa.coord u 8 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h24
  · change octa.coord u 8 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h25
  · change octa.coord u 8 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h26

theorem octa_rank : contactRank octa.pt = 21 := by
  have := contactRank_of_param octa.trivMap octa_inj (fun a => (octa.triv_trivial a).motion) octa_param
  omega

theorem octa_rigid : RigidL octa.pt := octa.rigid_of octa_param

theorem ten_inj : Function.Injective ten.trivMap := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro a ha
  have h : ∀ i k, ten.triv a i k = 0 := fun i k => by
    rw [← ten.coord_vec (ten.triv a) i k]
    change ten.coord (ten.trivMap a) i k = 0
    rw [ha]; simp [Table.coord]
  have h0 := h 0 0
  rw [Table.triv, Fin.sum_univ_three] at h0
  change a 0 + ((0) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (a 3) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 4) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ))) = 0 at h0
  push_cast at h0
  have h1 := h 0 1
  rw [Table.triv, Fin.sum_univ_three] at h1
  change a 1 + ((-a 3) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 5) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ))) = 0 at h1
  push_cast at h1
  have h2 := h 0 2
  rw [Table.triv, Fin.sum_univ_three] at h2
  change a 2 + ((-a 4) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (-a 5) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ))) = 0 at h2
  push_cast at h2
  have h3 := h 1 0
  rw [Table.triv, Fin.sum_univ_three] at h3
  change a 0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 3) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (a 4) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ))) = 0 at h3
  push_cast at h3
  have h4 := h 1 2
  rw [Table.triv, Fin.sum_univ_three] at h4
  change a 2 + ((-a 4) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-a 5) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ))) = 0 at h4
  push_cast at h4
  have h5 := h 2 0
  rw [Table.triv, Fin.sum_univ_three] at h5
  change a 0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 3) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (a 4) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ))) = 0 at h5
  push_cast at h5
  have a0 : a 0 = 0 := by linear_combination (1)*h0
  have a1 : a 1 = 0 := by linear_combination (-1)*h0 + (1)*h1 + (1)*h3
  have a2 : a 2 = 0 := by linear_combination (-1)*h0 + (1)*h2 + (1)*h5
  have a3 : a 3 = 0 := by linear_combination (1)*h0 + (-1)*h3
  have a4 : a 4 = 0 := by linear_combination (1)*h0 + (-1)*h5
  have a5 : a 5 = 0 := by linear_combination (1)*h0 + (-1)*h2 + (1)*h4 + (-1)*h5
  ext j
  fin_cases j <;> first | exact a0 | exact a1 | exact a2 | exact a3 | exact a4 | exact a5

theorem ten_param (u : Fin 10 → E 3) (hu : contactMap ten.pt u = 0) : ∃ a, u = ten.trivMap a := by
  obtain ⟨b0,b1,b2,w01,w02,w12,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29⟩ := ten_eq (ten.coord u) (ten.equations hu)
  refine ⟨![b0,b1,b2,w01,w02,w12],ten.ext_coord fun i k => ?_⟩
  change _ = ten.coord (fun i => ten.vec (ten.triv _ i)) i k
  rw [Table.coord_vec, Table.triv, Fin.sum_univ_three]
  fin_cases i <;> fin_cases k
  · change ten.coord u 0 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h0
  · change ten.coord u 0 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h1
  · change ten.coord u 0 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h2
  · change ten.coord u 1 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h3
  · change ten.coord u 1 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h4
  · change ten.coord u 1 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h5
  · change ten.coord u 2 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h6
  · change ten.coord u 2 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h7
  · change ten.coord u 2 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h8
  · change ten.coord u 3 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h9
  · change ten.coord u 3 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h10
  · change ten.coord u 3 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h11
  · change ten.coord u 4 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h12
  · change ten.coord u 4 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h13
  · change ten.coord u 4 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h14
  · change ten.coord u 5 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h15
  · change ten.coord u 5 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h16
  · change ten.coord u 5 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h17
  · change ten.coord u 6 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h18
  · change ten.coord u 6 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h19
  · change ten.coord u 6 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((-1:ℤ):ℝ)))
    push_cast
    linear_combination h20
  · change ten.coord u 7 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h21
  · change ten.coord u 7 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h22
  · change ten.coord u 7 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)))
    push_cast
    linear_combination h23
  · change ten.coord u 8 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h24
  · change ten.coord u 8 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h25
  · change ten.coord u 8 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h26
  · change ten.coord u 9 0 = b0 + ((0) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (w01) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w02) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h27
  · change ten.coord u 9 1 = b1 + ((-w01) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (w12) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h28
  · change ten.coord u 9 2 = b2 + ((-w02) * (((1:ℕ):ℝ) * ((2:ℤ):ℝ)) + (-w12) * (((1:ℕ):ℝ) * ((1:ℤ):ℝ)) + (0) * (((1:ℕ):ℝ) * ((0:ℤ):ℝ)))
    push_cast
    linear_combination h29

theorem ten_rank : contactRank ten.pt = 24 := by
  have := contactRank_of_param ten.trivMap ten_inj (fun a => (ten.triv_trivial a).motion) ten_param
  omega

theorem ten_rigid : RigidL ten.pt := ten.rigid_of ten_param

theorem flex_equation (i j : Fin 9) (h : nine.sq i j = nine.N) :
    ∑ k, nine.c k * (((nine.Y i k - nine.Y j k : ℤ) : ℝ) * ((flexTable i k : ℝ) - flexTable j k)) = 0 := by
  have h1 : ∀ i j, nine.sq i j = nine.N →
      ∑ k, (nine.c k : ℤ) * ((nine.Y i k - nine.Y j k) * (flexTable i k - flexTable j k)) = 0 := by decide
  exact_mod_cast h1 i j h

theorem flex_motion : contactMap nine.pt flexField = 0 := by
  rw [contactMap_zero]
  intro i j hij
  rw [nine.motion_iff]
  have : ∀ i k, nine.coord flexField i k = flexTable i k := fun i k => nine.coord_vec (fun i k => flexTable i k) i k
  simp only [this]
  exact flex_equation i j ((nine.pt_contact i j).mp hij)

theorem nineMap_motion (a : Fin 7 → ℝ) : contactMap nine.pt (nineMap a) = 0 := by
  have h1 := (nine.triv_trivial fun j => a j.castSucc).motion
  have h2 : nineMap a = nine.trivMap (fun j => a j.castSucc) + a 6 • flexField := rfl
  rw [h2, map_add, map_smul, flex_motion, smul_zero, add_zero]
  exact h1

theorem nine_rank : contactRank nine.pt = 20 := by
  have := contactRank_of_param nineMap nine_inj nineMap_motion nine_param
  omega

theorem nine_not_rigid : ¬ RigidL nine.pt := by
  intro h
  have h1 := h flexField (contactMap_zero.mp flex_motion)
  obtain ⟨b,W,hW,h1⟩ := h1
  -- the pair 1, 3 changes its length
  have key : ∀ i j, ⟪nine.pt i - nine.pt j, flexField i - flexField j⟫ = 0 := fun i j => by
    rw [h1 i, h1 j, add_sub_add_left_eq_sub, ← map_sub, real_inner_comm, hW]
  have h2 := (nine.motion_iff flexField 3 1).mp (key 3 1)
  have : ∀ i k, nine.coord flexField i k = flexTable i k := fun i k => nine.coord_vec (fun i k => flexTable i k) i k
  simp only [this] at h2
  have h3 : ∑ k, (nine.c k : ℤ) * ((nine.Y 3 k - nine.Y 1 k) * (flexTable 3 k - flexTable 1 k)) = 0 := by exact_mod_cast h2
  exact absurd h3 (by decide)

theorem nine_second : SecondRigidL nine.pt := by
  intro u w h1 h2
  obtain ⟨a,rfl⟩ := nine_param u (contactMap_zero.mpr h1)
  have ht := nine.triv_trivial fun j => a j.castSucc
  have h3 : (fun i => nineMap a i - a 6 • flexField i) = fun i => nine.vec (nine.triv (fun j => a j.castSucc) i) := by
    ext1 i; rw [nineMap_apply, add_sub_cancel_right]
  obtain ⟨w',h4⟩ := bent_sub (v := fun i => a 6 • flexField i) h2 (by rw [h3]; exact ht)
  have h5 : a 6 = 0 := by
    refine nine_stress (nine.coord w') (a 6) fun i j hij => ?_
    have h6 := h4 i j ((nine.pt_contact i j).mpr hij)
    have hN : (0:ℝ) < nine.N := by exact_mod_cast nine.hN
    have e1 : nine.N * ‖flexField i - flexField j‖^2 = ∑ k, nine.c k * ((flexTable i k - flexTable j k : ℤ) : ℝ)^2 := by
      rw [flexField, flexField, Table.vec_sub, ← real_inner_self_eq_norm_sq, Table.inner_vec]
      refine sum_congr rfl fun k _ => ?_
      simp only [Pi.sub_apply]; push_cast; ring
    have e2 : nine.N * ⟪nine.pt i - nine.pt j, w' i - w' j⟫ =
        ∑ k, nine.c k * (((nine.Y i k - nine.Y j k : ℤ) : ℝ) * (nine.coord w' i k - nine.coord w' j k)) := by
      conv_lhs => rw [← nine.vec_coord w' i, ← nine.vec_coord w' j, Table.vec_sub, Table.pt_sub, Table.inner_vec]
      rfl
    rw [← smul_sub, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h6
    rw [← e1, ← e2]
    linear_combination (nine.N:ℝ) * h6
  have h6 : nineMap a = fun i => nine.vec (nine.triv (fun j => a j.castSucc) i) := by
    rw [← h3]; ext1 i; rw [h5, zero_smul, sub_zero]
  rw [h6]; exact ht

/-- Proposition of Section `sec:ninesingular`: the ranks at `f_3(9) = 21` and `f_3(10) = 25`, and the
two rates of displacement at nine balls. -/
theorem small_examples :
    IsMaxContacts 3 9 21 ∧ IsMaxContacts 3 10 25 ∧
    (SepL nine.pt ∧ (pairsL 0 nine.pt).card = 21 ∧ contactRank nine.pt = 20 ∧ SecondRigidL nine.pt ∧
      ¬ RigidL nine.pt ∧ ∀ α : ℝ, 1/2 < α → ¬ NearL α 21 nine.pt ∧ ¬ Works α 3 9 21) ∧
    (SepL octa.pt ∧ (pairsL 0 octa.pt).card = 21 ∧ contactRank octa.pt = 21 ∧ RigidL octa.pt) ∧
    (SepL ten.pt ∧ (pairsL 0 ten.pt).card = 25 ∧ contactRank ten.pt = 24 ∧ RigidL ten.pt) := by
  refine ⟨all_dimensions 3 3 (by norm_num) (by norm_num) (by norm_num),
    all_dimensions 3 4 (by norm_num) (by norm_num) (by norm_num),
    ⟨nine_sep,nine_card,nine_rank,nine_second,nine_not_rigid,fun α hα => ?_⟩,
    ⟨octa_sep,octa_card,octa_rank,octa_rigid⟩,⟨ten_sep,ten_card,ten_rank,ten_rigid⟩⟩
  have hi : IsolatedL 21 nine.pt := isolated_of_second nine_sep nine_card nine_second
  have h1 := nine_not_rigid
  unfold RigidL at h1
  push Not at h1
  obtain ⟨u,hu,hn⟩ := h1
  have key := slow_of_motion_near nine_sep nine_card hi (fun ⟨b,W,h3,h4⟩ => let ⟨i,hi⟩ := hn b W h3; hi (h4 i)) hu hα
  exact ⟨key,fun h => key ((works_iff.mp h).near _)⟩

#print axioms small_examples

#print axioms nine_second
#print axioms nine_rank
#print axioms nine_not_rigid
#print axioms octa_rank
#print axioms octa_rigid
#print axioms ten_rank
#print axioms ten_rigid
end Small
end ContactProofs.PaperA