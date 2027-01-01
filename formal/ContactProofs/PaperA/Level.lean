/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Eigenvalues

/-! # Reduced matrices at a level

The class of matrices that remains after deleting points and eliminating positive definite
blocks. It has nonpositive entries off the diagonal, one negative direction, a kernel of
dimension at least `r`, and every nonnegative vector with vanishing image on its own support
has at least `r-2` nonvanishing entries in its image. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The bilinear form of a matrix. -/
def pair (T : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ := x ⬝ᵥ (T *ᵥ y)

theorem pair_sum (T : Matrix ι ι ℝ) (x y : ι → ℝ) :
    pair T x y = ∑ i, ∑ j, x i * T i j * y j := by
  simp only [pair,dotProduct,mulVec,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem pair_add_left (T : Matrix ι ι ℝ) (x y z : ι → ℝ) :
    pair T (x+y) z = pair T x z + pair T y z := by simp [pair,add_dotProduct]
theorem pair_add_right (T : Matrix ι ι ℝ) (x y z : ι → ℝ) :
    pair T x (y+z) = pair T x y + pair T x z := by simp [pair,mulVec_add]
theorem pair_smul_left (T : Matrix ι ι ℝ) (a : ℝ) (x y : ι → ℝ) :
    pair T (a • x) y = a * pair T x y := by simp [pair,smul_dotProduct]
theorem pair_smul_right (T : Matrix ι ι ℝ) (a : ℝ) (x y : ι → ℝ) :
    pair T x (a • y) = a * pair T x y := by simp [pair,mulVec_smul]

theorem pair_comm {T : Matrix ι ι ℝ} (hs : ∀ i j, T i j = T j i) (x y : ι → ℝ) :
    pair T x y = pair T y x := by
  rw [pair_sum,pair_sum,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hs j i]; ring

/-- The number of neighbors of a vertex. -/
def deg (T : Matrix ι ι ℝ) (i : ι) : ℕ := (univ.filter fun j => j ≠ i ∧ T i j ≠ 0).card

structure Level (r : ℕ) (T : Matrix ι ι ℝ) : Prop where
  symm : ∀ i j, T i j = T j i
  off : ∀ i j, i ≠ j → T i j ≤ 0
  one : ∃ l : ι → ℝ, (∀ i, 0 < l i) ∧ ∀ u, l ⬝ᵥ u = 0 → 0 ≤ pair T u u
  neg : ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ pair T z z < 0
  null : r ≤ Module.finrank ℝ (LinearMap.ker T.mulVecLin)
  sphere : ∀ y : ι → ℝ, (∀ i, 0 ≤ y i) → y ≠ 0 → (∀ i, y i ≠ 0 → (T *ᵥ y) i = 0) →
    r ≤ (univ.filter fun i => (T *ᵥ y) i ≠ 0).card + 2

theorem pair_abs {T : Matrix ι ι ℝ} (ho : ∀ i j, i ≠ j → T i j ≤ 0) (u : ι → ℝ) :
    pair T (fun i => |u i|) (fun i => |u i|) ≤ pair T u u := by
  rw [pair_sum,pair_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j
    have := abs_mul_abs_self (u i)
    exact le_of_eq (by linear_combination T i i * this)
  · have h1 := ho i j h
    have h2 : u i * u j ≤ |u i| * |u j| := by rw [← abs_mul]; exact le_abs_self _
    nlinarith

theorem dot_pos {l z : ι → ℝ} (hl : ∀ i, 0 < l i) (hz : ∀ i, 0 ≤ z i) (hn : z ≠ 0) :
    0 < l ⬝ᵥ z := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  refine sum_pos' (fun j _ => mul_nonneg (hl j).le (hz j)) ⟨i,mem_univ i,?_⟩
  exact mul_pos (hl i) (lt_of_le_of_ne (hz i) (Ne.symm hi))

namespace Level
variable {r : ℕ} {T : Matrix ι ι ℝ}

/-- There is no second nonnegative direction of nonpositive energy orthogonal to a negative one. -/
theorem balance (h : Level r T) {z w : ι → ℝ} (hz : ∀ i, 0 ≤ z i) (hw : ∀ i, 0 ≤ w i)
    (hn : pair T z z < 0) (hw0 : w ≠ 0) (ho : pair T z w = 0) : 0 < pair T w w := by
  by_contra! hc
  obtain ⟨l,hl,hp⟩ := h.one
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp [pair] at hn
  have ha := dot_pos hl hz hz0
  have hb := dot_pos hl hw hw0
  have hu := hp ((l ⬝ᵥ w) • z + (-(l ⬝ᵥ z)) • w) (by
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]; ring)
  rw [pair_add_left,pair_add_right,pair_add_right,pair_smul_left,pair_smul_left,pair_smul_left,
    pair_smul_left,pair_smul_right,pair_smul_right,pair_smul_right,pair_smul_right,
    pair_comm h.symm w z,ho] at hu
  have h1 : (l ⬝ᵥ w)*((l ⬝ᵥ w)*pair T z z) < 0 := by
    have := mul_pos hb hb
    nlinarith
  have h2 : (l ⬝ᵥ z)*((l ⬝ᵥ z)*pair T w w) ≤ 0 := by
    have := mul_pos ha ha
    nlinarith
  linarith

/-- Away from a negative direction the form is positive definite. -/
theorem away (h : Level r T) {z w : ι → ℝ} (hz : ∀ i, 0 ≤ z i)
    (hn : pair T z z < 0) (hw0 : w ≠ 0) (ho : ∀ i j, z i ≠ 0 → w j ≠ 0 → T i j = 0) :
    0 < pair T w w := by
  refine lt_of_lt_of_le ?_ (pair_abs h.off w)
  refine h.balance hz (fun i => abs_nonneg _) hn ?_ ?_
  · intro he
    exact hw0 (funext fun i => abs_eq_zero.mp (congrFun he i))
  · rw [pair_sum]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases h1 : z i = 0
    · rw [h1]; ring
    by_cases h2 : w j = 0
    · rw [h2]; simp
    · rw [ho i j h1 h2]; ring

end Level

/-! ### Elimination -/

/-- `T'` arises from `T` by eliminating a positive definite block, with lift `L`. -/
structure Elim (T : Matrix ι ι ℝ) (T' : Matrix κ κ ℝ) (f : κ → ι)
    (L : (κ → ℝ) → ι → ℝ) : Prop where
  inj : Function.Injective f
  res : ∀ z k, L z (f k) = z k
  nonneg : ∀ z, (∀ k, 0 ≤ z k) → ∀ i, 0 ≤ L z i
  lin : ∃ A : Matrix ι κ ℝ, ∀ z, L z = A *ᵥ z
  out : ∀ z i, i ∉ Set.range f → (T *ᵥ L z) i = 0
  inn : ∀ z k, (T *ᵥ L z) (f k) = (T' *ᵥ z) k
  pd : ∀ w : ι → ℝ, (∀ k, w (f k) = 0) → w ≠ 0 → 0 < pair T w w

theorem dot_range {f : κ → ι} (hi : Function.Injective f) {x y : ι → ℝ}
    (h : ∀ i, i ∉ Set.range f → y i = 0) : x ⬝ᵥ y = (x ∘ f) ⬝ᵥ (y ∘ f) := by
  symm
  refine Fintype.sum_of_injective f hi _ _ (fun i hi => ?_) (fun k => rfl)
  rw [h i hi,mul_zero]

namespace Elim
variable {r : ℕ} {T : Matrix ι ι ℝ} {T' : Matrix κ κ ℝ} {f : κ → ι} {L : (κ → ℝ) → ι → ℝ}

theorem pair_lift (e : Elim T T' f L) (x : ι → ℝ) (z : κ → ℝ) :
    pair T x (L z) = pair T' (x ∘ f) z := by
  rw [pair,dot_range e.inj (e.out z),pair]
  congr 1
  funext k
  exact e.inn z k

theorem lift_res (e : Elim T T' f L) (z : κ → ℝ) : L z ∘ f = z := funext (e.res z)

theorem level (e : Elim T T' f L) (h : Level r T) : Level r T' := by
  have hs (x y : κ → ℝ) : pair T' x y = pair T (L x) (L y) := by
    rw [e.pair_lift,e.lift_res]
  have hu (k : κ) (j : κ) : (T' *ᵥ Pi.single j 1) k = T' k j := by simp
  have ht (k j : κ) : T' k j = pair T' (Pi.single k 1) (Pi.single j 1) := by
    simp [pair]
  have h1 (j : κ) : ∀ k, (0:ℝ) ≤ (Pi.single j 1 : κ → ℝ) k := by
    intro k
    by_cases hk : k = j <;> simp [hk]
  obtain ⟨A,hA⟩ := e.lin
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro k j
    rw [ht,ht,hs,hs,pair_comm h.symm]
  · intro k j hkj
    rw [← hu,← e.inn]
    refine sum_nonpos fun i _ => ?_
    by_cases hi : f k = i
    · subst i
      rw [e.res]
      simp [hkj]
    · exact mul_nonpos_of_nonpos_of_nonneg (h.off _ _ hi) (e.nonneg _ (h1 j) i)
  · obtain ⟨l,hl,hp⟩ := h.one
    have hd (z : κ → ℝ) : (l ᵥ* A) ⬝ᵥ z = l ⬝ᵥ L z := by rw [hA,dotProduct_mulVec]
    refine ⟨l ᵥ* A,?_,?_⟩
    · intro j
      have hj : (l ᵥ* A) j = l ⬝ᵥ L (Pi.single j 1) := by rw [← hd]; simp
      rw [hj]
      refine dot_pos hl (e.nonneg _ (h1 j)) ?_
      intro he
      have := e.res (Pi.single j 1) j
      rw [he] at this
      simp at this
    · intro u hu'
      rw [hs]
      exact hp _ (by rw [← hd,hu'])
  · obtain ⟨z,hz,hn⟩ := h.neg
    refine ⟨z ∘ f,fun k => hz _,?_⟩
    rw [hs]
    let y := L (z ∘ f)
    let w := z - y
    have hw : ∀ k, w (f k) = 0 := fun k => by simp [w,y,e.res]
    have hzw : z = y + w := by simp [w]
    have ho : pair T w y = 0 := by
      rw [e.pair_lift]
      have : w ∘ f = 0 := funext hw
      rw [this]
      simp [pair]
    have hpos : 0 ≤ pair T w w := by
      by_cases h0 : w = 0
      · rw [h0]; simp [pair]
      · exact (e.pd w hw h0).le
    rw [hzw,pair_add_left,pair_add_right,pair_add_right,pair_comm h.symm y w,ho] at hn
    linarith
  · refine h.null.trans ?_
    have key (u : ι → ℝ) (hk : T *ᵥ u = 0) : u = L (u ∘ f) := by
      let w := u - L (u ∘ f)
      have hw : ∀ k, w (f k) = 0 := fun k => by simp [w,e.res]
      by_contra hne
      have h0 : w ≠ 0 := sub_ne_zero.mpr hne
      have hp := e.pd w hw h0
      have : pair T w w = 0 := by
        have h2 : pair T w w = pair T w u - pair T w (L (u ∘ f)) := by
          have : w = u + (-1:ℝ) • L (u ∘ f) := by simp [w,sub_eq_add_neg]
          conv_lhs => rw [show pair T w w = pair T w (u + (-1:ℝ) • L (u ∘ f)) by rw [← this]]
          rw [pair_add_right,pair_smul_right]; ring
        rw [h2,e.pair_lift]
        have h3 : w ∘ f = 0 := funext hw
        rw [h3,pair,hk]
        simp [pair]
      exact hp.ne' this
    let g : LinearMap.ker T.mulVecLin →ₗ[ℝ] LinearMap.ker T'.mulVecLin :=
      { toFun := fun u => ⟨u.val ∘ f,by
          have hk : T *ᵥ u.val = 0 := LinearMap.mem_ker.mp u.property
          rw [LinearMap.mem_ker,mulVecLin_apply]
          funext k
          rw [← e.inn,← key _ hk,hk]
          rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine LinearMap.finrank_le_finrank_of_injective (f := g) ?_
    intro u v huv
    have hu' : T *ᵥ u.val = 0 := LinearMap.mem_ker.mp u.property
    have hv' : T *ᵥ v.val = 0 := LinearMap.mem_ker.mp v.property
    apply Subtype.ext
    rw [key _ hu',key _ hv']
    exact congrArg L (congrArg Subtype.val huv)
  · intro y hy hne hk
    have hne' : L y ≠ 0 := by
      intro he
      apply hne
      rw [← e.lift_res y,he]
      rfl
    have hz (i : ι) (hi : L y i ≠ 0) : (T *ᵥ L y) i = 0 := by
      by_cases hr : i ∈ Set.range f
      · obtain ⟨k,rfl⟩ := hr
        rw [e.inn]
        exact hk k (by rwa [e.res] at hi)
      · exact e.out y i hr
    refine (h.sphere (L y) (e.nonneg y hy) hne' hz).trans (Nat.add_le_add_right ?_ 2)
    refine (card_le_card (t := (univ.filter fun k => (T' *ᵥ y) k ≠ 0).image f) ?_).trans
      card_image_le
    intro i hi
    have hi' := (mem_filter.mp hi).2
    by_cases hr : i ∈ Set.range f
    · obtain ⟨k,rfl⟩ := hr
      rw [e.inn] at hi'
      exact mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,hi'⟩)
    · exact absurd (e.out y i hr) hi'

end Elim
end ContactProofs.PaperA
