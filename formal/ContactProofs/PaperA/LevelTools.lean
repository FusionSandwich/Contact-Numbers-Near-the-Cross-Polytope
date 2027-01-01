/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Level

/-! # Deletions, eliminations and the boundary criterion for reduced matrices -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ} {S : Finset ι}

/-- Principal submatrix on a finite set. -/
def sub (T : Matrix ι ι ℝ) (S : Finset ι) : Matrix S S ℝ := fun i j => T i.val j.val

/-- Extension by zero. -/
def ext (S : Finset ι) (u : S → ℝ) : ι → ℝ := fun i => if h : i ∈ S then u ⟨i,h⟩ else 0

theorem ext_in (u : S → ℝ) (i : S) : ext S u i.val = u i := by simp [ext]
theorem ext_out (u : S → ℝ) {i : ι} (h : i ∉ S) : ext S u i = 0 := by simp [ext,h]
theorem ext_nonneg {u : S → ℝ} (h : ∀ i, 0 ≤ u i) (i : ι) : 0 ≤ ext S u i := by
  unfold ext
  split
  · exact h _
  · exact le_rfl

theorem sum_ext (g : ι → ℝ) (u : S → ℝ) : ∑ i, g i * ext S u i = ∑ i : S, g i.val * u i := by
  symm
  refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
  · intro i hi
    rw [ext_out u (fun h => hi ⟨⟨i,h⟩,rfl⟩),mul_zero]
  · intro i
    rw [ext_in]

theorem mulVec_ext (T : Matrix ι ι ℝ) (u : S → ℝ) (i : ι) :
    (T *ᵥ ext S u) i = ∑ j : S, T i j.val * u j := sum_ext _ _

theorem sub_mulVec' (T : Matrix ι ι ℝ) (u : S → ℝ) (i : S) :
    (sub T S *ᵥ u) i = (T *ᵥ ext S u) i.val := (mulVec_ext T u i.val).symm

theorem sub_pair (T : Matrix ι ι ℝ) (x : ι → ℝ) (u : S → ℝ) :
    pair (sub T S) (fun i => x i.val) u = pair T (ext S (fun i => x i.val)) (ext S u) := by
  have h : pair T (ext S (fun i => x i.val)) (ext S u) =
      ∑ i, (T *ᵥ ext S u) i * ext S (fun i => x i.val) i := by
    rw [pair,dotProduct]
    exact sum_congr rfl fun i _ => mul_comm _ _
  rw [h,sum_ext,pair,dotProduct]
  exact sum_congr rfl fun i _ => by rw [sub_mulVec']; ring

theorem sub_pair' (T : Matrix ι ι ℝ) (x u : S → ℝ) :
    pair (sub T S) x u = pair T (ext S x) (ext S u) := by
  have h := sub_pair T (ext S x) u
  have e : (fun i : S => ext S x i.val) = x := funext (ext_in x)
  rwa [e] at h

theorem ext_ne_zero {u : S → ℝ} (h : u ≠ 0) : ext S u ≠ 0 := by
  intro he
  apply h
  funext i
  rw [← ext_in u i,he]
  rfl

/-- A vector of zero energy for a semidefinite form lies in the kernel. -/
theorem kernel_of_zero (hs : ∀ i j, T i j = T j i) (hp : ∀ u, 0 ≤ pair T u u) {y : ι → ℝ}
    (hy : pair T y y = 0) : T *ᵥ y = 0 := by
  have key (x : ι → ℝ) : pair T x y = 0 := by
    by_contra hb
    have ha := hp x
    have h := hp (y + (-(pair T x y)/(pair T x x + 1)) • x)
    rw [pair_add_left,pair_add_right,pair_add_right,pair_smul_left,pair_smul_left,
      pair_smul_right,pair_smul_right,hy,pair_comm hs y x] at h
    generalize pair T x y = b at *
    generalize pair T x x = a at *
    have hd : 0 < a+1 := by linarith
    have he : 0 + -b/(a+1)*b + (-b/(a+1)*b + -b/(a+1)*(-b/(a+1)*a)) =
        -(b^2*(a+2))/(a+1)^2 := by
      field_simp
      ring
    rw [he] at h
    have hb2 : 0 < b^2 := by positivity
    have : -(b^2*(a+2))/(a+1)^2 < 0 :=
      div_neg_of_neg_of_pos (by nlinarith) (by positivity)
    linarith
  funext i
  have := key (Pi.single i 1)
  simpa [pair] using this

namespace Level

/-- A nonsingular principal block misses at least `r` vertices. -/
theorem nonsingular_bound (h : Level r T) (S : Finset ι)
    (hi : ∀ u : ι → ℝ, (∀ i, i ∉ S → u i = 0) → (∀ i ∈ S, (T *ᵥ u) i = 0) → u = 0) :
    r ≤ (univ \ S).card := by
  refine h.null.trans ?_
  let g : LinearMap.ker T.mulVecLin →ₗ[ℝ] (↥(univ \ S) → ℝ) :=
    { toFun := fun u i => u.val i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have := LinearMap.finrank_le_finrank_of_injective (f := g) (by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro u hu
    apply Subtype.ext
    refine hi u.val (fun i hi => ?_) (fun i _ => ?_)
    · exact congrFun hu ⟨i,by simp [hi]⟩
    · have : T *ᵥ u.val = 0 := LinearMap.mem_ker.mp u.property
      rw [this]; rfl)
  rwa [Module.finrank_pi,Fintype.card_coe] at this

theorem size (h : Level r T) : r + 1 ≤ Fintype.card ι := by
  by_contra hc
  have h1 : Module.finrank ℝ (LinearMap.ker T.mulVecLin) = Module.finrank ℝ (ι → ℝ) := by
    apply le_antisymm (Submodule.finrank_le _)
    rw [Module.finrank_pi]
    have := h.null
    omega
  have h2 := Submodule.eq_top_of_finrank_eq h1
  obtain ⟨z,_,hz⟩ := h.neg
  have h3 : z ∈ LinearMap.ker T.mulVecLin := by rw [h2]; trivial
  have h4 : T *ᵥ z = 0 := LinearMap.mem_ker.mp h3
  rw [pair,h4] at hz
  simp at hz

/-- Deleting vertices lowers the level by one each. The negative direction survives as long as
the level stays at least three. -/
theorem delete (h : Level r T) (S : Finset ι) (hr : (univ \ S).card + 3 ≤ r) :
    Level (r - (univ \ S).card) (sub T S) := by
  have hnull : r - (univ \ S).card ≤ Module.finrank ℝ (LinearMap.ker (sub T S).mulVecLin) := by
    let g : LinearMap.ker T.mulVecLin →ₗ[ℝ] (↥(univ \ S) → ℝ) :=
      { toFun := fun u i => u.val i.val
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h1 := LinearMap.finrank_range_add_finrank_ker g
    have h2 : Module.finrank ℝ (LinearMap.range g) ≤ (univ \ S).card := by
      have := Submodule.finrank_le (LinearMap.range g)
      rwa [Module.finrank_pi,Fintype.card_coe] at this
    have hz (u : LinearMap.ker g) : u.val.val = ext S (fun i => u.val.val i.val) := by
      funext i
      by_cases hi : i ∈ S
      · exact (ext_in (fun i : S => u.val.val i.val) ⟨i,hi⟩).symm
      · rw [ext_out _ hi]
        exact congrFun (LinearMap.mem_ker.mp u.property) ⟨i,by simp [hi]⟩
    let f : LinearMap.ker g →ₗ[ℝ] LinearMap.ker (sub T S).mulVecLin :=
      { toFun := fun u => ⟨fun i => u.val.val i.val,by
          rw [LinearMap.mem_ker,mulVecLin_apply]
          funext i
          rw [sub_mulVec',← hz u]
          have : T *ᵥ u.val.val = 0 := LinearMap.mem_ker.mp u.val.property
          rw [this]; rfl⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have h3 := LinearMap.finrank_le_finrank_of_injective (f := f) (by
      intro u v huv
      apply Subtype.ext
      apply Subtype.ext
      rw [hz u,hz v]
      exact congrArg (ext S) (congrArg Subtype.val huv))
    have := h.null
    omega
  refine ⟨fun i j => h.symm _ _,fun i j hij => h.off _ _ (fun he => hij (Subtype.ext he)),
    ?_,?_,hnull,?_⟩
  · obtain ⟨l,hl,hp⟩ := h.one
    refine ⟨fun i => l i.val,fun i => hl _,fun u hu => ?_⟩
    rw [sub_pair']
    refine hp _ ?_
    rw [← hu]
    exact sum_ext l u
  · by_contra! hc
    have hp (u : S → ℝ) : 0 ≤ pair (sub T S) u u :=
      (hc (fun i => |u i|) (fun i => abs_nonneg _)).trans
        (pair_abs (T := sub T S) (fun i j hij => h.off _ _ (fun he => hij (Subtype.ext he))) u)
    have h0 : 0 < Module.finrank ℝ (LinearMap.ker (sub T S).mulVecLin) := by omega
    obtain ⟨u,hu⟩ := (Module.finrank_pos_iff_exists_ne_zero).mp h0
    have hk : sub T S *ᵥ u.val = 0 := LinearMap.mem_ker.mp u.property
    have hne : u.val ≠ 0 := fun he => hu (Subtype.ext he)
    let y : S → ℝ := fun i => |u.val i|
    have hy : pair (sub T S) y y = 0 := by
      refine le_antisymm ((pair_abs (T := sub T S)
        (fun i j hij => h.off _ _ (fun he => hij (Subtype.ext he))) u.val).trans ?_) (hp _)
      rw [pair,hk,dotProduct_zero]
    have hy0 := kernel_of_zero (T := sub T S) (fun i j => h.symm _ _) hp hy
    have hyn : y ≠ 0 := fun he => hne (funext fun i => abs_eq_zero.mp (congrFun he i))
    have hin (i : ι) (hi : i ∈ S) : (T *ᵥ ext S y) i = 0 := by
      have := congrFun hy0 ⟨i,hi⟩
      rwa [sub_mulVec'] at this
    have hs := h.sphere (ext S y) (ext_nonneg fun i => abs_nonneg _) (ext_ne_zero hyn)
      (fun i hi => hin i (by by_contra hn; exact hi (ext_out _ hn)))
    have hle : (univ.filter fun i => (T *ᵥ ext S y) i ≠ 0).card ≤ (univ \ S).card := by
      refine card_le_card fun i hi => ?_
      rw [mem_sdiff]
      exact ⟨mem_univ _,fun hm => (mem_filter.mp hi).2 (hin i hm)⟩
    omega
  · intro y hy hne hk
    have hs := h.sphere (ext S y) (ext_nonneg hy) (ext_ne_zero hne) (by
      intro i hi
      have hm : i ∈ S := by by_contra hn; exact hi (ext_out _ hn)
      have := hk ⟨i,hm⟩ (by rwa [← ext_in y ⟨i,hm⟩])
      rwa [sub_mulVec'] at this)
    have hle : (univ.filter fun i => (T *ᵥ ext S y) i ≠ 0).card ≤
        (univ.filter fun i => (sub T S *ᵥ y) i ≠ 0).card + (univ \ S).card := by
      rw [← card_map (Function.Embedding.subtype _)]
      refine (card_le_card (fun i hi => ?_)).trans (card_union_le _ _)
      by_cases hm : i ∈ S
      · refine mem_union_left _ (mem_map.mpr ⟨⟨i,hm⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩)
        rw [sub_mulVec']
        exact (mem_filter.mp hi).2
      · exact mem_union_right _ (by simp [hm])
    omega

end Level

/-- External neighbors of a set. -/
def bd (T : Matrix ι ι ℝ) (K : Finset ι) : Finset ι :=
  univ.filter fun j => j ∉ K ∧ ∃ i ∈ K, T i j ≠ 0

theorem mem_bd {K : Finset ι} {j : ι} : j ∈ bd T K ↔ j ∉ K ∧ ∃ i ∈ K, T i j ≠ 0 := by simp [bd]

namespace Level

private theorem boundary_aux (h : Level r T) (n : ℕ) : ∀ K : Finset ι, K.card ≤ n →
    (∃ z : ι → ℝ, (∀ i, i ∉ K → z i = 0) ∧ pair T z z < 0) →
    ∃ K' ⊆ K, K'.Nonempty ∧ r ≤ (bd T K').card := by
  induction n with
  | zero =>
    rintro K hK ⟨z,hz,hn⟩
    have : z = 0 := funext fun i => hz i (by rw [card_eq_zero.mp (Nat.le_zero.mp hK)]; simp)
    rw [this,pair] at hn
    simp at hn
  | succ n ih =>
    rintro K hK ⟨z,hz,hn⟩
    by_cases hi : ∀ u : ι → ℝ, (∀ i, i ∉ K → u i = 0) → (∀ i ∈ K, (T *ᵥ u) i = 0) → u = 0
    · have hne : K.Nonempty := by
        by_contra he
        rw [not_nonempty_iff_eq_empty] at he
        have : z = 0 := funext fun i => hz i (by simp [he])
        rw [this,pair] at hn
        simp at hn
      refine ⟨K,Subset.rfl,hne,?_⟩
      have hb := h.nonsingular_bound (univ \ bd T K) ?_
      · rwa [sdiff_sdiff_right_self,inf_eq_inter,univ_inter] at hb
      · intro u hu hk
        let a : ι → ℝ := fun i => if i ∈ K then u i else 0
        let b : ι → ℝ := fun i => if i ∈ K then 0 else u i
        have hab : u = a + b := by
          funext i
          by_cases hm : i ∈ K <;> simp [a,b,hm]
        have hfar (i j : ι) (hi : i ∈ K) (hb : b j ≠ 0) : T i j = 0 := by
          by_contra hT
          have hj : j ∉ K := fun hj => hb (by simp [b,hj])
          have : j ∈ bd T K := mem_bd.mpr ⟨hj,i,hi,hT⟩
          exact hb (by simp [b,hj,hu j (by simp [this])])
        have hbK (i : ι) (hi : i ∈ K) : (T *ᵥ b) i = 0 := by
          refine sum_eq_zero fun j _ => ?_
          by_cases hb : b j = 0
          · exact mul_eq_zero_of_right _ hb
          · exact mul_eq_zero_of_left (hfar i j hi hb) _
        have ha : a = 0 := by
          apply hi a (fun i hi => by simp [a,hi])
          intro i hi'
          have hiS : i ∈ univ \ bd T K := by
            rw [mem_sdiff]
            exact ⟨mem_univ _,fun hm => (mem_bd.mp hm).1 hi'⟩
          have := hk i hiS
          rw [hab,mulVec_add,Pi.add_apply,hbK i hi',add_zero] at this
          exact this
        have hub : u = b := by rw [hab,ha,zero_add]
        by_contra hu0
        have hb0 : b ≠ 0 := by rwa [← hub]
        have hzn : pair T (fun i => |z i|) (fun i => |z i|) < 0 :=
          (pair_abs h.off z).trans_lt hn
        have hpos := h.away (fun i => abs_nonneg _) hzn hb0 (fun i j h1 h2 => by
          refine hfar i j ?_ h2
          by_contra hm
          exact h1 (by simp [hz i hm]))
        refine hpos.ne' (sum_eq_zero fun i _ => ?_)
        by_cases hm : i ∈ bd T K
        · rw [← hub,hu i (by simp [hm]),zero_mul]
        · have := hk i (by simp [hm])
          rw [hub] at this
          rw [this,mul_zero]
    · push Not at hi
      obtain ⟨u,hu,hk,hu0⟩ := hi
      obtain ⟨i₀,hi₀⟩ := Function.ne_iff.mp hu0
      have hm : i₀ ∈ K := by by_contra hn'; exact hi₀ (hu _ hn')
      have horth (x : ι → ℝ) (hx : ∀ i, i ∉ K → x i = 0) : pair T x u = 0 := by
        refine sum_eq_zero fun i _ => ?_
        by_cases hiK : i ∈ K
        · rw [hk i hiK,mul_zero]
        · rw [hx i hiK,zero_mul]
      have h1 : ∀ i, i ∉ K.erase i₀ → (z + (-(z i₀)/u i₀) • u) i = 0 := by
        intro i hi
        by_cases he : i = i₀
        · subst i
          simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
          have : u i₀ ≠ 0 := hi₀
          field_simp
          ring
        · have : i ∉ K := fun hiK => hi (mem_erase.mpr ⟨he,hiK⟩)
          simp [hz i this,hu i this]
      have h2 : pair T (z + (-(z i₀)/u i₀) • u) (z + (-(z i₀)/u i₀) • u) < 0 := by
        rw [pair_add_left,pair_add_right,pair_add_right,pair_smul_left,pair_smul_left,
          pair_smul_right,pair_smul_right,horth z hz,horth u hu,pair_comm h.symm u z,
          horth z hz]
        linarith
      obtain ⟨K',hs,hK'⟩ := ih (K.erase i₀) (by rw [card_erase_of_mem hm]; omega) ⟨_,h1,h2⟩
      exact ⟨K',hs.trans (erase_subset _ _),hK'⟩

/-- The boundary criterion. A block with a negative direction contains one with at least
`r` external neighbors. -/
theorem boundary (h : Level r T) {K : Finset ι} {z : ι → ℝ} (hz : ∀ i, i ∉ K → z i = 0)
    (hn : pair T z z < 0) : ∃ K' ⊆ K, K'.Nonempty ∧ r ≤ (bd T K').card :=
  h.boundary_aux K.card K le_rfl ⟨z,hz,hn⟩

theorem bd_single (h : Level r T) (v : ι) : (bd T {v}).card = deg T v := by
  unfold bd deg
  congr 1
  ext j
  simp

/-- A vertex with nonpositive diagonal entry has degree at least `r-2`. -/
theorem diag (h : Level r T) {v : ι} (hv : T v v ≤ 0) : r ≤ deg T v + 2 := by
  have he : pair T (Pi.single v 1) (Pi.single v 1) = T v v := by simp [pair]
  rcases hv.lt_or_eq with hv | hv
  · obtain ⟨K,hK,hne,hb⟩ := h.boundary (K := {v}) (z := Pi.single v 1)
      (fun i hi => by simp at hi; simp [hi]) (by rwa [he])
    have : K = {v} := (subset_singleton_iff.mp hK).resolve_left hne.ne_empty
    rw [this,h.bd_single] at hb
    omega
  · have hT (i : ι) : (T *ᵥ Pi.single v 1) i = T i v := by simp
    refine (h.sphere (Pi.single v 1) ?_ ?_ ?_).trans (Nat.add_le_add_right (card_le_card ?_) 2)
    · intro i
      by_cases hi : i = v <;> simp [hi]
    · intro h0
      have := congrFun h0 v
      simp at this
    · intro i hi
      have : i = v := by by_contra hn; exact hi (by simp [hn])
      rw [hT,this,hv]
    · intro i hi
      have := (mem_filter.mp hi).2
      rw [hT] at this
      refine mem_filter.mpr ⟨mem_univ _,?_,?_⟩
      · rintro rfl
        exact this hv
      · rwa [h.symm]

end Level

/-! ### Elimination of one vertex -/

/-- The matrix after eliminating `v`. -/
def pivot (T : Matrix ι ι ℝ) (v : ι) : Matrix ↥(univ.erase v) ↥(univ.erase v) ℝ :=
  fun i j => T i.val j.val - T i.val v * T v j.val / T v v

theorem Level.pivot (h : Level r T) {v : ι} (hv : 0 < T v v) : Level r (pivot T v) := by
  let S := univ.erase v
  let c : (S → ℝ) → ℝ := fun z => -(∑ j : S, T v j.val * z j) / T v v
  let L : (S → ℝ) → ι → ℝ := fun z => ext S z + Pi.single v (c z)
  have hvS : v ∉ S := notMem_erase _ _
  have hL (z : S → ℝ) (i : S) : L z i.val = z i := by
    have : i.val ≠ v := fun he => hvS (he ▸ i.property)
    simp only [L,Pi.add_apply,ext_in]
    simp [this]
  have hLv (z : S → ℝ) : L z v = c z := by
    simp only [L,Pi.add_apply,ext_out z hvS]
    simp
  have hT (z : S → ℝ) (i : ι) : (T *ᵥ L z) i = ∑ j : S, T i j.val * z j + T i v * c z := by
    simp only [L,mulVec_add,Pi.add_apply,mulVec_ext]
    simp
  have hr (i : ι) : i ∉ Set.range (Subtype.val : S → ι) ↔ i = v := by
    constructor
    · intro hi
      by_contra hne
      exact hi ⟨⟨i,mem_erase.mpr ⟨hne,mem_univ _⟩⟩,rfl⟩
    · rintro rfl ⟨j,hj⟩
      exact hvS (hj ▸ j.property)
  refine Elim.level (f := Subtype.val) (L := L) ⟨Subtype.val_injective,hL,?_,?_,?_,?_,?_⟩ h
  · intro z hz i
    by_cases hi : i ∈ S
    · rw [hL z ⟨i,hi⟩]; exact hz _
    · have : i = v := by by_contra hne; exact hi (mem_erase.mpr ⟨hne,mem_univ _⟩)
      rw [this,hLv]
      refine div_nonneg (neg_nonneg.mpr (sum_nonpos fun j _ => ?_)) hv.le
      exact mul_nonpos_of_nonpos_of_nonneg
        (h.off _ _ (fun he => hvS (he ▸ j.property))) (hz j)
  · refine ⟨fun i j => (if i = j.val then 1 else 0) + if i = v then -T v j.val / T v v else 0,?_⟩
    intro z
    funext i
    simp only [mulVec,dotProduct,add_mul,sum_add_distrib]
    by_cases hi : i ∈ S
    · have hne : i ≠ v := fun he => hvS (he ▸ hi)
      rw [hL z ⟨i,hi⟩]
      simp only [hne,if_false,zero_mul,sum_const_zero,add_zero]
      rw [sum_eq_single (⟨i,hi⟩ : S)]
      · simp
      · intro j _ hj
        rw [if_neg (fun he => hj (Subtype.ext he.symm)),zero_mul]
      · simp
    · have he : i = v := by by_contra hne; exact hi (mem_erase.mpr ⟨hne,mem_univ _⟩)
      subst i
      rw [hLv,sum_eq_zero (fun j _ => ?_),zero_add]
      · simp only [if_true,c,← sum_neg_distrib,sum_div]
        exact sum_congr rfl fun j _ => by ring
      · have hne : v ≠ j.val := fun he => hvS (he ▸ j.property)
        rw [if_neg hne,zero_mul]
  · intro z i hi
    rw [(hr i).mp hi,hT]
    simp only [c]
    field_simp
    ring
  · intro z k
    rw [hT]
    simp only [mulVec,dotProduct,PaperA.pivot,sub_mul,sum_sub_distrib,c]
    rw [sub_eq_add_neg]
    congr 1
    rw [mul_div_assoc',mul_neg,neg_div,mul_sum,sum_div]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  · intro w hw hne
    have he : w = Pi.single v (w v) := by
      funext i
      by_cases hi : i = v
      · subst i; simp
      · rw [hw ⟨i,mem_erase.mpr ⟨hi,mem_univ _⟩⟩]; simp [hi]
    have h0 : w v ≠ 0 := by
      intro h0
      rw [h0] at he
      exact hne (by rw [he]; simp)
    have : pair T w w = w v * w v * T v v := by
      rw [he]; simp [pair]; ring
    rw [this]
    exact mul_pos (mul_self_pos.mpr h0) hv

/-! ### Components -/

/-- No edge leaves the set. -/
def Closed (T : Matrix ι ι ℝ) (C : Finset ι) : Prop := ∀ i ∈ C, ∀ j, j ∉ C → T i j = 0

/-- Every proper nonempty set has an edge leaving it. -/
def Conn (T : Matrix ι ι ℝ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → (∃ q, q ∉ S) → ∃ i ∈ S, ∃ j, j ∉ S ∧ T i j ≠ 0

/-- Passing to the component carrying the negative direction. -/
theorem Level.component (h : Level r T) :
    ∃ C : Finset ι, Closed T C ∧ Level r (sub T C) ∧ Conn (sub T C) := by
  let P : Finset ι → Prop := fun C => Closed T C ∧
    ∃ z : ι → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, i ∉ C → z i = 0) ∧ pair T z z < 0
  obtain ⟨z₀,hz₀,hn₀⟩ := h.neg
  have hex : (univ.filter P).Nonempty :=
    ⟨univ,mem_filter.mpr ⟨mem_univ _,fun i _ j hj => absurd (mem_univ j) hj,z₀,hz₀,
      fun i hi => absurd (mem_univ i) hi,hn₀⟩⟩
  obtain ⟨C,hC,hmin⟩ := exists_min_image _ Finset.card hex
  obtain ⟨hcl,z,hz,hzC,hn⟩ := (mem_filter.mp hC).2
  have hsym : ∀ i, i ∉ C → ∀ j ∈ C, T i j = 0 := fun i hi j hj => by rw [h.symm]; exact hcl j hj i hi
  refine ⟨C,hcl,?_,?_⟩
  · refine Elim.level (f := Subtype.val) (L := ext C) ⟨Subtype.val_injective,ext_in,
      fun u hu => ext_nonneg hu,?_,?_,?_,?_⟩ h
    · refine ⟨fun i j => if i = j.val then 1 else 0,fun u => ?_⟩
      funext i
      simp only [mulVec,dotProduct]
      by_cases hi : i ∈ C
      · rw [ext_in u ⟨i,hi⟩,sum_eq_single (⟨i,hi⟩ : C)]
        · simp
        · intro j _ hj
          rw [if_neg (fun he => hj (Subtype.ext he.symm)),zero_mul]
        · simp
      · rw [ext_out u hi,sum_eq_zero]
        intro j _
        have hne : i ≠ j.val := fun he => hi (he ▸ j.property)
        rw [if_neg hne,zero_mul]
    · intro u i hi
      have hi' : i ∉ C := fun hm => hi ⟨⟨i,hm⟩,rfl⟩
      rw [mulVec_ext]
      exact sum_eq_zero fun j _ => by rw [hsym i hi' _ j.property,zero_mul]
    · intro u k
      rw [sub_mulVec']
    · intro w hw hne
      refine h.away hz hn hne fun i j h1 h2 => ?_
      have hi : i ∈ C := by by_contra hc; exact h1 (hzC i hc)
      have hj : j ∉ C := fun hc => h2 (hw ⟨j,hc⟩)
      exact hcl i hi j hj
  · intro S hS hS'
    by_contra! hc
    let A := S.map (Function.Embedding.subtype _)
    have hAC : A ⊆ C := fun i hi => by
      obtain ⟨j,_,rfl⟩ := mem_map.mp hi
      exact j.property
    have hA (j : C) : j.val ∈ A ↔ j ∈ S := by simp [A]
    have key (i j : ι) (hi : i ∈ A) (hj : j ∉ A) : T i j = 0 := by
      by_cases hjC : j ∈ C
      · exact hc ⟨i,hAC hi⟩ ((hA _).mp hi) ⟨j,hjC⟩ (fun hm => hj ((hA ⟨j,hjC⟩).mpr hm))
      · exact hcl i (hAC hi) j hjC
    let a : ι → ℝ := fun i => if i ∈ A then z i else 0
    let b : ι → ℝ := fun i => if i ∈ A then 0 else z i
    have hab : z = a + b := by
      funext i
      by_cases hm : i ∈ A <;> simp [a,b,hm]
    have h0 : pair T a b = 0 := by
      rw [pair_sum]
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      by_cases hi : i ∈ A <;> by_cases hj : j ∈ A
      · simp [b,hj]
      · rw [key i j hi hj]; ring
      · simp [a,hi]
      · simp [a,hi]
    have hsum : pair T a a + pair T b b < 0 := by
      rw [hab,pair_add_left,pair_add_right,pair_add_right,pair_comm h.symm b a,h0] at hn
      linarith
    obtain ⟨p,hp⟩ := hS
    obtain ⟨q,hq'⟩ := hS'
    by_cases hneg : pair T a a < 0
    · have := hmin A (mem_filter.mpr ⟨mem_univ _,fun i hi j hj => key i j hi hj,a,
        fun i => by simp only [a]; split <;> [exact hz i; exact le_rfl],
        fun i hi => by simp [a,hi],hneg⟩)
      have hlt : A.card < C.card :=
        card_lt_card ⟨hAC,fun hh => hq' ((hA q).mp (hh q.property))⟩
      omega
    · have hb : pair T b b < 0 := by linarith
      have := hmin (C \ A) (mem_filter.mpr ⟨mem_univ _,fun i hi j hj => ?_,b,
        fun i => by simp only [b]; split <;> [exact le_rfl; exact hz i],
        fun i hi => ?_,hb⟩)
      · have hlt : (C \ A).card < C.card :=
          card_lt_card ⟨sdiff_subset,fun hh =>
            (mem_sdiff.mp (hh p.property)).2 ((hA p).mpr hp)⟩
        omega
      · obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
        by_cases hjC : j ∈ C
        · have hjA : j ∈ A := by by_contra hn'; exact hj (mem_sdiff.mpr ⟨hjC,hn'⟩)
          rw [h.symm]
          exact key j i hjA h2
        · exact hcl i h1 j hjC
      · by_cases hiA : i ∈ A
        · simp [b,hiA]
        · simp only [b,hiA,if_false]
          exact hzC i (fun hiC => hi (mem_sdiff.mpr ⟨hiC,hiA⟩))

end ContactProofs.PaperA
