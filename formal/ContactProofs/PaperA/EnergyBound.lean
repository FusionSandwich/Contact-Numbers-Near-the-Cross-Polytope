/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Align
import ContactProofs.PaperA.RigidityList

/-! # Contact strain of a velocity field

The bounds of Theorem `th:conditioning` are proved for sets. A bound for the distance from the
trivial fields by the contact strain passes to congruent sets and to every labelling. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d n : ℕ} {X Y : Finset (E d)}

/-- Sum over ordered contact pairs. This is the squared norm of the contact equations for the
configuration scaled by `√2`. -/
def strain (X : Finset (E d)) (v : E d → E d) : ℝ :=
  ∑ a ∈ X.offDiag, if dist a.1 a.2 = 1 then ⟪a.1 - a.2, v a.1 - v a.2⟫^2 else 0

/-- Every field is within `√K` times the root of its strain from a trivial one. -/
def EnergyBound (X : Finset (E d)) (K : ℝ) : Prop := ∀ v : E d → E d,
  ∃ (b : E d) (W : E d →ₗ[ℝ] E d), (∀ x, ⟪W x, x⟫ = 0) ∧
    ∑ x ∈ X, ‖v x - (b + W x)‖^2 ≤ K * strain X v

theorem strain_nonneg (X : Finset (E d)) (v : E d → E d) : 0 ≤ strain X v :=
  sum_nonneg fun a _ => by split_ifs <;> positivity

theorem strain_mono (h : X ⊆ Y) (v : E d → E d) : strain X v ≤ strain Y v :=
  sum_le_sum_of_subset_of_nonneg (offDiag_mono h) fun a _ _ => by split_ifs <;> positivity

theorem EnergyBound.mono {K L : ℝ} (h : EnergyBound X K) (hK : K ≤ L) : EnergyBound X L := by
  intro v
  obtain ⟨b,W,hW,hb⟩ := h v
  exact ⟨b,W,hW,hb.trans (mul_le_mul_of_nonneg_right hK (strain_nonneg _ _))⟩

theorem EnergyBound.congruent {K : ℝ} (h : EnergyBound X K) (g : Congruent X Y) :
    EnergyBound Y K := by
  obtain ⟨f,rfl⟩ := g
  intro v
  let F := f.toRealAffineIsometryEquiv
  let L := F.linearIsometryEquiv
  have hF : ∀ x y, f x - f y = L (x - y) := by
    intro x y
    have := F.map_vsub x y
    simpa [F,L] using this.symm
  obtain ⟨b,W,hW,he⟩ := h fun x => L.symm (v (f x))
  refine ⟨L b - L (W (L.symm (f 0))),
    L.toLinearEquiv.toLinearMap ∘ₗ W ∘ₗ L.symm.toLinearEquiv.toLinearMap,?_,?_⟩
  · intro x
    have := hW (L.symm x)
    rw [← L.inner_map_map, L.apply_symm_apply] at this
    simpa using this
  · have hen : strain (X.image f) v = strain X fun x => L.symm (v (f x)) := by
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
    rw [hen,sum_image fun a _ b _ h => f.injective h]
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) he
    have h2 : L.symm (f x) = x + L.symm (f 0) := by
      have := hF x 0
      rw [sub_zero] at this
      rw [← sub_eq_iff_eq_add, ← map_sub, this, L.symm_apply_apply]
    rw [← L.norm_map (L.symm _ - _),map_sub,L.apply_symm_apply,map_add]
    simp [h2,map_add]

theorem half_pairs (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ a ∈ (univ : Finset (Fin n)).offDiag, f a.1 a.2 =
      2 * ∑ a : Fin n × Fin n, if a.1 < a.2 then f a.1 a.2 else 0 := by
  have h1 : ∑ a : Fin n × Fin n, (if a.1 < a.2 then f a.1 a.2 else 0) =
      ∑ a : Fin n × Fin n, if a.2 < a.1 then f a.1 a.2 else 0 := by
    rw [← (Equiv.prodComm (Fin n) (Fin n)).sum_comp]
    exact sum_congr rfl fun a _ => by
      by_cases h : a.2 < a.1 <;> simp [h,hf a.1 a.2]
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [← sum_add_distrib]
  have h2 : (univ : Finset (Fin n)).offDiag = univ.filter fun a => a.1 ≠ a.2 := by
    ext a; simp
  rw [h2,sum_filter]
  refine sum_congr rfl fun a _ => ?_
  rcases lt_trichotomy a.1 a.2 with h | h | h
  · simp [h,h.ne,h.not_gt]
  · simp [h]
  · simp [h,h.ne',h.not_gt]

/-- The strain is half the squared norm of the contact map. -/
theorem strain_label {p : Fin n → E d} (hp : SepL p) (v : E d → E d) :
    2 * strain (univ.image p) v = ‖edgeMap p (WithLp.toLp 2 fun i => v (p i))‖^2 := by
  have : (univ.image p).offDiag = (univ : Finset (Fin n)).offDiag.image (Prod.map p p) := by
    ext ⟨a,b⟩
    simp only [mem_offDiag,mem_image,Prod.exists,Prod.map_apply,Prod.mk.injEq,mem_univ,true_and]
    constructor
    · rintro ⟨⟨a,rfl⟩,⟨b,rfl⟩,h⟩
      exact ⟨a,b,fun h' => h (h' ▸ rfl),rfl,rfl⟩
    · rintro ⟨a,b,h,rfl,rfl⟩
      exact ⟨⟨a,rfl⟩,⟨b,rfl⟩,fun h' => h (hp.injective h')⟩
  rw [strain,this,sum_image fun a _ b _ h => (hp.injective.prodMap hp.injective) h]
  simp only [Prod.map_fst,Prod.map_snd]
  rw [half_pairs (fun i j => if dist (p i) (p j) = 1 then ⟪p i - p j, v (p i) - v (p j)⟫^2 else 0)
    fun i j => by
      rw [dist_comm,← neg_sub (p j),← neg_sub (v (p j)),inner_neg_neg]]
  rw [PiLp.norm_sq_eq_of_L2,← mul_assoc,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [edgeMap_apply,Real.norm_eq_abs,sq_abs]
  by_cases ha : a.1 < a.2
  · have : a ∈ pairsL 0 p ↔ dist (p a.1) (p a.2) = 1 := by
      rw [mem_pairsL,hp.contact ha.ne]; simp [ha]
    rw [if_pos ha]
    simp only [this]
    split_ifs <;> ring
  · have : a ∉ pairsL 0 p := fun h => ha (mem_pairsL.mp h).1
    rw [if_neg ha,if_neg this]; ring

/-- The bound for sets gives the bound for the contact map of every labelling. -/
theorem EnergyBound.conditioned {K β : ℝ} {p : Fin n → E d} (h : EnergyBound (univ.image p) K)
    (hp : SepL p) (hK : 0 ≤ K) (hβ : β^2 * K ≤ 2) : Conditioned p β := by
  intro z hz
  let v : E d → E d := Function.extend p (fun i => z i) 0
  have hv (i) : v (p i) = z i := hp.injective.extend_apply _ _ _
  obtain ⟨b,W,hW,hb⟩ := h v
  rw [sum_image fun a _ b _ h => hp.injective h] at hb
  let t : Vel d n := WithLp.toLp 2 fun i => b + W (p i)
  have ht : t ∈ LinearMap.ker (edgeMap p) := by
    rw [LinearMap.mem_ker,edgeMap_zero hp]
    intro i j _
    change ⟪p i - p j, b + W (p i) - (b + W (p j))⟫ = 0
    rw [add_sub_add_left_eq_sub,← map_sub,real_inner_comm,hW]
  have h1 : ‖z‖^2 ≤ ‖z - t‖^2 := by
    have : ⟪z,t⟫ = 0 := by
      rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp hz t ht
    rw [norm_sub_sq_real,this]
    nlinarith [sq_nonneg ‖t‖]
  have h2 : ‖z - t‖^2 ≤ K * strain (univ.image p) v := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) hb
    rw [hv]; rfl
  have h3 : 2 * strain (univ.image p) v = ‖edgeMap p z‖^2 := by
    rw [strain_label hp v]
    congr 3
    ext1 i
    exact hv i
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [mul_pow,← h3]
  have h4 := strain_nonneg (univ.image p) v
  calc β^2*‖z‖^2 ≤ β^2*(K * strain (univ.image p) v) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (sq_nonneg β)
    _ = β^2*K*strain (univ.image p) v := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hβ h4

#print axioms EnergyBound.conditioned
#print axioms EnergyBound.congruent
end ContactProofs.PaperA
