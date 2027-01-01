/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Rigidity
import ContactProofs.PaperA.ExceptionalSystem
import ContactProofs.PaperA.Classification

/-! # Every maximizer at the second offset is infinitesimally rigid

The first assertion of Theorem `th:stable`. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d k : ℕ} {X : Finset (E d)}

/-- Rigidity of a completion once its two added points are fixed by a fixed core. -/
theorem completion_rigid (hd : 3 ≤ d) {x y : E d}
    (hx : ∀ u : E d, (∀ z ∈ cross d, dist x z = 1 → ⟪x - z, u⟫ = 0) → u = 0)
    (hy : ∀ u : E d, (∀ z ∈ cross d, dist y z = 1 → ⟪y - z, u⟫ = 0) →
      (dist y x = 1 → ⟪y - x, u⟫ = 0) → u = 0) : Rigid (completion x y) := by
  intro v hv
  have hsub : cross d ⊆ completion x y := (subset_insert _ _).trans (subset_insert _ _)
  have hxm : x ∈ completion x y := mem_insert_of_mem (mem_insert_self _ _)
  have hym : y ∈ completion x y := mem_insert_self _ _
  obtain ⟨b,W,hW,he⟩ := cross_motion hd v fun a ha c hc => hv a (hsub ha) c (hsub hc)
  have hm := hv.sub_trivial b W hW
  have h0 : ∀ z ∈ cross d, v z - (b + W z) = 0 := fun z hz => by rw [he z hz, sub_self]
  have hx0 : v x - (b + W x) = 0 := by
    apply hx
    intro z hz hc
    have := hm x hxm z (hsub hz) hc
    simp only [h0 z hz, sub_zero] at this
    exact this
  have hy0 : v y - (b + W y) = 0 := by
    apply hy
    · intro z hz hc
      have := hm y hym z (hsub hz) hc
      simp only [h0 z hz, sub_zero] at this
      exact this
    · intro hc
      have := hm y hym x hxm hc
      simp only [hx0, sub_zero] at this
      exact this
  refine ⟨b,W,hW,?_⟩
  intro z hz
  rcases mem_insert.mp hz with rfl | hz
  · exact sub_eq_zero.mp hy0
  rcases mem_insert.mp hz with rfl | hz
  · exact sub_eq_zero.mp hx0
  · exact he z hz

theorem PairModel.rigid {x y : E d} (h : PairModel k x y) (hd : 5 ≤ d) :
    Rigid (completion x y) := by
  rcases h with ⟨_,s,t,_,rfl,rfl⟩ | ⟨_,ho,e,s,he,hk,rfl,rfl⟩
  · exact completion_rigid (by omega) (cap_fixed (by omega) s)
      fun u hu _ => cap_fixed (by omega) t u hu
  · have hw : threshold d - 1 < s.card ∧ (s.card : ℝ) < threshold d := by
      rw [hk]
      refine ⟨by linarith [Nat.lt_floor_add_one (threshold d)],?_⟩
      refine lt_of_le_of_ne (Nat.floor_le (threshold_pos (by omega)).le) fun hc => ?_
      exact ho ((threshold_integral (by omega)).mp ⟨_,hc.symm⟩)
    have hc := hybrid_contact (show 2 ≤ d by omega) e s he
    exact completion_rigid (by omega) (cap_fixed (by omega) s)
      fun u hu hz => hybrid_fixed (by omega) hw e s he rfl u hu (hz hc)

theorem exceptional_rigid : Rigid exceptional := by
  intro v hv
  let x : ℕ → ℕ → ℝ := fun i k => v (exceptionPoint (Fin.ofNat 13 i)) (Fin.ofNat 5 k)
  have hx : ∀ (i : Fin 12) (k : Fin 5), x i k = v (exceptionPoint i.castSucc) k := by
    intro i k
    have h1 : Fin.ofNat 13 (i : ℕ) = i.castSucc := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have h2 : Fin.ofNat 5 (k : ℕ) = k := Fin.ext (Nat.mod_eq_of_lt k.isLt)
    simp only [x, h1, h2]
  have r0 : Real.sqrt 2 ≠ 0 := by positivity
  have hm : ExceptionMotion x := by
    apply ExceptionMotion.of_contacts
    intro i j hij
    have h := hv _ (mem_image_of_mem _ (mem_univ i)) _ (mem_image_of_mem _ (mem_univ j))
      ((exception_contact _ _).mpr hij)
    rw [PiLp.inner_apply] at h
    have h2 := congrArg (fun z => z * (10 * Real.sqrt 2)) h
    simp only [zero_mul, sum_mul] at h2
    rw [← h2]
    apply sum_congr rfl
    intro k _
    rw [hx, hx]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply, exceptionPoint, site_apply]
    field_simp
  refine ⟨WithLp.toLp 2 fun k => ExceptionMotion.shift x k,
    skewMap fun k l => ExceptionMotion.turn x k l * Real.sqrt 2,
    skewMap_skew _ fun k l => by rw [ExceptionMotion.turn_skew x k l]; ring,?_⟩
  intro z hz
  obtain ⟨i,_,rfl⟩ := mem_image.mp hz
  ext k
  rw [PiLp.add_apply, skewMap_apply, ← hx i k, hm.solved i k]
  congr 1
  apply sum_congr rfl
  intro l _
  rw [exceptionPoint, site_apply]
  field_simp

theorem HasType.rigid (h : HasType k X) (hd : 5 ≤ d) : Rigid X := by
  rcases h with ⟨x,y,hp,hc⟩ | ⟨_,h5,he⟩
  · exact (hp.rigid hd).congruent hc
  · subst d
    exact exceptional_rigid.congruent he

/-- First assertion of Theorem `th:stable`. -/
def TwoRigid : Prop := ∀ d : ℕ, 5 ≤ d → ∀ X : Finset (E d), MaximizesTwo X → Rigid X

theorem two_rigid : TwoRigid := by
  intro d hd X hX
  obtain ⟨k,hk⟩ := list_exhaustive hd ((maximizesTwo_iff hd).mp hX)
  exact hk.rigid hd

#print axioms two_rigid

end ContactProofs.PaperA
