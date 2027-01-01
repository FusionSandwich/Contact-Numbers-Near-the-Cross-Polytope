/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Locus

/-! # A one-dimensional common-contact locus -/

open Classical Finset Submodule
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

private theorem line_bound {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (hd : Module.finrank ℝ V ≤ 1)
    (f : ι → V) (hi : Function.Injective f) (r : ℝ) (h : ∀ i, ‖f i‖^2 = r) :
    Fintype.card ι ≤ 2 := by
  have aux {n : ℕ} (hn : n ≤ 1) (g : ι → E n) (hg : Function.Injective g)
      (hr : ∀ i, ‖g i‖^2 = r) : Fintype.card ι ≤ 2 := by
    interval_cases n
    · have hu : (univ : Finset ι).card ≤ 1 :=
        card_le_one.mpr fun i _ j _ => hg (by ext a; exact Fin.elim0 a)
      rw [card_univ] at hu
      omega
    · by_contra! hbig
      obtain ⟨i,_,j,_,k,_,hij,hik,hjk⟩ :=
        two_lt_card.mp (show 2 < (univ : Finset ι).card by rwa [card_univ])
      have neq {i j : ι} (hne : i ≠ j) : g i 0 ≠ g j 0 := by
        intro he
        apply hne
        apply hg
        ext a
        fin_cases a
        exact he
      have he (i : ι) : g i 0 ^ 2 = r := by simpa [EuclideanSpace.real_norm_sq_eq] using hr i
      have hh {i j : ι} (hne : i ≠ j) : g i 0 = -g j 0 := by
        have hs : (g i 0 - g j 0) * (g i 0 + g j 0) = 0 := by linarith [he i,he j]
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hs).resolve_left (sub_ne_zero.mpr (neq hne)))
      exact neq hij ((hh hik).trans (hh hjk).symm)
  let e := (stdOrthonormalBasis ℝ V).repr
  exact aux hd (fun i => e (f i)) (e.injective.comp hi) (by intro i; rw [e.norm_map,h])

/-- Common contacts of d affinely independent points lie on a line,
and lie on a fixed sphere, hence there are at most two. -/
theorem common_line {d : ℕ} {W B : Finset (E d)} (hd : 1 ≤ d)
    (hi : AffineIndependent ℝ (fun i : W => i.val)) (hn : d ≤ W.card)
    (h : ∀ x ∈ B, ∀ w ∈ W, dist x w = 1) : B.card ≤ 2 := by
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < W.card by omega)
  let a : W := ⟨w,hw⟩
  let K := directions a
  have hk : Module.finrank ℝ Kᗮ ≤ 1 := by
    have hm := (directions a).finrank_add_finrank_orthogonal
    rw [directions_dim a hi,show Module.finrank ℝ (E d) = d from finrank_euclideanSpace_fin] at hm
    change Module.finrank ℝ (directions a)ᗮ ≤ 1
    omega
  by_cases hem : B.Nonempty
  · obtain ⟨x,hx⟩ := hem
    let f := fun i : B => Kᗮ.orthogonalProjectionOnto (i.val - a.val)
    have hf (i : B) : ‖f i‖^2 = ‖Kᗮ.orthogonalProjectionOnto (x - a.val)‖^2 := by
      have he : K.orthogonalProjectionOnto (i.val - a.val) =
          K.orthogonalProjectionOnto (x - a.val) := by
        rw [← sub_eq_zero, ← map_sub, sub_sub_sub_cancel_right]
        exact orthogonalProjectionOnto_eq_zero_iff.mpr
          (contact_orthogonal a (h _ i.property) (h x hx))
      have ha := norm_sq_eq_add_norm_sq_projection (i.val - a.val) K
      have hb := norm_sq_eq_add_norm_sq_projection (x - a.val) K
      rw [← dist_eq_norm, h _ i.property _ a.property, he] at ha
      rw [← dist_eq_norm, h _ hx _ a.property] at hb
      exact add_left_cancel (ha.symm.trans hb)
    have inj : Function.Injective f := by
      intro i j he
      have hm : i.val - j.val ∈ Kᗮ := contact_orthogonal a (h _ i.property) (h _ j.property)
      have hh : ‖f i - f j‖ = ‖i.val - j.val‖ := by
        dsimp only [f]
        rw [← map_sub,sub_sub_sub_cancel_right,Kᗮ.norm_orthogonalProjectionOnto_apply hm]
      rw [he,sub_self,norm_zero] at hh
      exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hh.symm))
    simpa only [Fintype.card_coe] using line_bound hk f inj _ hf
  · rw [not_nonempty_iff_eq_empty.mp hem,card_empty]; omega

#print axioms common_line
end ContactProofs.PaperA
