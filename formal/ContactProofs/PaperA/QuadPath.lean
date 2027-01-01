/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.QuadExpansion
import ContactProofs.PaperA.QuadInequality

/-! # Exclusion of the path with three free signs -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.QuadPlane

open scoped RealInnerProductSpace
variable {d : ℕ} {Z O : Finset (E d)} {c x y : E d}
variable {F : QuadFrame Z} (G : QuadPlane F c)
variable (H : QuadData Z O c)
include H

include G

theorem norm_lower (hx : x ∈ O) : 6 ≤ ‖ray c x‖^2 := by
  have hdim := H.dim
  have hd : (6:ℝ) ≤ d := by exact_mod_cast (show 6 ≤ d by omega)
  have ha := path_ratio G.up G.vp G.eqn
  have hb := path_ratio G.vp G.up (by linarith [G.eqn])
  rw [← real_inner_self_eq_norm_sq,G.dot H hx hx]
  have h1 : TripleSign.flips (F.word c x) (F.word c x) = 0 := by simp [TripleSign.flips]
  rw [h1,Nat.cast_zero]
  rcases G.alternatives H hx with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> nlinarith

theorem word_eq (hx : x ∈ O) (hy : y ∈ O) (hne : G.point x ≠ G.point y) :
    F.word c x = F.word c y := by
  have hxy : x ≠ y := fun h => hne (congrArg G.point h)
  have he := ray_gt_three (H.pos _ hx) (H.pos _ hy) (G.norm_lower H hx) (G.norm_lower H hy)
    (H.touch _ hx _ hy hxy)
  rw [G.dot H hx hy] at he
  have hp := path_dot_neg (path_ratio G.up G.vp G.eqn)
    (path_ratio G.vp G.up (by linarith [G.eqn])) (G.alternatives H hx) (G.alternatives H hy) hne
  have hdim := H.dim
  have hd : (d:ℝ) ≤ 7 := by exact_mod_cast (show d ≤ 7 by omega)
  apply flips_eq_zero
  by_contra hz
  have hi : (1:ℝ) ≤ (TripleSign.flips (F.word c x) (F.word c y) : ℝ) := by
    exact_mod_cast (show 1 ≤ TripleSign.flips (F.word c x) (F.word c y) by omega)
  linarith only [hi,he,hp,hd]

theorem same_plane (hx : x ∈ O) (hy : y ∈ O) (h : G.point x = G.point y) :
    F.residual c x = F.residual c y := by
  have hl : G.l x = G.l y := congrArg Prod.fst h
  have hr : G.r x = G.r y := congrArg Prod.snd h
  rw [G.expand H hx,G.expand H hy,expansion,expansion,hl,hr]

theorem impossible : False := by
  have hn := QuadFrame.count_outside H
  have hex : ∃ x ∈ O, ∃ y ∈ O, G.point x ≠ G.point y := by
    by_contra! h
    exact F.varies H fun _ hx _ hy => G.same_plane H hx hy (h _ hx _ hy)
  obtain ⟨a,ha,b,hb,hab⟩ := hex
  have hword (x) (hx : x ∈ O) : F.word c x = F.word c a := by
    by_cases h : G.point x = G.point a
    · have hh : G.point x ≠ G.point b := by rw [h]; exact hab
      exact (G.word_eq H hx hb hh).trans (G.word_eq H ha hb hab).symm
    · exact G.word_eq H hx ha h
  have hi : Set.InjOn G.point (↑O : Set (E d)) := by
    intro x hx y hy h
    have hr := G.same_plane H hx hy h
    rw [QuadFrame.residual,QuadFrame.residual,hword _ hx,hword _ hy] at hr
    have he : ray c x = ray c y := by
      have hi := congrArg (fun z => z + F.sumSigns c (F.word c a)) hr
      simpa only [sub_add_cancel] using hi
    have ht := same_excess (H.pos _ hx) (H.pos _ hy) (by rw [he])
    have hv := ray_scale (H.pos _ hx)
    rw [he,ht,ray_scale (H.pos _ hy)] at hv
    have hu : Real.sqrt 2 • ((x-c)-(y-c)) = 0 := by rw [smul_sub,hv,sub_self]
    have hz : x-c = y-c := sub_eq_zero.mp ((smul_eq_zero.mp hu).resolve_left (by positivity))
    exact (sub_add_cancel x c).symm.trans ((congrArg (· + c) hz).trans (sub_add_cancel y c))
  let p := -(1+G.v)/G.u
  let q := -(1+G.u)/G.v
  have hsub : O.image G.point ⊆ ({(1,1),(p,1),(1,q)} : Finset (ℝ × ℝ)) := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    simp only [point,mem_insert,mem_singleton,Prod.mk.injEq,p,q]
    exact G.alternatives H hx
  have hh := card_le_card hsub
  rw [card_image_of_injOn hi] at hh
  have h0 := card_insert_le ((1:ℝ),(1:ℝ)) ({(p,1),(1,q)} : Finset (ℝ × ℝ))
  have h1 := card_insert_le (p,(1:ℝ)) ({(1,q)} : Finset (ℝ × ℝ))
  rw [card_singleton] at h1
  omega

#print axioms impossible

end ContactProofs.PaperA.QuadPlane
