/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ManySigns
import ContactProofs.PaperA.AddClique
import ContactProofs.PaperA.MissParameters
import ContactProofs.PaperA.Marked
import ContactProofs.PaperA.CapCriterion

/-! # A clique of one-axis misses by marking distinct positions -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d j k : ℕ} {t u : ℝ}

theorem MissParameters.site_spec (hp : MissParameters d k t u) (hd : 1 ≤ d)
    (e : Fin d) (s : Finset (Fin d)) :
    (∀ z ∈ cross d, 1 ≤ dist (site (markedWord e s t u)) z) ∧
    degree (cross d) (site (markedWord e s t u)) = d-1 := by
  let v := markedWord e s t u
  have hh : height v = t := by
    rw [height,marked_sum,hp.norm]
    ring
  have ha (i : Fin d) : |v i| = if i = e then |u| else t := by
    by_cases hi : i = e <;> by_cases hs : i ∈ s <;>
      simp [v,markedWord,hi,hs,abs_of_pos hp.pos]
  have hle (i : Fin d) : |v i| ≤ height v := by
    rw [ha,hh]
    split
    · exact hp.interior.le
    · exact le_rfl
  refine ⟨(site_separated_iff v).mpr hle,?_⟩
  rw [degree_site hd hle]
  have he : (univ.filter fun i => |v i| = height v) = univ.erase e := by
    ext i
    by_cases hi : i = e <;> simp [ha,hh,hi,hp.interior.ne]
  rw [he,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]

theorem marked_masks (hsign : ManySigns) (hl : 2*(j+1)^2 ≤ k) (hu : 4*k+j ≤ d) :
    ∃ (e : Fin j → Fin d) (s : Fin j → Finset (Fin d)), Function.Injective e ∧
      (∀ i l, e i ∉ s l) ∧ ∀ i l, i ≠ l → hamming (s i) (s l) = 2*k := by
  let e := fun i : Fin j => (⟨i.val,by omega⟩ : Fin d)
  have hi : Function.Injective e := fun _ _ h => Fin.ext (congrArg (fun k : Fin d => k.val) h)
  let T := univ \ univ.image e
  have hT : 4*k ≤ T.card := by
    unfold T
    rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ hi,
      card_univ,card_univ,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨s,hsub,hs⟩ := hsign j k hl d T hT
  refine ⟨e,fun i => s i.castSucc,hi,?_,?_⟩
  · intro i l h
    exact (mem_sdiff.mp (hsub l.castSucc h)).2 (mem_image_of_mem _ (mem_univ i))
  · intro i l h
    exact hs _ _ (fun he => h (Fin.ext (congrArg (fun a : Fin (j+1) => a.val) he)))

/-- Attainment in the nonintegral case with j at least four. -/
theorem many_lower_misses (hsign : ManySigns) (hj : 4 ≤ j) (hd : 900*(j+2)^2 ≤ d)
    (ho : ¬ Values.OddSquare d) : manyValue d j ∈ contactCounts d (2*d+j) := by
  have hd1 : 1 ≤ d := by nlinarith
  obtain ⟨k,hl,hu⟩ := even_below hd1 ho
  obtain ⟨ha,hb⟩ := sign_range (show 1 ≤ j by omega) hd hl hu.le
  obtain ⟨e,s,hei,hpos,hh⟩ := marked_masks hsign ha hb
  obtain ⟨t,u,hp⟩ := solve_marks (by nlinarith) hl hu
  let x := fun i => site (markedWord (e i) (s i) t u)
  refine clique_lower (a := 1) hd1 x (fun i => (hp.site_spec hd1 (e i) (s i)).1) ?_ ?_ ?_
  · intro i l hil
    unfold x
    rw [contact_sq,site_dist_sq,distinct_marks (hei.ne hil) (hpos i i) (hpos i l)
      (hpos l i) (hpos l l),hh i l hil,Nat.cast_mul,Nat.cast_ofNat,hp.touch]
    norm_num
  · intro i
    unfold x
    rw [(hp.site_spec hd1 (e i) (s i)).2,Nat.sub_add_cancel hd1]
  · rw [manyLoss,if_neg ho,if_neg (by omega : ¬ j ≤ 3),mul_one]

#print axioms marked_masks
#print axioms many_lower_misses

end ContactProofs.PaperA
