/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CoreRecognition
import ContactProofs.PaperA.ListModels

/-! # Reading the Hamming distance from the two exterior points -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d k l : ℕ} {x y u v : E d}

theorem PairModel.exterior (h : PairModel k x y) (hd : 5 ≤ d) : TwoExterior x y := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  rcases h with ⟨hc,s,t,hk,rfl,rfl⟩ | ⟨_,ho,e,s,he,hk,rfl,rfl⟩
  · refine ⟨cap_separated hd1 _,cap_separated hd1 _,(cap_sep_iff hd1 s t).mpr ?_⟩
    rw [hk]
    exact hc.2.1
  · refine ⟨cap_separated hd1 _,hybrid_separated hd2 ?_ e,?_⟩
    · rw [hk]
      exact (threshold_floor hd ho).2.2
    · rw [dist_comm,hybrid_contact hd2 e s he]

/-- At nonintegral threshold, the exterior distance is one only in the
hybrid. In the cap case it determines the number of disagreements. -/
theorem PairModel.distance (h : PairModel k x y) (hd : 5 ≤ d) :
    (CapIndex d k ∧ dist x y ^ 2 = (k : ℝ) / threshold d) ∨
      (k = 0 ∧ ¬ Values.OddSquare d ∧ dist x y ^ 2 = 1) := by
  rcases h with ⟨hc,s,t,hk,rfl,rfl⟩ | ⟨hz,ho,e,s,he,_,rfl,rfl⟩
  · left
    refine ⟨hc,?_⟩
    rw [cap_distance (by omega),hk]
  · right
    refine ⟨hz,ho,?_⟩
    rw [dist_comm,hybrid_contact (by omega) e s he,one_pow]

theorem index_of_congruent (hd : 5 ≤ d) (h : PairModel k x y) (g : PairModel l u v)
    (he : Congruent (completion x y) (completion u v)) : k = l := by
  have hd1 : 1 ≤ d := by omega
  have hh := exterior_distance hd (h.exterior hd) (g.exterior hd) he
  have eq := h.distance hd
  rw [hh] at eq
  have hp := (threshold_pos hd1).ne'
  rcases eq with ⟨ha,hk⟩ | ⟨hz,ho,hk⟩ <;>
    rcases g.distance hd with ⟨hb,hl⟩ | ⟨hz',ho',hl⟩
  · have ht := hk.symm.trans hl
    rw [div_eq_div_iff hp hp] at ht
    exact_mod_cast mul_right_cancel₀ hp ht
  · have ht := hk.symm.trans hl
    rw [div_eq_iff hp,one_mul] at ht
    exact (ho' (oddSquare_of_threshold hd1 ht.symm)).elim
  · have ht := hl.symm.trans hk
    rw [div_eq_iff hp,one_mul] at ht
    exact (ho (oddSquare_of_threshold hd1 ht.symm)).elim
  · exact hz.trans hz'.symm

#print axioms PairModel.distance
#print axioms index_of_congruent

end ContactProofs.PaperA
