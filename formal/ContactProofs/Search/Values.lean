/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Level13
import ContactProofs.Search.PlaneGeometry
import ContactProofs.PaperA.LevelSmall
import ContactProofs.PaperA.FourteenUp

/-! # The core at `2d+4` points in dimensions seven to thirteen -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.Search
open PaperA
local instance (priority := 5000) eqFin11 (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {n d : ℕ}

theorem two_points {s w : ℝ} (hs : 2 ≤ s) (hw : 0 < w) (h : w^2 = s-1) : 9 ≤ (s+w)^2 := by
  have : 1 ≤ w := by nlinarith
  nlinarith

theorem three_points {s w : ℝ} (hs : 3 ≤ s) (hw : 0 < w) (h : w^2 = s-1) : 11 ≤ (s+w)^2 := by
  nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hs)]

/-- No graph of a point set remains. -/
theorem no_graph (hd : 7 ≤ d) (hd' : d ≤ 13) {T : Matrix (Fin (2*d+4)) (Fin (2*d+4)) ℝ}
    (h : Level (d+2) T) (hp : Points d T) {G : SimpleGraph (Fin (2*d+4))}
    (hG : ∀ i j, G.Adj i j ↔ i ≠ j ∧ T i j ≠ 0) (ht : tot G ≤ 2*(5*d+3))
    (h7 : d = 7 → tot G ≤ 70) (h8 : d = 8 → tot G ≤ 78) : False := by
  have hred : Reduced (d+2) G := fun _ => ⟨T,h,hG⟩
  obtain ⟨k,H,hR,h4,-⟩ := finish _ G
  have hH := hR.reduced (by omega) hred
  have hk := hR.le
  have h1 := hR.tot
  have plane {U : Finset (Fin k)} {σ : ℕ} (hU : Plane H U σ) (hσ : 1 ≤ σ) (ht : tot G ≤ tot H)
      (hc : U.card + (2*d+4) = d+1+k) : ∃ s : ℕ, σ ≤ s ∧ ∃ w : ℝ, 0 < w ∧ w^2 = s-1 ∧
        ((d+1:ℕ):ℝ) = (s+w)^2 := by
    obtain ⟨U',a1,a2⟩ := hR.plane ht hU
    have a3 : U'.card = d+1 := by omega
    have := plane_count (by omega) h hp.one hG a1 (by omega) (by omega) hp hσ
    rwa [a3] at this
  have : d = 7 ∨ d = 8 ∨ d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h7 := h7 rfl
    obtain ⟨rfl,htH,U,hU,hP⟩ := end9 hH h4 hk (by omega)
    obtain ⟨s,hs,w,hw,hw2,he⟩ := plane hP (by norm_num) (by omega) (by omega)
    have hs' : (2:ℝ) ≤ s := by exact_mod_cast hs
    have h9 := two_points hs' hw hw2
    rw [← he] at h9
    norm_num at h9
  · exact end10 hH h4 hk (by have := h8 rfl; omega)
  · obtain ⟨rfl,htH,U,hU,hP⟩ := end11 hH h4 hk (by omega)
    obtain ⟨s,hs,w,hw,hw2,he⟩ := plane hP (by norm_num) (by omega) (by omega)
    have hs' : (3:ℝ) ≤ s := by exact_mod_cast hs
    have h9 := three_points hs' hw hw2
    rw [← he] at h9
    norm_num at h9
  · exact end12 hH h4 hk (by omega)
  · exact end13 hH h4 hk (by omega)
  · exact end14 hH h4 (by omega)
  · exact end15 hH h4 hk (by omega)

variable {X : Finset (E d)}

theorem four_core_small (hd : 7 ≤ d) (hd' : d ≤ 13) (hn : X.card = 2*d+4) (hX : Separated X)
    (he : noncontacts X ≤ 5*d+3) (h7 : d = 7 → noncontacts X ≤ 35)
    (h8 : d = 8 → noncontacts X ≤ 39) : ContainsCross X := by
  by_contra hc
  have h1 : Level (d+2) (1 - N X) := by
    by_cases h : d ≤ 10
    · exact level_small hd h hn hX he h7 h8 hc
    · exact level_of_no_core (by omega) hn hX he hc
  let e : Fin (2*d+4) ≃ X := (finCongr (by rw [Fintype.card_coe,hn])).trans (Fintype.equivFin X).symm
  let G : SimpleGraph (Fin (2*d+4)) :=
    { Adj := fun i j => i ≠ j ∧ (1 - N X) (e i) (e j) ≠ 0
      symm := ⟨fun i j h => ⟨h.1.symm,by rw [h1.symm]; exact h.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have ht : tot G = 2 * noncontacts X := by
    rw [← deg_noncontacts hX,← Equiv.sum_comp e]
    refine sum_congr rfl fun i _ => ?_
    rw [deg_eq]
    refine card_bij (fun j _ => e j) (fun j hj => ?_) (fun _ _ _ _ h => e.injective h) fun x hx => ?_
    · have := mem_nbr.mp hj
      exact mem_nb.mpr ⟨fun h => this.1 (e.injective h).symm,this.2⟩
    · obtain ⟨a,b⟩ := mem_nb.mp hx
      exact ⟨e.symm x,mem_nbr.mpr ⟨fun h => a (by rw [h]; simp),by simpa using b⟩,by simp⟩
  refine no_graph hd hd' (h1.reindex e) ⟨fun i => (e i).val,fun i j => shift_entry X _ _⟩ (G := G)
    (fun i j => Iff.rfl) (by omega) (fun h => ?_) fun h => ?_
  · have := h7 h; omega
  · have := h8 h; omega

/-- The value at `2d+4` points for `8 ≤ d ≤ 13`. -/
theorem four_eight (hd : 8 ≤ d) (hd' : d ≤ 13) : IsMaxContacts d (2*d+4) (fourValue d) :=
  four_of_containment hd fun X hn hX he h8 =>
    four_core_small (by omega) hd' hn hX he (fun h => by omega) fun h => by
      subst h
      have := h8 ⟨1,le_rfl,by norm_num⟩
      omega

#print axioms four_eight
end ContactProofs.Search
