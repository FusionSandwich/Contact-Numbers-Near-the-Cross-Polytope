/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PairProduct
import ContactProofs.PaperA.PairNorm
import ContactProofs.PaperA.Restriction

/-! # Localization of the transformed energy on adjacent blocks -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA.Pairing

open Matrix
variable {d : ℕ} {W S : Finset (E d)} (P : Pairing (N W))

theorem local_energy (hs : S ⊆ W) (hp : (1-N S).PosDef)
    (hm : ∀ k : W, k.val ∉ S → (P.p k).val ∉ S) {v : W → ℝ}
    (hv : ∀ k : W, k.val ∉ S → v k = 0) : 0 ≤ energy P.T v := by
  have h (k : W) (hk : k.val ∉ S) : (P.C *ᵥ v) k = 0 := by
    rw [P.C_vec,hv k hk,hv _ (hm k hk),mul_zero,mul_zero,add_zero]
  rw [P.T_energy,← restrict_energy hs h]
  exact energy_nonneg hp.posSemidef _

theorem Q_absent {k i : W} (h : dist k.val i.val = 1) (h' : dist (P.p k).val i.val = 1) :
    P.Q k i = 0 := by
  have he {z : W} (hz : dist z.val i.val = 1) : P.G z i = 0 := by
    apply P.G_of_zero
    simp [N,hz]
  rw [P.Q_entry,he h,he h',mul_zero,mul_zero,add_zero]

/-- Outside the block star both columns vanish, even after applying C
on the left and on the right. -/
theorem absent (i : W) (hm : ∀ k : W, k.val ∉ S → (P.p k).val ∉ S)
    (hd : ∀ k : W, k.val ∉ S → dist k.val i.val = 1 ∧ dist k.val (P.p i).val = 1)
    (k : W) (hk : k.val ∉ S) :
    (Pi.single i (1:ℝ) : W → ℝ) k = 0 ∧ (Pi.single (P.p i) (1:ℝ) : W → ℝ) k = 0 ∧
    P.T k i = 0 ∧ P.T k (P.p i) = 0 := by
  obtain ⟨hx,hy⟩ := hd k hk
  obtain ⟨hx',hy'⟩ := hd _ (hm k hk)
  have hn : k ≠ i := by intro h; rw [h,dist_self] at hx; norm_num at hx
  have hn' : k ≠ P.p i := by intro h; rw [h,dist_self] at hy; norm_num at hy
  refine ⟨by rw [Pi.single_eq_of_ne hn],by rw [Pi.single_eq_of_ne hn'],?_⟩
  simp only [P.T_entry,P.inv,P.Q_absent hx hx',P.Q_absent hy hy',mul_zero,add_zero,and_self]

theorem local_tests (i : W) (hs : S ⊆ W) (hp : (1-N S).PosDef)
    (hm : ∀ k : W, k.val ∉ S → (P.p k).val ∉ S)
    (hd : ∀ k : W, k.val ∉ S → dist k.val i.val = 1 ∧ dist k.val (P.p i).val = 1) :
    rowSq P.T i ≤ 1 ∧
      0 ≤ energy P.T (plusVec i (P.p i) + P.T *ᵥ plusVec i (P.p i)) := by
  constructor
  · have he : 0 ≤ energy P.T (Pi.single i 1 + P.T.col i) := by
      apply P.local_energy hs hp hm
      intro k hk
      obtain ⟨h,_,h',_⟩ := P.absent i hm hd k hk
      change (Pi.single i (1:ℝ) : W → ℝ) k + P.T k i = 0
      rw [h,h',add_zero]
    exact sub_nonneg.mp (he.trans (column_energy P.T_hermitian P.T_nonneg
      (fun j => (P.T_zero j).1) i))
  · apply P.local_energy hs hp hm
    intro k hk
    obtain ⟨h₁,h₂,h₃,h₄⟩ := P.absent i hm hd k hk
    rw [Pi.add_apply,plusVec_apply,plusVec,Pi.add_apply,h₁,h₂,h₃,h₄]
    norm_num

#print axioms local_tests

end ContactProofs.PaperA.Pairing
