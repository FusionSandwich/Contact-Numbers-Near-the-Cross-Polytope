/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.CompanionStrain
import ContactProofs.PaperA.TripleClassification

/-! # Conditioning of the models with a core

Theorem `th:conditioning`, the lower bounds for the configurations that contain the regular
cross-polytope. -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d k l : ℕ} {X Y : Finset (E d)} {x y z : E d}

/-- Velocities on `Y` are controlled by the strain of `X` once the poles are normalized. -/
def Controls (X Y : Finset (E d)) (K : ℝ) : Prop := ∀ (u : E d → E d) (S : ℝ), strain X u ≤ S →
  2 * ∑ y ∈ cross d, ‖u y‖^2 ≤ S → ∑ y ∈ Y, ‖u y‖^2 ≤ K * S

theorem controls_cross (X : Finset (E d)) : Controls X (cross d) (1/2) := fun _ _ _ h => by linarith

theorem Controls.insert {K L : ℝ} (h : Controls X Y K) (hx : ∀ (u : E d → E d) (S : ℝ),
    strain X u ≤ S → 2 * ∑ y ∈ cross d, ‖u y‖^2 ≤ S → ‖u x‖^2 ≤ L * S) :
    Controls X (insert x Y) (K+L) := by
  intro u S h1 h2
  have h3 := h u S h1 h2
  have h4 := hx u S h1 h2
  by_cases hm : x ∈ Y
  · rw [insert_eq_of_mem hm]
    nlinarith [sq_nonneg ‖u x‖]
  · rw [sum_insert hm]; linarith

theorem Controls.bound (hd : 3 ≤ d) {K : ℝ} (hc : cross d ⊆ X) (h : Controls X X K) :
    EnergyBound X K := by
  intro v
  obtain ⟨b,W,hW,hb⟩ := cross_strain hd v
  exact ⟨b,W,hW,h _ _ (strain_sub_trivial X v b W hW).le (hb.trans (strain_mono hc v))⟩

theorem Controls.cap {K : ℝ} (hd : 1 ≤ d) (h : Controls X Y K) (hc : cross d ⊆ X)
    {s : Finset (Fin d)} (hs : cap s ∈ X) : Controls X (Insert.insert (cap s) Y) (K+4) :=
  h.insert fun u _ h1 h2 => cap_velocity hd s hs hc u h1 h2

theorem Controls.companion {K : ℝ} (hd : 5 ≤ d) (h : Controls X Y K) (hc : cross d ⊆ X)
    {e : Fin d} {s : Finset (Fin d)} (he : e ∉ s)
    (hk : threshold d - 1 < s.card ∧ (s.card:ℝ) < threshold d)
    (hx : hybrid e s.card ∈ X) (hs : PaperA.cap s ∈ X) :
    Controls X (Insert.insert (hybrid e s.card) Y) (K+81*d) :=
  h.insert fun u _ h1 h2 => companion_velocity hd e s he hk hx hs hc u h1 h2

theorem completion_sub (x y : E d) : cross d ⊆ completion x y :=
  (subset_insert _ _).trans (subset_insert _ _)

theorem triple_sub (x y z : E d) : cross d ⊆ triple x y z :=
  (completion_sub x y).trans (subset_insert _ _)

theorem two_caps_bound (hd : 3 ≤ d) (s t : Finset (Fin d)) :
    EnergyBound (completion (cap s) (cap t)) (17/2) := by
  have h := ((controls_cross (completion (cap s) (cap t))).cap (by omega)
    (completion_sub _ _) (s := s) (by simp [completion])).cap (by omega)
    (completion_sub _ _) (s := t) (by simp [completion])
  exact (Controls.bound hd (completion_sub _ _) h).mono (by norm_num)

theorem three_caps_bound (hd : 3 ≤ d) (s t r : Finset (Fin d)) :
    EnergyBound (triple (cap s) (cap t) (cap r)) (25/2) := by
  have h := (((controls_cross (triple (cap s) (cap t) (cap r))).cap (by omega)
    (triple_sub _ _ _) (s := s) (by simp [triple,completion])).cap (by omega)
    (triple_sub _ _ _) (s := t) (by simp [triple,completion])).cap (by omega)
    (triple_sub _ _ _) (s := r) (by simp [triple,completion])
  exact (Controls.bound hd (triple_sub _ _ _) h).mono (by norm_num)

theorem PairModel.strain_bound (h : PairModel k x y) (hd : 5 ≤ d) :
    EnergyBound (completion x y) (200*d) := by
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  rcases h with ⟨_,s,t,_,rfl,rfl⟩ | ⟨_,ho,e,s,he,hs,rfl,rfl⟩
  · exact (two_caps_bound (by omega) s t).mono (by linarith)
  · have hw := floor_window hd ho
    rw [← hs] at hw
    have h := ((controls_cross (completion (cap s) (hybrid e s.card))).cap (by omega)
      (completion_sub _ _) (s := s) (by simp [completion])).companion hd
      (completion_sub _ _) he hw (by simp [completion]) (by simp [completion])
    exact (Controls.bound (by omega) (completion_sub _ _) h).mono (by linarith)

theorem TripleModel.strain_bound (h : TripleModel l x y z) (hd : 5 ≤ d) :
    EnergyBound (triple x y z) (200*d) := by
  have hdR : (5:ℝ) ≤ d := by exact_mod_cast hd
  rcases h with ⟨_,_,s,t,u,rfl,rfl,rfl,_⟩ | ⟨ho,_,e,s,t,he,_,hs,ht,_,rfl,rfl,rfl⟩
  · exact (three_caps_bound (by omega) s t u).mono (by linarith)
  · have hw := floor_window hd ho
    rw [← hs] at hw ⊢
    have h := (((controls_cross (triple (cap s) (cap t) (hybrid e s.card))).cap (by omega)
      (triple_sub _ _ _) (s := s) (by simp [triple,completion])).cap (by omega)
      (triple_sub _ _ _) (s := t) (by simp [triple,completion])).companion hd
      (triple_sub _ _ _) he hw (by simp [triple]) (by simp [triple,completion])
    exact (Controls.bound (by omega) (triple_sub _ _ _) h).mono (by linarith)

/-- `β = 1/(10 √d)`. -/
theorem EnergyBound.beta {n : ℕ} {p : Fin n → E d} (h : EnergyBound (univ.image p) (200*d))
    (hd : 1 ≤ d) (hp : SepL p) : Conditioned p (1/(10*Real.sqrt d)) := by
  have hdR : (0:ℝ) < d := by exact_mod_cast hd
  refine h.conditioned hp (by positivity) (le_of_eq ?_)
  rw [div_pow,mul_pow,Real.sq_sqrt hdR.le]
  field_simp; norm_num

/-- `β = 1/4`. -/
theorem EnergyBound.quarter {n : ℕ} {p : Fin n → E d} {K : ℝ} (h : EnergyBound (univ.image p) K)
    (hK : K ≤ 25/2) (hp : SepL p) : Conditioned p (1/4) :=
  (h.mono hK).conditioned hp (by norm_num) (by norm_num)

#print axioms PairModel.strain_bound
#print axioms TripleModel.strain_bound
end ContactProofs.PaperA
