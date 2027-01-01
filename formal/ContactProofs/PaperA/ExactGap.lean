/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LengthGap

/-! # The gap between exact distances of caps and companions

Up to signs all companions have the same two coordinates, so the squared distance between any two
caps or companions is a quotient of elements of `ℤ[√(d+1)]` of moderate size. If it is not one,
it is not very near to one. -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

/-- `P` is an integral combination of `1` and `r`, and `P'` its conjugate. -/
def Conj (r P P' : ℝ) : Prop := ∃ A B : ℤ, P = A + B*r ∧ P' = A - B*r

theorem abs_sub_add (a b : ℝ) : |a - b| ≤ |a| + |b| := by
  rw [sub_eq_add_neg,← abs_neg b]; exact abs_add_le _ _

namespace Conj
variable {r P P' Q Q' : ℝ}

theorem int (n : ℤ) : Conj r n n := ⟨n,0,by simp,by simp⟩
theorem root : Conj r r (-r) := ⟨0,1,by simp,by simp⟩
theorem add (h : Conj r P P') (k : Conj r Q Q') : Conj r (P+Q) (P'+Q') := by
  obtain ⟨A,B,rfl,rfl⟩ := h
  obtain ⟨C,D,rfl,rfl⟩ := k
  exact ⟨A+C,B+D,by push_cast; ring,by push_cast; ring⟩
theorem mul {n : ℤ} (hr : r^2 = n) (h : Conj r P P') (k : Conj r Q Q') : Conj r (P*Q) (P'*Q') := by
  obtain ⟨A,B,rfl,rfl⟩ := h
  obtain ⟨C,D,rfl,rfl⟩ := k
  exact ⟨A*C+B*D*n,A*D+B*C,by push_cast; rw [← hr]; ring,by push_cast; rw [← hr]; ring⟩
theorem neg (h : Conj r P P') : Conj r (-P) (-P') := by
  obtain ⟨A,B,rfl,rfl⟩ := h
  exact ⟨-A,-B,by push_cast; ring,by push_cast; ring⟩
theorem sub (h : Conj r P P') (k : Conj r Q Q') : Conj r (P-Q) (P'-Q') := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg

theorem gap {n : ℤ} (hr : r^2 = n) {H : ℝ} (h : Conj r P P') (hH : 1 ≤ H) (h' : |P'| ≤ H)
    (hne : P ≠ 0) : 1/H ≤ |P| := by
  obtain ⟨A,B,h1,h2⟩ := h
  rw [div_le_iff₀ (by linarith)]
  by_cases h0 : P' = 0
  · have h3 : P = ((2*A : ℤ) : ℝ) := by push_cast; linarith
    have h4 : (2*A : ℤ) ≠ 0 := fun h => hne (by rw [h3,h]; simp)
    have h5 : (1:ℝ) ≤ |P| := by rw [h3]; exact_mod_cast Int.one_le_abs h4
    nlinarith
  · have h3 : P*P' = ((A^2-B^2*n : ℤ) : ℝ) := by push_cast; rw [← hr,h1,h2]; ring
    have h4 : (A^2-B^2*n : ℤ) ≠ 0 := fun h => by
      rw [h] at h3
      push_cast at h3
      exact (mul_ne_zero hne h0) h3
    have h5 : (1:ℝ) ≤ |P*P'| := by rw [h3]; exact_mod_cast Int.one_le_abs h4
    rw [abs_mul] at h5
    nlinarith [abs_nonneg P]
end Conj

variable {d K : ℕ}

section
variable (hd : 5 ≤ d) (hK : threshold d - 1 < K ∧ (K:ℝ) < threshold d)
include hd hK

theorem pair_gap {α β γ : ℤ} (hα : |α| ≤ 1) (hβ : |β| ≤ 2) (hγ : |γ| ≤ d)
    (hne : α*hybridU d K^2 + β*(hybridU d K*hybridT d K) + γ*hybridT d K^2 ≠ 2*hybridT d K) :
    1/(2000*capRoot d^8) ≤
      |2*hybridT d K - (α*hybridU d K^2 + β*(hybridU d K*hybridT d K) + γ*hybridT d K^2)| := by
  have hr := root_two hd
  have hq := root_sq d
  have hd2 : 2 ≤ d := by omega
  obtain ⟨w1,w2⟩ := (delta_window d K).mpr hK
  have hD := den_pos hd2 K
  have t1 := t_mul_den hd2 K
  have u1 := u_mul_den hd2 K
  obtain ⟨L,hL⟩ : ∃ L, L = delta d K := ⟨_,rfl⟩
  have hDd : hybridDen d K = d - 1 + (1-L)^2 := by rw [hL]; rfl
  rw [← hL] at w1 w2 t1 u1
  have hLr : L = ((d:ℤ)+1-2*K : ℤ) - capRoot d := by rw [hL,delta]; push_cast; ring
  generalize hybridT d K = T at *
  generalize hybridU d K = U at *
  generalize hybridDen d K = D at *
  generalize capRoot d = r at *
  have hrn : r^2 = ((d+1:ℤ):ℝ) := by rw [hq]; push_cast; ring
  set m : ℤ := (d:ℤ)+1-2*K
  have cL : Conj r L (m+r) := by
    rw [hLr]
    have := (Conj.int (r := r) m).sub Conj.root
    rwa [sub_neg_eq_add] at this
  obtain ⟨L',hL'⟩ : ∃ L', L' = (m:ℝ)+r := ⟨_,rfl⟩
  rw [← hL'] at cL
  have hLL : L' = L + 2*r := by rw [hL',hLr]; ring
  have cd : Conj r (d:ℝ) d := by simpa using Conj.int (r := r) (d:ℤ)
  have c1 : Conj r 1 1 := by simpa using Conj.int (r := r) 1
  have c2 : Conj r 2 2 := by simpa using Conj.int (r := r) 2
  have cs : ∀ {P P' : ℝ}, Conj r P P' → Conj r (P^2) (P'^2) := fun h => by
    rw [sq,sq]; exact h.mul hrn h
  have cD : Conj r D (d-1+(1-L')^2) := by rw [hDd]; exact (cd.sub c1).add (cs (c1.sub cL))
  have cu : Conj r (d-L^2) (d-L'^2) := cd.sub (cs cL)
  have c2L := c2.mul hrn cL
  have cP := (c2.mul hrn (c2L.mul hrn cD)).sub ((((Conj.int α).mul hrn (cs cu)).add
    ((Conj.int β).mul hrn (cu.mul hrn c2L))).add ((Conj.int γ).mul hrn (cs c2L)))
  have hDle : D ≤ 2*r^2 := by
    have : (1-L)^2 ≤ r^2 := sq_le_sq' (by linarith) (by linarith)
    rw [hDd]; linarith only [this,hq]
  have hP : 2*(2*L*D) - (α*(d-L^2)^2 + β*((d-L^2)*(2*L)) + γ*(2*L)^2) =
      (2*T - (α*U^2 + β*(U*T) + γ*T^2))*D^2 := by rw [← t1,← u1]; ring
  have hαR : |(α:ℝ)| ≤ 1 := by exact_mod_cast hα
  have hβR : |(β:ℝ)| ≤ 2 := by exact_mod_cast hβ
  have hγR : |(γ:ℝ)| ≤ r^2 := by
    have : |(γ:ℝ)| ≤ d := by exact_mod_cast hγ
    linarith
  have hL1 : 0 ≤ L' := by linarith
  have hL2 : L' ≤ 4*r := by linarith
  have hd1R : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hD'0 : 0 ≤ (d:ℝ)-1+(1-L')^2 := by linarith only [hd1R,sq_nonneg (1-L')]
  have hL4 : (1-L')^2 ≤ (3*r)^2 := sq_le_sq' (by linarith) (by linarith)
  have hD' : (d:ℝ)-1+(1-L')^2 ≤ 10*r^2 := by linarith only [hL4,hq]
  have hL3 : L'^2 ≤ (4*r)^2 := pow_le_pow_left₀ hL1 hL2 2
  have hu' : |(d:ℝ)-L'^2| ≤ 16*r^2 := by
    rw [abs_le]
    constructor <;> linarith only [hL3,hq,sq_nonneg L',sq_nonneg r]
  have hbound : |2*(2*L'*((d:ℝ)-1+(1-L')^2)) - (α*(d-L'^2)^2 + β*((d-L'^2)*(2*L')) + γ*(2*L')^2)| ≤
      500*r^4 := by
    have r0 : 0 < r := by linarith
    have k1 : |2*(2*L'*((d:ℝ)-1+(1-L')^2))| ≤ 160*r^3 := by
      rw [abs_of_nonneg (by positivity)]
      calc _ = 4*(L'*((d:ℝ)-1+(1-L')^2)) := by ring
        _ ≤ 4*((4*r)*(10*r^2)) := by gcongr
        _ = _ := by ring
    have k2 : |(α:ℝ)*(d-L'^2)^2| ≤ 256*r^4 := by
      rw [abs_mul,abs_pow]
      calc _ ≤ 1*(16*r^2)^2 := by gcongr
        _ = _ := by ring
    have k3 : |(β:ℝ)*((d-L'^2)*(2*L'))| ≤ 256*r^3 := by
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*L')]
      calc _ ≤ 2*((16*r^2)*(2*(4*r))) := by gcongr
        _ = _ := by ring
    have k4 : |(γ:ℝ)*(2*L')^2| ≤ 64*r^4 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2*L')^2)]
      calc _ ≤ r^2*(2*(4*r))^2 := by gcongr
        _ = _ := by ring
    have k5 : r^3*(12/5) ≤ r^4 := by
      have : r^4 = r^3*r := by ring
      rw [this]; gcongr
    have k9 : 0 < r^4 := by positivity
    have k6 := abs_add_le ((α:ℝ)*(d-L'^2)^2 + β*((d-L'^2)*(2*L'))) (γ*(2*L')^2)
    have k7 := abs_add_le ((α:ℝ)*(d-L'^2)^2) (β*((d-L'^2)*(2*L')))
    have k8 := abs_sub_add (2*(2*L'*((d:ℝ)-1+(1-L')^2)))
      ((α:ℝ)*(d-L'^2)^2 + β*((d-L'^2)*(2*L')) + γ*(2*L')^2)
    linarith
  have r0 : 0 < r := by linarith
  have hr4 : 1 ≤ r^4 := one_le_pow₀ (by linarith)
  have h1 := cP.gap hrn (H := 500*r^4) (by linarith) hbound (by
    rw [hP]
    exact mul_ne_zero (fun h => hne (by linarith)) (pow_ne_zero 2 hD.ne'))
  rw [hP,abs_mul,abs_of_pos (pow_pos hD 2)] at h1
  have h2 : D^2 ≤ 4*r^4 := by
    calc _ ≤ (2*r^2)^2 := pow_le_pow_left₀ hD.le hDle 2
      _ = _ := by ring
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  rw [div_le_iff₀ (by positivity)] at h3 ⊢
  calc _ ≤ _ := h3
    _ = _ := by ring

theorem mixed_gap {σ n : ℤ} (hσ : |σ| ≤ 1) (hn : |n| ≤ d)
    (hne : capUnit d*(σ*hybridU d K + n*hybridT d K) ≠ hybridT d K + capUnit d) :
    1/(2000*capRoot d^8) ≤
      |hybridT d K + capUnit d - capUnit d*(σ*hybridU d K + n*hybridT d K)| := by
  have hr := root_two hd
  have hq := root_sq d
  have hd2 : 2 ≤ d := by omega
  obtain ⟨w1,w2⟩ := (delta_window d K).mpr hK
  have hD := den_pos hd2 K
  have t1 := t_mul_den hd2 K
  have u1 := u_mul_den hd2 K
  have a1 : capUnit d*(capRoot d - 1) = 1 := unit_mul (by omega)
  obtain ⟨L,hL⟩ : ∃ L, L = delta d K := ⟨_,rfl⟩
  have hDd : hybridDen d K = d - 1 + (1-L)^2 := by rw [hL]; rfl
  rw [← hL] at w1 w2 t1 u1
  have hLr : L = ((d:ℤ)+1-2*K : ℤ) - capRoot d := by rw [hL,delta]; push_cast; ring
  generalize hybridT d K = T at *
  generalize hybridU d K = U at *
  generalize hybridDen d K = D at *
  generalize capUnit d = c at *
  generalize capRoot d = r at *
  have hrn : r^2 = ((d+1:ℤ):ℝ) := by rw [hq]; push_cast; ring
  set m : ℤ := (d:ℤ)+1-2*K
  have cL : Conj r L (m+r) := by
    rw [hLr]
    have := (Conj.int (r := r) m).sub Conj.root
    rwa [sub_neg_eq_add] at this
  obtain ⟨L',hL'⟩ : ∃ L', L' = (m:ℝ)+r := ⟨_,rfl⟩
  rw [← hL'] at cL
  have hLL : L' = L + 2*r := by rw [hL',hLr]; ring
  have cd : Conj r (d:ℝ) d := by simpa using Conj.int (r := r) (d:ℤ)
  have c1 : Conj r 1 1 := by simpa using Conj.int (r := r) 1
  have c2 : Conj r 2 2 := by simpa using Conj.int (r := r) 2
  have cs : ∀ {P P' : ℝ}, Conj r P P' → Conj r (P^2) (P'^2) := fun h => by
    rw [sq,sq]; exact h.mul hrn h
  have cD : Conj r D (d-1+(1-L')^2) := by rw [hDd]; exact (cd.sub c1).add (cs (c1.sub cL))
  have cu : Conj r (d-L^2) (d-L'^2) := cd.sub (cs cL)
  have c2L := c2.mul hrn cL
  have cP := ((c2L.mul hrn (Conj.root.sub c1)).add cD).sub
    (((Conj.int σ).mul hrn cu).add ((Conj.int n).mul hrn c2L))
  have hDle : D ≤ 2*r^2 := by
    have : (1-L)^2 ≤ r^2 := sq_le_sq' (by linarith) (by linarith)
    rw [hDd]; linarith only [this,hq]
  have hP : 2*L*(r-1) + D - (σ*(d-L^2) + n*(2*L)) =
      (T + c - c*(σ*U + n*T))*(D*(r-1)) := by
    rw [← t1,← u1]
    linear_combination (σ*U*D + n*T*D - D)*a1
  have hσR : |(σ:ℝ)| ≤ 1 := by exact_mod_cast hσ
  have hnR : |(n:ℝ)| ≤ r^2 := by
    have : |(n:ℝ)| ≤ d := by exact_mod_cast hn
    linarith
  have r0 : 0 < r := by linarith
  have hL1 : 0 ≤ L' := by linarith
  have hL2 : L' ≤ 4*r := by linarith
  have hd1R : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hD'0 : 0 ≤ (d:ℝ)-1+(1-L')^2 := by linarith only [hd1R,sq_nonneg (1-L')]
  have hL4 : (1-L')^2 ≤ (3*r)^2 := sq_le_sq' (by linarith) (by linarith)
  have hD' : (d:ℝ)-1+(1-L')^2 ≤ 10*r^2 := by linarith only [hL4,hq]
  have hL3 : L'^2 ≤ (4*r)^2 := pow_le_pow_left₀ hL1 hL2 2
  have hu' : |(d:ℝ)-L'^2| ≤ 16*r^2 := by
    rw [abs_le]
    constructor <;> linarith only [hL3,hq,sq_nonneg L',sq_nonneg r]
  have k5 : r^2*(12/5) ≤ r^3 := by
    have : r^3 = r^2*r := by ring
    rw [this]; gcongr
  have hbound : |2*L'*(-r-1) + ((d:ℝ)-1+(1-L')^2) - (σ*(d-L'^2) + n*(2*L'))| ≤ 30*r^3 := by
    have k1 : |2*L'*(-r-1)| ≤ 16*r^2 := by
      rw [show 2*L'*(-r-1) = -(2*(L'*(r+1))) by ring,abs_neg,abs_of_nonneg (by positivity)]
      calc _ ≤ 2*((4*r)*(2*r)) := by gcongr; linarith
        _ = _ := by ring
    have k2 : |(σ:ℝ)*(d-L'^2)| ≤ 16*r^2 := by
      rw [abs_mul]
      calc _ ≤ 1*(16*r^2) := by gcongr
        _ = _ := by ring
    have k3 : |(n:ℝ)*(2*L')| ≤ 8*r^3 := by
      rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*L')]
      calc _ ≤ r^2*(2*(4*r)) := by gcongr
        _ = _ := by ring
    have k6 := abs_add_le (2*L'*(-r-1)) ((d:ℝ)-1+(1-L')^2)
    rw [abs_of_nonneg hD'0] at k6
    have k7 := abs_add_le ((σ:ℝ)*(d-L'^2)) (n*(2*L'))
    have k8 := abs_sub_add (2*L'*(-r-1) + ((d:ℝ)-1+(1-L')^2)) ((σ:ℝ)*(d-L'^2) + n*(2*L'))
    linarith
  have hr3 : 1 ≤ r^3 := one_le_pow₀ (by linarith)
  have hE : 0 < D*(r-1) := mul_pos hD (by linarith)
  have h1 := cP.gap hrn (H := 30*r^3) (by linarith) hbound (by
    rw [hP]
    exact mul_ne_zero (fun h => hne (by linarith)) hE.ne')
  rw [hP,abs_mul,abs_of_pos hE] at h1
  have h2 : D*(r-1) ≤ 2*r^3 := by
    calc _ ≤ (2*r^2)*r := mul_le_mul hDle (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
  rw [div_le_iff₀ (by positivity)] at h3 ⊢
  refine h3.trans ?_
  have ha := abs_nonneg (T + c - c*(σ*U + n*T))
  generalize |T + c - c*(σ*U + n*T)| = a at ha ⊢
  have h5 : r^6 ≤ r^8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h6 : 0 < r^6 := by positivity
  calc _ = a*(60*r^6) := by ring
    _ ≤ a*(2000*r^8) := mul_le_mul_of_nonneg_left (by linarith) ha
end

/-! ## Sums over the axes -/

def sg (m : Finset (Fin d)) (i : Fin d) : ℤ := if i ∈ m then -1 else 1

theorem sg_cases (m : Finset (Fin d)) (i : Fin d) : sg m i = 1 ∨ sg m i = -1 := by
  unfold sg; split <;> simp

/-- A companion with sign changes. -/
def signedHybrid (e : Fin d) (m : Finset (Fin d)) (k : ℕ) (i : Fin d) : ℝ := sg m i * hybridVector e k i

theorem signed_hybrid (e : Fin d) (m : Finset (Fin d)) (k : ℕ) :
    signed (Equiv.refl _) m (hybrid e k) = site (signedHybrid e m k) := by
  rw [hybrid,signed_site]
  congr 1
  funext i
  unfold signedHybrid sg
  simp only [Equiv.refl_apply]
  by_cases h : i ∈ m <;> simp [h]

theorem cap_sg (s : Finset (Fin d)) (i : Fin d) : capVector s i = sg s i * capUnit d := by
  unfold capVector sg; split <;> simp

theorem sum_sign (ε : Fin d → ℤ) (h : ∀ i, ε i = 1 ∨ ε i = -1) (S : Finset (Fin d)) :
    |∑ i ∈ S, ε i| ≤ d := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ _i ∈ S, (1:ℤ) := sum_le_sum fun i _ => by rcases h i with h | h <;> simp [h]
    _ = S.card := by simp
    _ ≤ d := by exact_mod_cast (card_le_univ S).trans (by simp)

theorem sum_one (ε : Fin d → ℤ) (h : ∀ i, ε i = 1 ∨ ε i = -1) (e : Fin d) (U T : ℝ) :
    ∃ σ n : ℤ, |σ| ≤ 1 ∧ |n| ≤ d ∧
      ∑ i, (ε i:ℝ)*(if i = e then U else T) = σ*U + n*T := by
  refine ⟨ε e,∑ i ∈ univ.erase e, ε i,by rcases h e with h | h <;> simp [h],sum_sign ε h _,?_⟩
  rw [← add_sum_erase _ _ (mem_univ e),if_pos rfl]
  congr 1
  push_cast
  rw [sum_mul]
  exact sum_congr rfl fun i hi => by rw [if_neg (mem_erase.mp hi).1]

theorem sum_two (ε : Fin d → ℤ) (h : ∀ i, ε i = 1 ∨ ε i = -1) (e f : Fin d) (U T : ℝ) :
    ∃ α β γ : ℤ, |α| ≤ 1 ∧ |β| ≤ 2 ∧ |γ| ≤ d ∧
      ∑ i, (ε i:ℝ)*((if i = e then U else T)*(if i = f then U else T)) =
        α*U^2 + β*(U*T) + γ*T^2 := by
  by_cases hef : e = f
  · subst hef
    refine ⟨ε e,0,∑ i ∈ univ.erase e, ε i,by rcases h e with h | h <;> simp [h],by simp,
      sum_sign ε h _,?_⟩
    rw [← add_sum_erase _ _ (mem_univ e),if_pos rfl]
    push_cast
    rw [sum_mul,sum_congr rfl fun i hi => by rw [if_neg (mem_erase.mp hi).1]]
    simp only [zero_mul,Int.cast_zero,add_zero,sq]
  · refine ⟨0,ε e + ε f,∑ i ∈ (univ.erase e).erase f, ε i,by simp,?_,sum_sign ε h _,?_⟩
    · rcases h e with h1 | h1 <;> rcases h f with h2 | h2 <;> simp [h1,h2]
    · rw [← add_sum_erase _ _ (mem_univ e),if_pos rfl,if_neg hef,
        ← add_sum_erase (univ.erase e) _ (mem_erase.mpr ⟨Ne.symm hef,mem_univ f⟩),if_pos rfl,
        if_neg (Ne.symm hef)]
      push_cast
      rw [sum_mul,sum_congr rfl fun i hi => by
        rw [if_neg (mem_erase.mp (mem_erase.mp hi).2).1,if_neg (mem_erase.mp hi).1]]
      ring_nf

/-- Scaled coordinates of a cap or a companion. -/
def Exact (K : ℕ) (v : Fin d → ℝ) : Prop :=
  (∃ s, v = capVector s) ∨ ∃ e m, v = signedHybrid e m K

theorem signedHybrid_norm (hd : 2 ≤ d) (e : Fin d) (m : Finset (Fin d)) (k : ℕ) :
    ∑ i, signedHybrid e m k i ^ 2 = 1 + 2*hybridT d k := by
  rw [← hybrid_norm hd e k]
  refine sum_congr rfl fun i _ => ?_
  unfold signedHybrid
  rcases sg_cases m i with h | h <;> rw [h] <;> push_cast <;> ring

theorem sg_mul (m n : Finset (Fin d)) (i : Fin d) : sg m i * sg n i = 1 ∨ sg m i * sg n i = -1 := by
  rcases sg_cases m i with h | h <;> rcases sg_cases n i with h' | h' <;> simp [h,h']

theorem cap_exact_gap (hd : 5 ≤ d) (s t : Finset (Fin d)) (h : dist (cap s) (cap t) ≠ 1) :
    1/(2000*capRoot d^8) ≤ |dist (cap s) (cap t)^2 - 1| := by
  have hd1 : 1 ≤ d := by omega
  have hr := root_two hd
  have hM := threshold_pos hd1
  have hM2 : threshold d ≤ capRoot d^2/2 := by unfold threshold; nlinarith
  have h3 := integer_gap hd (hamming s t) fun h' => h ((cap_contact_iff hd1 s t).mpr h'.symm)
  change _ ≤ |dist (cap s) (cap t)^2 - 1|
  rw [cap_distance hd1,div_sub_one hM.ne',abs_div,abs_of_pos hM,le_div_iff₀ hM]
  refine le_trans ?_ h3
  have r0 : 0 < capRoot d := by linarith
  have h6 : 1 ≤ capRoot d^5 := one_le_pow₀ (by linarith)
  have h7 : 1/(2000*capRoot d^8) ≤ 1/(5*capRoot d^3) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : capRoot d^8 = capRoot d^3*capRoot d^5 := by ring
    have : 0 < capRoot d^3 := by positivity
    nlinarith
  calc _ ≤ 1/(5*capRoot d^3)*(capRoot d^2/2) := by gcongr
    _ = _ := by field_simp; norm_num

theorem exact_gap (hd : 5 ≤ d) (hK : threshold d - 1 < K ∧ (K:ℝ) < threshold d)
    {v w : Fin d → ℝ} (hv : Exact K v) (hw : Exact K w) :
    dist (site v) (site w) = 1 ∨ 1/(2000*capRoot d^8) ≤ |dist (site v) (site w)^2 - 1| := by
  have hd1 : 1 ≤ d := by omega
  have hd2 : 2 ≤ d := by omega
  have mixed : ∀ (s : Finset (Fin d)) (e : Fin d) (m : Finset (Fin d)),
      dist (site (capVector s)) (site (signedHybrid e m K)) = 1 ∨
      1/(2000*capRoot d^8) ≤ |dist (site (capVector s)) (site (signedHybrid e m K))^2 - 1| := by
    intro s e m
    obtain ⟨σ,n,h1,h2,h3⟩ := sum_one (fun i => sg s i * sg m i) (sg_mul s m) e
      (hybridU d K) (hybridT d K)
    have h4 : ∑ i, capVector s i * signedHybrid e m K i =
        capUnit d*(σ*hybridU d K + n*hybridT d K) := by
      rw [← h3,mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [cap_sg]; unfold signedHybrid hybridVector
      push_cast; ring
    have h5 : dist (site (capVector s)) (site (signedHybrid e m K))^2 - 1 =
        hybridT d K + capUnit d - capUnit d*(σ*hybridU d K + n*hybridT d K) := by
      rw [site_distance,cap_norm hd1,signedHybrid_norm hd2,h4]; ring
    by_cases h6 : capUnit d*(σ*hybridU d K + n*hybridT d K) = hybridT d K + capUnit d
    · left
      rw [contact_sq]; linarith
    · right
      rw [h5]; exact mixed_gap hd hK h1 h2 h6
  rcases hv with ⟨s,rfl⟩ | ⟨e,m,rfl⟩ <;> rcases hw with ⟨t,rfl⟩ | ⟨f,n,rfl⟩
  · by_cases h : dist (cap s) (cap t) = 1
    · exact Or.inl h
    exact Or.inr (cap_exact_gap hd s t h)
  · exact mixed s f n
  · rw [dist_comm]; exact mixed t e m
  · obtain ⟨α,β,γ,h1,h2,h2',h3⟩ := sum_two (fun i => sg m i * sg n i) (sg_mul m n) e f
      (hybridU d K) (hybridT d K)
    have h4 : ∑ i, signedHybrid e m K i * signedHybrid f n K i =
        α*hybridU d K^2 + β*(hybridU d K*hybridT d K) + γ*hybridT d K^2 := by
      rw [← h3]
      refine sum_congr rfl fun i _ => ?_
      unfold signedHybrid hybridVector
      push_cast; ring
    have h5 : dist (site (signedHybrid e m K)) (site (signedHybrid f n K))^2 - 1 =
        2*hybridT d K - (α*hybridU d K^2 + β*(hybridU d K*hybridT d K) + γ*hybridT d K^2) := by
      rw [site_distance,signedHybrid_norm hd2,signedHybrid_norm hd2,h4]; ring
    by_cases h6 : α*hybridU d K^2 + β*(hybridU d K*hybridT d K) + γ*hybridT d K^2 = 2*hybridT d K
    · left
      rw [contact_sq]; linarith
    · right
      rw [h5]; exact pair_gap hd hK h1 h2 h2' h6

#print axioms exact_gap

end ContactProofs.PaperA
