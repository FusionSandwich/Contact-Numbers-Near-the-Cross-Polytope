/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelReject

/-! # A verified table of states

For every level up to 27 a table bounds the number of vertices of maximum degree, and the least
number of vertices, for every excess and every maximum degree. The entries are checked from one
level to the next, with the recursion `State.step` and the spectral test. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {r : ℕ}

theorem State.five {n c M H : ℕ} (hr : 5 ≤ r) (h : State r n c M H) : 5 ≤ c := by
  induction r, hr using Nat.le_induction generalizing n c M H with
  | base =>
    obtain ⟨κ,_,T,h,hc,hd,hn,hx,_⟩ := h
    have : (10:ℤ) ≤ 2*c := tight_five ⟨κ,_,T,h,hc,hd,hn,hx⟩
    omega
  | succ r hr ih =>
    obtain ⟨m,c',M',H',ht,_,h2,_⟩ := h.step (by omega)
    have := ih ht
    have := h.basic
    omega

/-- The scaled bound for the number of incidences above the degree `p`. -/
def heavy (M p n c H : ℕ) : ℕ :=
  if p ≤ 3 then (2*c-n)+(3-p)*n else (M-4)*H*(M-p)+(2*c-n-H*(M-3))*(M-1-p)
def scale (M p : ℕ) : ℕ := if p ≤ 3 then p else (M-4)*p

theorem heavy_mono {M p n c H K : ℕ} (hp : p < M) (hH : H ≤ K) (hK : K*(M-3) ≤ 2*c-n) :
    heavy M p n c H ≤ heavy M p n c K := by
  unfold heavy
  split
  · exact le_rfl
  rename_i h3
  obtain ⟨a,rfl⟩ : ∃ a, p = a+4 := ⟨p-4,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, M = a+5+b := ⟨M-a-5,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k, K = H+k := ⟨K-H,by omega⟩
  obtain ⟨e,he⟩ : ∃ e, 2*c-n = (H+k)*(a+5+b-3)+e := ⟨_,(Nat.add_sub_cancel' hK).symm⟩
  rw [he]
  have e1 : (H+k)*(a+5+b-3)+e-H*(a+5+b-3) = k*(a+2+b)+e := by
    rw [show a+5+b-3 = a+2+b by omega]
    have : (H+k)*(a+2+b)+e = H*(a+2+b)+(k*(a+2+b)+e) := by ring
    omega
  have e2 : (H+k)*(a+5+b-3)+e-(H+k)*(a+5+b-3) = e := by omega
  rw [e1,e2,show a+5+b-4 = a+1+b by omega,show a+5+b-(a+4) = b+1 by omega,
    show a+5+b-1-(a+4) = b by omega]
  nlinarith [Nat.zero_le (k*a),Nat.zero_le k]

/-- The numbers in the spectral test, with `t = T/32` and all terms scaled. -/
def specOK (r M n p B t : ℕ) : Prop :=
  (p = M ∧ M*(M-1)+2 ≤ r ∧ r+2 ≤ n ∧ n ≤ 2*r+2) ∨
  (1 ≤ p ∧ p < M ∧ (M-2)*(p+1)+3 ≤ r ∧ r+2 ≤ n ∧ n ≤ 2*r+2 ∧ 1 ≤ t ∧
    (n-r-1)*B*1024 ≤ scale M p*((n-r)*t^2+2*n*t*32+(2*r+2-n)*n*1024) ∧
    8*(M-p)*(n-r-1)*t*32768+16*(M-p)*(n-r-1)*t^2*1024+10*(M-p)*(n-r-1)*t^3*32+
        2*(M-p)*(n-r-1)*t^4 <
      ((M-1)+2*(M-p))*(2*r+2-n)*n*1048576 +
        (((M-1)+2*(M-p))*2*n+(M-p)*((2*r+2-n)*n))*t*32768 +
        min (((M-1)+2*(M-p))*(n-r)+2*(M-p)*n) (16*(M-p)*(n-r-1))*t^2*1024+(M-p)*(n-r)*t^3*32)

theorem chord {M p e : ℕ} (h3 : 3 < p) (hp : p < M) (h1 : 3 ≤ e) (h2 : e ≤ M) (h : e ≠ M) :
    (M-4)*(e-p) ≤ (e-3)*(M-1-p) := by
  by_cases hc : e ≤ p
  · rw [show e-p = 0 by omega]; simp
  obtain ⟨a,rfl⟩ : ∃ a, p = a+4 := ⟨p-4,by omega⟩
  obtain ⟨g,rfl⟩ : ∃ g, e = a+4+g := ⟨e-a-4,by omega⟩
  obtain ⟨f,rfl⟩ : ∃ f, M = a+5+(g+f) := ⟨M-a-5-g,by omega⟩
  rw [show a+5+(g+f)-4 = a+1+(g+f) by omega,show a+4+g-(a+4) = g by omega,
    show a+4+g-3 = a+1+g by omega,show a+5+(g+f)-1-(a+4) = g+f by omega]
  have : (a+1+g)*(g+f) = (a+1+(g+f))*g+(a+1)*f := by ring
  omega

theorem spec_sound {n c M H K p B t : ℕ} (h : State r n c M H) (h4 : 4 ≤ M) (hHK : H ≤ K)
    (hK : K*(M-3) ≤ 2*c-n) (hB : heavy M p n c K ≤ B) (hs : specOK r M n p B t) : False := by
  have hb := h.basic
  obtain ⟨κ,_,T,h,_,hd,hn,hx,hM,hH,hH0⟩ := h
  rcases hs with ⟨rfl,h1,h2,h3⟩ | ⟨h1,h2,h3,h5,h6,h7,h8,h9⟩
  · exact h.reject_all hM (by omega) h1 (by omega) (by omega)
  have hsum3 : ∑ i, (deg T i - 3) + n = 2*c := by
    have : ((∑ i, (deg T i - 3) + n : ℕ) : ℤ) = exc T := by
      push_cast
      rw [← hn,← card_univ,card_eq_sum_ones,Nat.cast_sum,← sum_add_distrib,exc]
      exact sum_congr rfl fun i _ => by have := hd i; omega
    rw [hx] at this
    exact_mod_cast this
  have hover : (∑ i, (deg T i - p)) * scale M p ≤ p * heavy M p n c H := by
    unfold heavy scale
    by_cases hp3 : p ≤ 3
    · rw [if_pos hp3,if_pos hp3]
      have : ∑ i, (deg T i - p) = (2*c-n)+(3-p)*n := by
        rw [show 2*c-n = ∑ i, (deg T i - 3) by omega]
        have : (3-p)*n = ∑ _i : κ, (3-p) := by rw [sum_const,card_univ,smul_eq_mul,hn,mul_comm]
        rw [this,← sum_add_distrib]
        exact sum_congr rfl fun i _ => by have := hd i; omega
      rw [this,mul_comm]
    · rw [if_neg hp3,if_neg hp3]
      have hcnt : ∑ i, (if deg T i = M then 1 else 0) = H := by rw [← hH,cnt,card_filter]
      have key : (M-4)*∑ i, (deg T i - p) ≤ (M-4)*H*(M-p)+(2*c-n-H*(M-3))*(M-1-p) := by
        have e : 2*c-n-H*(M-3) = ∑ i, (if deg T i = M then 0 else deg T i - 3) := by
          have : ∑ i, (deg T i - 3) = H*(M-3) + ∑ i, (if deg T i = M then 0 else deg T i - 3) := by
            rw [← hcnt,sum_mul,← sum_add_distrib]
            refine sum_congr rfl fun i _ => ?_
            split
            · rename_i he; rw [he]; omega
            · omega
          omega
        rw [e,← hcnt,mul_sum,mul_sum,sum_mul,sum_mul,← sum_add_distrib]
        refine sum_le_sum fun i _ => ?_
        have a1 := hd i
        have a2 := hM i
        split
        · rename_i he; rw [he]; simp
        · rename_i he
          simpa using chord (by omega) h2 a1 a2 he
      calc _ = p*((M-4)*∑ i, (deg T i - p)) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ key
  have hB' := (heavy_mono (c := c) (n := n) h2 hHK hK).trans hB
  have hsc : 0 < scale M p := by
    unfold scale
    split
    · omega
    · exact Nat.mul_pos (by omega) (by omega)
  have hscr : (0:ℝ) < scale M p := by exact_mod_cast hsc
  have c1 : ((M-1 : ℕ):ℝ) = (M:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; simp
  have c2 : ((M-p : ℕ):ℝ) = (M:ℝ)-p := Nat.cast_sub h2.le
  have c3 : ((n-r-1 : ℕ):ℝ) = (n:ℝ)-r-1 := by
    rw [Nat.sub_sub,Nat.cast_sub (by omega)]; push_cast; ring
  have c4 : ((n-r : ℕ):ℝ) = (n:ℝ)-r-1+1 := by rw [Nat.cast_sub (by omega)]; ring
  have c5 : ((2*r+2-n : ℕ):ℝ) = 2*(r:ℝ)+2-n := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  refine h.reject hM h4 h1 h2 h3 hn h5 h6 (E := (B:ℝ)/scale M p) (t1 := (t:ℝ)/32)
    (m := ((min (((M-1)+2*(M-p))*(n-r)+2*(M-p)*n) (16*(M-p)*(n-r-1)) : ℕ) : ℝ))
    ?_ ?_ ?_ ?_ ?_ ?_
  · rw [← mul_div_assoc,le_div_iff₀ hscr]
    exact_mod_cast hover.trans (Nat.mul_le_mul_left _ hB')
  · have : (0:ℝ) < t := by exact_mod_cast h7
    positivity
  · rw [← mul_div_assoc,div_le_iff₀ hscr]
    have := (Nat.cast_le (α := ℝ)).mpr h8
    push_cast [c3,c4,c5] at this
    nlinarith
  · have := (Nat.cast_le (α := ℝ)).mpr (min_le_left (((M-1)+2*(M-p))*(n-r)+2*(M-p)*n) (16*(M-p)*(n-r-1)))
    refine this.trans (le_of_eq ?_)
    push_cast [c1,c2,c4]
    ring
  · have := (Nat.cast_le (α := ℝ)).mpr (min_le_right (((M-1)+2*(M-p))*(n-r)+2*(M-p)*n) (16*(M-p)*(n-r-1)))
    refine this.trans (le_of_eq ?_)
    push_cast [c2,c3]
    ring
  · have := (Nat.cast_lt (α := ℝ)).mpr h9
    generalize min (((M-1)+2*(M-p))*(n-r)+2*(M-p)*n) (16*(M-p)*(n-r-1)) = mm at this ⊢
    push_cast [c1,c2,c3,c4,c5] at this
    linarith

#print axioms spec_sound
end ContactProofs.PaperA
