/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Sides

/-! # Next values §2, uncoupled signs and exterior neighbourhoods -/

open Classical Finset Matrix
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {d : ℕ} {X Y S P Q : Finset (E d)} {f : E d → ℝ} {x o : E d}

/-- A normalised positive dependence on an induced subgraph. -/
def Balanced (P : Finset (E d)) (o : E d) : Prop :=
  ∃ u : P → ℝ, (∀ i, 0 < u i) ∧ (∑ i, u i) = 1 ∧
    (1 - N P) *ᵥ u = 0 ∧ moment P u = o

theorem Balanced.sphere (h : Balanced P o) : OnSphere P o := by
  obtain ⟨u,_,hs,hk,rfl⟩ := h
  exact sphere_of_kernel P hs hk

theorem Balanced.critical (h : Balanced P o) : Critical (N P) univ := by
  have hp := h.sphere.psd
  obtain ⟨u,_,hs,hk,_⟩ := h
  refine critical_of_kernel hp (fun i hi => (hi (mem_univ i)).elim) ?_ hk
  rintro rfl
  simp at hs

theorem Balanced.center (h : Balanced P o) {a : E d} (hs : OnSphere P a) : o = a := by
  obtain ⟨u,_,hu,hk,rfl⟩ := h
  have he := hs.balance hk
  simp_rw [smul_sub] at he
  rw [sum_sub_distrib, ← sum_smul, hu, one_smul] at he
  exact sub_eq_zero.mp he

/-- A vertex off a critical block misses it precisely off its sphere. -/
theorem Balanced.hits_iff (h : Balanced P o) (hs : Separated X) (hp : P ⊆ X)
    (hx : x ∈ X) (hn : x ∉ P) : Hits x P ↔ dist x o ^ 2 ≠ 1/2 := by
  have hc := h.sphere
  obtain ⟨u,hu,ht,hk,_⟩ := h
  have he := hc.weighted_excess hk x
  rw [ht, one_mul] at he
  have hd (y : P) : 1 ≤ dist x y.val := hs hx (hp y.property) (fun h => hn (h ▸ y.property))
  constructor
  · rintro ⟨y,hy,hy'⟩ hh
    have ht' : 0 < ∑ i : P, u i * (dist x i.val ^ 2 - 1) := by
      apply sum_pos'
      · exact fun i _ => mul_nonneg (hu i).le (by nlinarith [hd i])
      · let b : P := ⟨y,hy⟩
        exact ⟨b, mem_univ _, mul_pos (hu b) (show 0 < dist x y ^ 2 - 1 by nlinarith)⟩
    rw [he, hh, sub_self] at ht'
    exact lt_irrefl _ ht'
  · intro h
    obtain ⟨i,_,hi⟩ := hc.misses_support (C := univ)
      (fun i hi => (hi (mem_univ i)).elim) (by rw [ht]; norm_num) hk h
    exact ⟨_,i.property,lt_of_le_of_ne (hd i) (Ne.symm hi)⟩

theorem Balanced.same (h : Balanced P o) {a : E d} (h' : Balanced Q a)
    (hs : Separated X) (hp : P ⊆ X) (hq : Q ⊆ X) (hd : Disjoint P Q)
    (he : ¬ Crosses P Q) : a = o := by
  apply h'.center
  intro y hy
  by_contra hno
  exact he (Crosses.symm ⟨y,hy,(h.hits_iff hs hp (hq hy)
    (disjoint_left.mp hd.symm hy)).mpr hno⟩)

/-- If there is no edge between signs, each component is a positive
kernel block. Zero coefficients do not connect the components. -/
theorem Side.balance (s : Side X f P) (hs : Separated X)
    (hr : ∀ x ∈ X, row X f x = 0) (he : ¬ Crosses (positives X f) (positives X (-f))) :
    ∃ o, Balanced P o := by
  let u : P → ℝ := fun i => f i.val
  have hp (i : P) : 0 < u i := s.pos i.property
  have hk : (1 - N P) *ᵥ u = 0 := by
    funext i
    change ((1 - N P) *ᵥ (fun j : P => f j.val)) i = 0
    rw [← row_matrix, ← hr i.val (s.sub i.property)]
    refine sum_subset s.sub fun y hy hn => ?_
    have hd : 1 ≤ dist i.val y := hs (s.sub i.property) hy (fun h => hn (h ▸ i.property))
    rcases hd.eq_or_lt with h | h
    · rw [← h,one_pow,sub_self,zero_mul]
    · have hy' := off_sign hy (fun hm => hn (s.part.closed i.property hm h))
      have h0 : 0 ≤ f y := off_sign_neg hy fun hm =>
        he ⟨i.val,s.part.sub i.property,y,hm,h⟩
      rw [hy'.antisymm h0,mul_zero]
  obtain ⟨a, ha⟩ := s.nonempty
  have ht : 0 < ∑ i, u i := sum_pos' (fun i _ => (hp i).le)
    ⟨⟨a,ha⟩, mem_univ _, hp _⟩
  refine ⟨_, (∑ i, u i)⁻¹ • u, ?_, ?_, ?_, rfl⟩
  · intro i
    exact mul_pos (inv_pos.mpr ht) (hp i)
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
    exact inv_mul_cancel₀ ht.ne'
  · rw [mulVec_smul,hk,smul_zero]

/-- A strictly negative exterior row needs a positive neighbour.
The same holds for a zero row with a negative neighbour. -/
theorem exterior (hs : Separated X) (hx : x ∈ X) (hz : f x = 0)
    (hr : row X f x ≤ 0) (h : row X f x < 0 ∨ Hits x (positives X (-f))) :
    Hits x (positives X f) := by
  by_contra hn
  have ht (y : E d) (hy : y ∈ X) : 0 ≤ (1 - dist x y ^ 2) * f y := by
    by_cases he : x = y
    · subst y
      rw [hz,mul_zero]
    rcases (hs hx hy he).eq_or_lt with hd | hd
    · rw [← hd,one_pow,sub_self,zero_mul]
    · have hf : f y ≤ 0 := off_sign hy (fun hm => hn ⟨y,hm,hd⟩)
      exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) hf
  rcases h with h | ⟨y,hy,hd⟩
  · exact h.not_ge (sum_nonneg ht)
  · have hf : f y < 0 := neg_pos.mp (mem_filter.mp hy).2
    exact hr.not_gt (sum_pos' ht ⟨y,(mem_filter.mp hy).1,mul_pos_of_neg_of_neg
      (by nlinarith) hf⟩)

#print axioms Side.balance
#print axioms Balanced.hits_iff
#print axioms exterior

end ContactProofs.Next
