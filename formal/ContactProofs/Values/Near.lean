/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Dependence
import ContactProofs.Values.Basics

/-! NEAR, Theorem B. At the boundary of the elementary vertex-cover
bound every vertex misses at most one other point. A dependence on a
one-point deletion rules out two missing edges on d+3 vertices. -/

open Finset Classical
noncomputable section
namespace ContactProofs.Values

variable {d : ℕ} {X : Finset (E d)} {x y : E d}

def deficit (X : Finset (E d)) := X.card.choose 2 - contacts X
def far (X : Finset (E d)) (x : E d) :=
  (X.erase x).filter fun y => dist x y ≠ 1

theorem deficit_eq (X : Finset (E d)) :
    deficit X + contacts X = X.card.choose 2 :=
  Nat.sub_add_cancel (contacts_le_choose X)

theorem mem_far : y ∈ far X x ↔ y ≠ x ∧ y ∈ X ∧ dist x y ≠ 1 := by
  simp [far, and_assoc]

theorem far_symm (hx : x ∈ X) (hy : y ∈ far X x) : x ∈ far X y := by
  obtain ⟨hn,hy,hd⟩ := mem_far.mp hy
  exact mem_far.mpr ⟨hn.symm,hx,by rwa [dist_comm]⟩

theorem degree_far (hx : x ∈ X) :
    degree X x + (far X x).card = X.card - 1 := by
  have h := deg_add (notMem_erase x X) x
  rw [insert_erase hx] at h
  simp at h
  rw [h]
  unfold degree far
  rw [card_filter_add_card_filter_not, card_erase_of_mem hx]

theorem deficit_erase (hx : x ∈ X) :
    deficit X = deficit (X.erase x) + (far X x).card := by
  have h := deficit_eq X
  have g := deficit_eq (X.erase x)
  have k : X.card.choose 2 = (X.erase x).card.choose 2 + (X.erase x).card := by
    have e : X.card = (X.erase x).card + 1 := by
      have := card_pos.mpr ⟨x,hx⟩
      rw [card_erase_of_mem hx]
      omega
    rw [e, Nat.choose_succ_succ]
    simp [Nat.add_comm]
  rw [k, edge_remove hx] at h
  have b := degree_far hx
  rw [card_erase_of_mem hx] at h g
  omega

theorem linked (hx : x ∈ X) (hy : y ∈ far X x) : 1 ≤ deficit X := by
  have := card_pos.mpr ⟨_,hy⟩
  rw [deficit_erase hx]
  omega

private theorem row_diag {f : E d → ℝ} {c : ℝ}
    (p : ∀ z, ∑ w ∈ X, f w * (1 - dist z w ^ 2) = c)
    (hx : x ∈ X) (h : ∀ y ∈ X, y ≠ x → dist x y = 1) : f x = c := by
  specialize p x
  rw [sum_eq_single_of_mem (f := fun w => f w * (1 - dist x w ^ 2))
    x hx (fun y hy hn => by simp [h y hy hn])] at p
  simpa using p

/-- Equilateral sets have at most d+1 vertices. -/
theorem has_far (X : Finset (E d)) (hn : d + 1 < X.card) :
    ∃ x ∈ X, ∃ y, y ∈ far X x := by
  by_contra h
  obtain ⟨f,hs,hv,u,hu,hnz⟩ := dependence X hn
  obtain ⟨c,p⟩ := potential hs hv
  have he : ∀ x ∈ X, f x = c := by
    intro x hx
    apply row_diag p hx
    intro y hy hne
    by_contra hf
    exact h ⟨x,hx,y,mem_far.mpr ⟨hne,hy,hf⟩⟩
  have ec : (∑ x ∈ X, f x) = ∑ _x ∈ X, c := sum_congr rfl he
  rw [ec, sum_const, nsmul_eq_mul] at hs
  have hc := (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast (by omega : X.card ≠ 0))
  exact hnz ((he u hu).trans hc)

/-- Remove an endpoint of a missing edge until a simplex remains. -/
theorem cover_bound (X : Finset (E d)) : X.card ≤ d + 1 + deficit X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases hn : d + 1 < X.card
    · obtain ⟨x,hx,y,hy⟩ := has_far X hn
      have b := ih (X.erase x) (erase_ssubset hx)
      rw [card_erase_of_mem hx] at b
      rw [deficit_erase hx]
      have := card_pos.mpr ⟨_,hy⟩
      omega
    · omega

private theorem match_row (h : X.card = d + 1 + deficit X)
    (hx : x ∈ X) (hy : y ∈ far X x) :
    ∀ z ∈ X, z ≠ x → z ≠ y → dist x z = 1 := by
  have b := cover_bound (X.erase x)
  rw [card_erase_of_mem hx] at b
  rw [deficit_erase hx] at h
  have hc : (far X x).card ≤ 1 := by omega
  intro z hz hn hne
  by_contra hf
  exact hne (card_le_one.mp hc z (mem_far.mpr ⟨hn,hz,hf⟩) y hy)

/-- A zero-potential dependence cannot be supported on a clique
with at most one missing edge. -/
private theorem sparse_kernel (hs : Separated X) (hm : deficit X ≤ 1)
    {f : E d → ℝ} (hf : ∑ z ∈ X, f z = 0)
    (p : ∀ z, ∑ w ∈ X, f w * (1 - dist z w ^ 2) = 0)
    (hx : x ∈ X) (hn : f x ≠ 0) : False := by
  have hm' : ¬ ∀ y ∈ X, y ≠ x → dist x y = 1 := fun h => hn (row_diag p hx h)
  push Not at hm'
  obtain ⟨y,hy,hyx,hd⟩ := hm'
  have hy' : y ∈ X.erase x := mem_erase.mpr ⟨hyx,hy⟩
  have hyf : y ∈ far X x := mem_far.mpr ⟨hyx,hy,hd⟩
  have hpos := card_pos.mpr ⟨_,hyf⟩
  rw [deficit_erase hx] at hm
  have onlyY : ∀ z ∈ X.erase x, z ≠ y → dist x z = 1 := by
    intro z hz hnz
    by_contra h
    exact hnz (card_le_one.mp (by omega : (far X x).card ≤ 1) z
      (mem_filter.mpr ⟨hz,h⟩) y hyf)
  have zero : ∀ z ∈ X.erase x, z ≠ y → f z = 0 := by
    intro z hz hnz
    apply row_diag p (mem_erase.mp hz).2
    intro w hw hwz
    by_cases he : w = x
    · rw [he,dist_comm]
      exact onlyY z hz hnz
    by_contra hnw
    have b := linked hz (mem_far.mpr ⟨hwz,mem_erase.mpr ⟨he,hw⟩,hnw⟩)
    omega
  rw [← add_sum_erase _ _ hx, sum_eq_single_of_mem y hy' zero] at hf
  specialize p x
  rw [← add_sum_erase _ _ hx,
    sum_eq_single_of_mem (f := fun w => f w * (1 - dist x w ^ 2)) y hy'
    (fun z hz hnz => by rw [zero z hz hnz, zero_mul])] at p
  rw [dist_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero, mul_one] at p
  have hd' : 1 ≤ dist x y := hs hx hy hyx.symm
  have fy : f y = -f x := by linarith
  rw [fy] at p
  apply hn
  exact (mul_eq_zero.mp (by linarith : f x * dist x y ^ 2 = 0)).resolve_right
    (pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hd')))

/-- In the equality case of the cover bound, a missing pair x,y forces
every dependence on X minus x to have zero potential (evaluate at y and x). -/
private theorem boundary (hs : Separated X) (h : X.card = d + 1 + deficit X)
    (hn : X.card = d + 3) : False := by
  obtain ⟨x,hx,y,hy⟩ := has_far X (by omega)
  obtain ⟨hyx,hyX,_⟩ := mem_far.mp hy
  have hy' : y ∈ X.erase x := mem_erase.mpr ⟨hyx,hyX⟩
  obtain ⟨f,hf,hv,u,hu,hnu⟩ := dependence (X.erase x) (by rw [card_erase_of_mem hx]; omega)
  obtain ⟨c,p⟩ := potential hf hv
  have fy : f y = c := by
    apply row_diag p hy'
    intro z hz hzy
    exact match_row h hyX (far_symm hx hy) z (mem_erase.mp hz).2 hzy (mem_erase.mp hz).1
  have px := p x
  rw [sum_eq_single_of_mem (f := fun w => f w * (1 - dist x w ^ 2)) y hy' (fun z hz hzy => by
    simp [match_row h hx hy z (mem_erase.mp hz).2 (mem_erase.mp hz).1 hzy]), fy] at px
  have hd : 1 ≤ dist x y := hs hx hyX hyx.symm
  have hc : c = 0 :=
    (mul_eq_zero.mp (by linarith : c * dist x y ^ 2 = 0)).resolve_right
      (pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one hd)))
  rw [hc] at p
  have hpos := card_pos.mpr ⟨_,hy⟩
  rw [deficit_erase hx] at h
  exact sparse_kernel (sep_sub hs (erase_subset _ _)) (by omega) hf p hu hnu

theorem near_bound (X : Finset (E d)) (hs : Separated X) (hn : d + 3 ≤ X.card) :
    X.card ≤ d + deficit X := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    by_cases h : X.card = d + 3
    · have := cover_bound X
      by_contra hbad
      exact boundary hs (by omega) h
    obtain ⟨x,hx,y,hy⟩ := has_far X (by omega)
    have hpos := card_pos.mpr ⟨_,hy⟩
    have b := ih (X.erase x) (erase_ssubset hx) (sep_sub hs (erase_subset _ _))
      (by rw [card_erase_of_mem hx]; omega)
    rw [card_erase_of_mem hx] at b
    rw [deficit_erase hx]
    omega

/-- NEAR, Theorem B. -/
theorem nearClique_proof : Values.nearClique := by
  rintro d n _ hn X rfl hs
  have := near_bound X hs hn
  have := deficit_eq X
  omega

end ContactProofs.Values
