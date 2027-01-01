/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Frame

/-! # An orthonormal basis of points on the critical sphere -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {ι ω : Type*} [Fintype ι]

/-- One point is left out of every component and the others are pairwise orthogonal. -/
structure Omits (b : ι → E d) (A : Finset (Finset ι)) (r : Finset ι → ι) : Prop where
  mem : ∀ C ∈ A, r C ∈ C
  orth : ∀ i j, i ≠ j → (∀ C ∈ A, i ≠ r C) → (∀ C ∈ A, j ≠ r C) → ⟪b i,b j⟫ = 0

namespace Frame
variable {b : ι → E d} {v : ω → E d} {g : ω → ℝ} {A : Finset (Finset ι)} {y : ι → ℝ}
  {r : Finset ι → ι} (F : Frame b v g A y)
include F

theorem kept (hr : Omits b A r) : (univ.filter fun i => ∀ C ∈ A, i ≠ r C).card = d := by
  have h : (univ.filter fun i => ¬ ∀ C ∈ A, i ≠ r C) = A.image r := by
    ext i
    simp only [mem_filter,mem_univ,true_and,mem_image,not_forall,ne_eq,not_not]
    exact ⟨fun ⟨C,hC,h⟩ => ⟨C,hC,h.symm⟩,fun ⟨C,hC,h⟩ => ⟨C,hC,h.symm⟩⟩
  have hi : (A.image r).card = A.card := by
    refine card_image_of_injOn fun C hC D hD he => ?_
    exact F.same hC hD (hr.mem C hC) ((show r C = r D from he) ▸ hr.mem D hD)
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (p := fun i => ∀ C ∈ A, i ≠ r C)
  rw [h,hi,card_univ,F.size] at h1
  omega

theorem expand (hr : Omits b A r) (u w : E d) :
    ⟪u,w⟫ = ∑ i ∈ univ.filter (fun i => ∀ C ∈ A, i ≠ r C), ⟪u,b i⟫ * ⟪w,b i⟫ := by
  let K := univ.filter fun i => ∀ C ∈ A, i ≠ r C
  let f : K → E d := fun i => b i.val
  have ho : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    intro i j
    split_ifs with h
    · rw [h]; exact F.unit _
    · exact hr.orth _ _ (fun e => h (Subtype.ext e)) (mem_filter.mp i.property).2
        (mem_filter.mp j.property).2
  have hc : Module.finrank ℝ (E d) = Fintype.card K := by
    rw [Fintype.card_coe,F.kept hr]; exact finrank_euclideanSpace_fin
  obtain ⟨e,he⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (s := Set.univ) hc
    (v := f) (ho.comp _ Subtype.val_injective)
  rw [← e.sum_inner_mul_inner u w,← sum_coe_sort K]
  refine sum_congr rfl fun i _ => ?_
  rw [he i (Set.mem_univ _),real_inner_comm w (f i)]

/-- With antipodal pairs only, two outside points exclude an odd dimension. -/
theorem odd_absurd (h2 : ∀ C ∈ A, C.card = 2) (hd : Odd d) (x x' : ω) (hx : x ≠ x')
    (ho : ∀ i j, i ≠ j → (∀ C ∈ A, i ∉ C) → (∀ C ∈ A, j ∉ C) → ⟪b i,b j⟫ = 0) : False := by
  have hex : ∀ C : Finset ι, ∃ i, C ∈ A → i ∈ C := by
    intro C
    by_cases h : C.Nonempty
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · by_cases hC : C ∈ A
      · have := F.two C hC
        rw [not_nonempty_iff_eq_empty] at h
        subst h; simp at this
      · obtain ⟨i⟩ : Nonempty ι := by
          rw [← Fintype.card_pos_iff,F.size]
          obtain ⟨k,hk⟩ := hd
          omega
        exact ⟨i,fun h => absurd h hC⟩
  choose r hr using hex
  have hO : Omits b A r := by
    refine ⟨hr,fun i j hij hi hj => ?_⟩
    by_cases h1 : ∃ C ∈ A, i ∈ C
    · obtain ⟨C,hC,hiC⟩ := h1
      by_cases h3 : j ∈ C
      · exfalso
        have : ({r C,i,j} : Finset ι).card ≤ C.card := card_le_card (by
          intro k hk
          simp only [mem_insert,mem_singleton] at hk
          rcases hk with rfl | rfl | rfl
          · exact hr C hC
          · exact hiC
          · exact h3)
        rw [h2 C hC,card_insert_of_notMem (by
          simp only [mem_insert,mem_singleton,not_or]
          exact ⟨(hi C hC).symm,(hj C hC).symm⟩),card_pair hij] at this
        omega
      · exact F.orth C hC i hiC j h3
    · push Not at h1
      by_cases h3 : ∃ C ∈ A, j ∈ C
      · obtain ⟨C,hC,hjC⟩ := h3
        rw [real_inner_comm]
        exact F.orth C hC j hjC i (h1 C hC)
      · push Not at h3
        exact ho i j hij h1 h3
  have hn := F.expand hO (v x) (v x)
  have hs : ∀ i, ⟪v x,b i⟫ * ⟪v x,b i⟫ = 1 := by
    intro i
    by_cases h1 : ∃ C ∈ A, i ∈ C
    · obtain ⟨C,hC,hiC⟩ := h1
      rcases F.sign hC (h2 C hC) hiC x with e | e <;> rw [e] <;> norm_num
    · push Not at h1
      rw [F.rest x i h1]; norm_num
  rw [F.norm,sum_congr rfl fun i _ => hs i,sum_const,F.kept hO,nsmul_eq_mul,mul_one] at hn
  obtain ⟨_,hg,_,_⟩ := F.repeated hx fun C hC hne => absurd (h2 C hC) hne
  set T := (A.filter fun C => ∃ i ∈ C, ⟪v x,b i⟫ ≠ 1 ∧ ⟪v x',b i⟫ = 1).card
  have h4 : ((d:ℤ) - 2*T)^2 = 8*T := by
    have : (((d:ℤ) - 2*T : ℤ) : ℝ)^2 = ((8*T : ℤ) : ℝ) := by
      push_cast
      have : (d:ℝ) - 2*T = 2 * g x := by linarith
      rw [this]; linarith
    exact_mod_cast this
  obtain ⟨k,rfl⟩ := hd
  push_cast at h4
  have h5 : Even (((2*(k:ℤ)+1) - 2*T)^2) := ⟨4*T,by rw [h4]; ring⟩
  have h6 : Odd (((2*(k:ℤ)+1) - 2*T)^2) := Odd.pow ⟨(k:ℤ) - T,by ring⟩
  exact (Int.not_even_iff_odd.mpr h6) h5

end Frame
#print axioms Frame.odd_absurd
end ContactProofs.PaperA
