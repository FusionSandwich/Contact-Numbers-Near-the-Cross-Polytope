/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import Mathlib

/-! # Signs on a component with few edges -/

open Classical Finset
namespace ContactProofs.PaperA

variable {ι : Type*} {C : Finset ι} {E : ι → ι → Prop} {η : ι → ℝ}

theorem star_aux (h0 : ∑ i ∈ C, η i = 0) (h3 : 3 ≤ C.card)
    (hE : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ¬ E i j → 0 < η i * η j)
    (hc : ∑ i ∈ C, (C.filter fun j => j ≠ i ∧ E i j).card ≤ 2 * (C.card - 1)) :
    let p := (C.filter fun i => 0 < η i).card
    let n := (C.filter fun i => η i < 0).card
    (C.filter fun i => η i = 0).card = 0 ∧ C.card = p + n ∧ (p = 1 ∨ n = 1) := by
  intro p n
  let P := C.filter fun i => 0 < η i
  let M := C.filter fun i => η i < 0
  let Z := C.filter fun i => η i = 0
  have hU : ∀ f : ι → ℕ, ∑ i ∈ C, f i = ∑ i ∈ P, f i + ∑ i ∈ M, f i + ∑ i ∈ Z, f i := by
    intro f
    simp only [P,M,Z,sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases lt_trichotomy (η i) 0 with h | h | h
    · simp [h,h.ne,h.le.not_gt]
    · simp [h]
    · simp [h,h.ne',h.le.not_gt]
  have hC : C.card = p + n + Z.card := by
    have := hU fun _ => 1
    simpa using this
  have hedge : ∀ i ∈ C, ∀ j ∈ C, j ≠ i → η i * η j ≤ 0 → E i j := fun i hi j hj hne h => by
    by_contra hh
    exact absurd (hE i hi j hj hne.symm hh) (not_lt.mpr h)
  have hdP : ∀ i ∈ P, n + Z.card ≤ (C.filter fun j => j ≠ i ∧ E i j).card := by
    intro i hi
    obtain ⟨hiC,hi⟩ := mem_filter.mp hi
    have hd : Disjoint M Z := disjoint_left.mpr fun j h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; linarith
    change M.card + Z.card ≤ _
    rw [← card_union_of_disjoint hd]
    refine card_le_card fun j hj => ?_
    have hj' : j ∈ C ∧ η j ≤ 0 := by
      rcases mem_union.mp hj with h | h
      · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩
      · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩
    have hne : j ≠ i := fun e => by have := hj'.2; rw [e] at this; linarith
    exact mem_filter.mpr ⟨hj'.1,hne,hedge i hiC j hj'.1 hne
      (mul_nonpos_of_nonneg_of_nonpos hi.le hj'.2)⟩
  have hdM : ∀ i ∈ M, p + Z.card ≤ (C.filter fun j => j ≠ i ∧ E i j).card := by
    intro i hi
    obtain ⟨hiC,hi⟩ := mem_filter.mp hi
    have hd : Disjoint P Z := disjoint_left.mpr fun j h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; linarith
    change P.card + Z.card ≤ _
    rw [← card_union_of_disjoint hd]
    refine card_le_card fun j hj => ?_
    have hj' : j ∈ C ∧ 0 ≤ η j := by
      rcases mem_union.mp hj with h | h
      · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩
      · exact ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.ge⟩
    have hne : j ≠ i := fun e => by have := hj'.2; rw [e] at this; linarith
    exact mem_filter.mpr ⟨hj'.1,hne,hedge i hiC j hj'.1 hne
      (mul_nonpos_of_nonpos_of_nonneg hi.le hj'.2)⟩
  have hdZ : ∀ i ∈ Z, C.card - 1 ≤ (C.filter fun j => j ≠ i ∧ E i j).card := by
    intro i hi
    obtain ⟨hiC,hi⟩ := mem_filter.mp hi
    rw [← card_erase_of_mem hiC]
    refine card_le_card fun j hj => ?_
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    exact mem_filter.mpr ⟨hj,hne,hedge i hiC j hj hne (by rw [hi,zero_mul])⟩
  have hs := hU fun i => (C.filter fun j => j ≠ i ∧ E i j).card
  have h1 := card_nsmul_le_sum P _ _ hdP
  have h2 := card_nsmul_le_sum M _ _ hdM
  have h4 := card_nsmul_le_sum Z _ _ hdZ
  simp only [smul_eq_mul] at h1 h2 h4
  change p * _ ≤ _ at h1
  change n * _ ≤ _ at h2
  rw [hs] at hc
  have hall : p = 0 ∨ n = 0 → False := by
    intro hpn
    have hz : ∀ i ∈ C, η i = 0 := by
      rcases hpn with h | h
      · have hle : ∀ i ∈ C, η i ≤ 0 := fun i hi => by
          by_contra hh
          exact notMem_empty i ((card_eq_zero.mp h) ▸ mem_filter.mpr ⟨hi,not_le.mp hh⟩)
        exact (sum_eq_zero_iff_of_nonpos hle).mp h0
      · have hle : ∀ i ∈ C, 0 ≤ η i := fun i hi => by
          by_contra hh
          exact notMem_empty i ((card_eq_zero.mp h) ▸ mem_filter.mpr ⟨hi,not_le.mp hh⟩)
        exact (sum_eq_zero_iff_of_nonneg hle).mp h0
    have hzz : Z = C := filter_eq_self.mpr hz
    rw [hzz] at h4
    have : 3 * (C.card - 1) ≤ C.card * (C.card - 1) := Nat.mul_le_mul_right _ h3
    omega
  have hp : 1 ≤ p := by by_contra h; exact hall (Or.inl (by omega))
  have hn : 1 ≤ n := by by_contra h; exact hall (Or.inr (by omega))
  obtain ⟨a,ha⟩ : ∃ a, p = 1 + a := ⟨p-1,by omega⟩
  obtain ⟨c,hc'⟩ : ∃ c, n = 1 + c := ⟨n-1,by omega⟩
  have hq : C.card - 1 = 1 + a + c + Z.card := by omega
  rw [hq] at h4 hc
  rw [ha,hc'] at h1 h2
  have hfin : 2 * (a * c) + Z.card * (1 + 2 * a + 2 * c + Z.card) ≤ 0 := by nlinarith
  have hz : Z.card = 0 := by
    by_contra h
    have : 0 < Z.card * (1 + 2 * a + 2 * c + Z.card) := by positivity
    omega
  refine ⟨hz,by omega,?_⟩
  have : a * c = 0 := by omega
  rcases Nat.mul_eq_zero.mp this with h | h
  · left; omega
  · right; omega

theorem star_one (h0 : ∑ i ∈ C, η i = 0) (h3 : 3 ≤ C.card)
    (hE : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ¬ E i j → 0 < η i * η j)
    (hc : ∑ i ∈ C, (C.filter fun j => j ≠ i ∧ E i j).card ≤ 2 * (C.card - 1))
    (h1 : (C.filter fun i => 0 < η i).card = 1) :
    ∃ r ∈ C, ∀ i ∈ C, ∀ j ∈ C, i ≠ r → j ≠ r → i ≠ j → ¬ E i j ∧ 0 < η i * η j := by
  obtain ⟨hz,hn,_⟩ := star_aux h0 h3 hE hc
  obtain ⟨r,hr⟩ := card_eq_one.mp h1
  have hrC : r ∈ C ∧ 0 < η r := by
    have : r ∈ C.filter fun i => 0 < η i := by rw [hr]; exact mem_singleton_self r
    exact mem_filter.mp this
  have hneg : ∀ i ∈ C, i ≠ r → η i < 0 := by
    intro i hi hne
    rcases lt_trichotomy (η i) 0 with h | h | h
    · exact h
    · exact absurd (mem_filter.mpr ⟨hi,h⟩) ((card_eq_zero.mp hz) ▸ notMem_empty i)
    · have : i ∈ C.filter fun i => 0 < η i := mem_filter.mpr ⟨hi,h⟩
      rw [hr] at this
      exact absurd (mem_singleton.mp this) hne
  refine ⟨r,hrC.1,fun i hi j hj hir hjr hij => ⟨fun he => ?_,
    mul_pos_of_neg_of_neg (hneg i hi hir) (hneg j hj hjr)⟩⟩
  have hrE : ∀ k ∈ C, k ≠ r → E r k ∧ E k r := by
    intro k hk hkr
    have hm : η r * η k ≤ 0 := (mul_neg_of_pos_of_neg hrC.2 (hneg k hk hkr)).le
    exact ⟨by by_contra h; exact absurd (hE r hrC.1 k hk hkr.symm h) (not_lt.mpr hm),
      by by_contra h; exact absurd (hE k hk r hrC.1 hkr h) (not_lt.mpr (by linarith))⟩
  have hd1 : C.card - 1 ≤ (C.filter fun j => j ≠ r ∧ E r j).card := by
    rw [← card_erase_of_mem hrC.1]
    exact card_le_card fun k hk => mem_filter.mpr
      ⟨mem_of_mem_erase hk,(mem_erase.mp hk).1,(hrE k (mem_of_mem_erase hk) (mem_erase.mp hk).1).1⟩
  have hd2 : ∀ k ∈ (C.erase r).erase i, 1 ≤ (C.filter fun j => j ≠ k ∧ E k j).card := by
    intro k hk
    have hk' := mem_of_mem_erase hk
    have hkr := (mem_erase.mp hk').1
    exact card_pos.mpr ⟨r,mem_filter.mpr ⟨hrC.1,hkr.symm,(hrE k (mem_of_mem_erase hk') hkr).2⟩⟩
  have hd3 : 2 ≤ (C.filter fun k => k ≠ i ∧ E i k).card := by
    rw [← card_pair hjr.symm]
    refine card_le_card fun k hk => ?_
    rcases mem_insert.mp hk with e | e
    · rw [e]; exact mem_filter.mpr ⟨hrC.1,hir.symm,(hrE i hi hir).2⟩
    · rw [mem_singleton.mp e]; exact mem_filter.mpr ⟨hj,hij.symm,he⟩
  have hiE : i ∈ C.erase r := mem_erase.mpr ⟨hir,hi⟩
  rw [← add_sum_erase C _ hrC.1,← add_sum_erase (C.erase r) _ hiE] at hc
  have h4 := card_nsmul_le_sum _ _ _ hd2
  rw [card_erase_of_mem hiE,card_erase_of_mem hrC.1,smul_eq_mul] at h4
  omega

/-- With only `|C|-1` edges and positive products on all nonadjacent pairs, all but one of the
points are pairwise nonadjacent and have the same sign. -/
theorem star (h0 : ∑ i ∈ C, η i = 0) (h3 : 3 ≤ C.card)
    (hE : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → ¬ E i j → 0 < η i * η j)
    (hc : ∑ i ∈ C, (C.filter fun j => j ≠ i ∧ E i j).card ≤ 2 * (C.card - 1)) :
    ∃ r ∈ C, ∀ i ∈ C, ∀ j ∈ C, i ≠ r → j ≠ r → i ≠ j → ¬ E i j ∧ 0 < η i * η j := by
  obtain ⟨_,_,h | h⟩ := star_aux h0 h3 hE hc
  · exact star_one h0 h3 hE hc h
  · obtain ⟨r,hr,hh⟩ := star_one (η := fun i => -η i) (by rw [sum_neg_distrib,h0,neg_zero]) h3
      (fun i hi j hj hne he => by rw [neg_mul_neg]; exact hE i hi j hj hne he) hc
      (by simpa only [Left.neg_pos_iff] using h)
    exact ⟨r,hr,fun i hi j hj h1 h2 h4 => by
      have := hh i hi j hj h1 h2 h4
      rwa [neg_mul_neg] at this⟩

#print axioms star
end ContactProofs.PaperA
