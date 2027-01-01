/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelFive

/-! # Lower bounds for the number of edges

The recursion from level five to level ten, and the linear potential above it. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ}

private theorem tight_six {n : ℕ} {x : ℤ} (h : Tight 6 n x) : ∃ c : ℤ, x = 2*c ∧
    7 ≤ c ∧ (c ≤ 7 → 14 ≤ n) ∧ (c ≤ 8 → 8 ≤ n) := by
  obtain ⟨m,y,D,ht,hm,hy,hD,_,hn⟩ := h.step (by norm_num)
  obtain ⟨h1,h2,c,hc⟩ := h.basic
  have h5 := tight_five ht
  obtain ⟨h6,_,c',rfl⟩ := ht.basic
  refine ⟨c,by omega,?_⟩
  have hcases : D = 3 ∨ D = 4 ∨ D = 5 ∨ D = 6 ∨ D = 7 ∨ 8 ≤ D := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | hD8
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · clear hn; omega

private theorem tight_seven {n : ℕ} {x : ℤ} (h : Tight 7 n x) : ∃ c : ℤ, x = 2*c ∧
    9 ≤ c ∧ (c ≤ 9 → 18 ≤ n) ∧ (c ≤ 10 → 15 ≤ n) ∧ (c ≤ 11 → 11 ≤ n) ∧ (c ≤ 13 → 9 ≤ n) := by
  obtain ⟨m,y,D,ht,hm,hy,hD,_,hn⟩ := h.step (by norm_num)
  obtain ⟨h1,h2,c,hc⟩ := h.basic
  obtain ⟨c',rfl,h5⟩ := tight_six ht
  have h6 := ht.basic.1
  refine ⟨c,by omega,?_⟩
  have hcases : D = 3 ∨ D = 4 ∨ D = 5 ∨ D = 6 ∨ D = 7 ∨ 8 ≤ D := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | hD8
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · clear hn; omega

private theorem tight_eight {n : ℕ} {x : ℤ} (h : Tight 8 n x) : ∃ c : ℤ, x = 2*c ∧
    11 ≤ c ∧ (c ≤ 11 → 22 ≤ n) ∧ (c ≤ 12 → 19 ≤ n) ∧ (c ≤ 13 → 16 ≤ n) ∧ (c ≤ 14 → 14 ≤ n) ∧ (c ≤ 15 → 12 ≤ n) ∧ (c ≤ 16 → 11 ≤ n) ∧ (c ≤ 19 → 10 ≤ n) := by
  obtain ⟨m,y,D,ht,hm,hy,hD,_,hn⟩ := h.step (by norm_num)
  obtain ⟨h1,h2,c,hc⟩ := h.basic
  obtain ⟨c',rfl,h5⟩ := tight_seven ht
  have h6 := ht.basic.1
  refine ⟨c,by omega,?_⟩
  have hcases : D = 3 ∨ D = 4 ∨ D = 5 ∨ D = 6 ∨ D = 7 ∨ 8 ≤ D := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | hD8
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · clear hn; omega

private theorem tight_nine {n : ℕ} {x : ℤ} (h : Tight 9 n x) : ∃ c : ℤ, x = 2*c ∧
    13 ≤ c ∧ (c ≤ 13 → 26 ≤ n) ∧ (c ≤ 14 → 23 ≤ n) ∧ (c ≤ 15 → 20 ≤ n) ∧ (c ≤ 17 → 17 ≤ n) ∧ (c ≤ 18 → 15 ≤ n) ∧ (c ≤ 20 → 13 ≤ n) ∧ (c ≤ 21 → 12 ≤ n) ∧ (c ≤ 26 → 11 ≤ n) := by
  obtain ⟨m,y,D,ht,hm,hy,hD,_,hn⟩ := h.step (by norm_num)
  obtain ⟨h1,h2,c,hc⟩ := h.basic
  obtain ⟨c',rfl,h5⟩ := tight_eight ht
  have h6 := ht.basic.1
  refine ⟨c,by omega,?_⟩
  have hcases : D = 3 ∨ D = 4 ∨ D = 5 ∨ D = 6 ∨ D = 7 ∨ 8 ≤ D := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | hD8
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · clear hn; omega

private theorem tight_ten {n : ℕ} {x : ℤ} (h : Tight 10 n x) : ∃ c : ℤ, x = 2*c ∧
    15 ≤ c ∧ (c ≤ 15 → 30 ≤ n) ∧ (c ≤ 16 → 27 ≤ n) ∧ (c ≤ 17 → 24 ≤ n) ∧ (c ≤ 18 → 21 ≤ n) ∧ (c ≤ 19 → 19 ≤ n) ∧ (c ≤ 21 → 18 ≤ n) ∧ (c ≤ 23 → 16 ≤ n) ∧ (c ≤ 25 → 14 ≤ n) ∧ (c ≤ 27 → 13 ≤ n) ∧ (c ≤ 28 → 12 ≤ n) := by
  obtain ⟨m,y,D,ht,hm,hy,hD,_,hn⟩ := h.step (by norm_num)
  obtain ⟨h1,h2,c,hc⟩ := h.basic
  obtain ⟨c',rfl,h5⟩ := tight_nine ht
  have h6 := ht.basic.1
  refine ⟨c,by omega,?_⟩
  have hcases : D = 3 ∨ D = 4 ∨ D = 5 ∨ D = 6 ∨ D = 7 ∨ 8 ≤ D := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | hD8
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · push_cast at hn hy; omega
  · clear hn; omega

/-- The potential: it grows by at least ten in each step. -/
theorem tight_potential (k : ℕ) : ∀ (n : ℕ) (x : ℤ), Tight (10+k) n x → ∃ c : ℤ, x = 2*c ∧
    75+10*(k:ℤ) ≤ 5*c ∧ 75+10*(k:ℤ) ≤ 3*c+n ∧ 75+10*(k:ℤ) ≤ 2*c+2*n := by
  induction k with
  | zero =>
    intro n x h
    obtain ⟨c,rfl,h1⟩ := tight_ten h
    refine ⟨c,rfl,?_⟩
    have := h.basic.1
    push_cast
    omega
  | succ k ih =>
    intro n x h
    obtain ⟨m,y,D,ht,hm,hy,hD,_,hn⟩ := h.step (by omega)
    obtain ⟨h1,h2,c,hc⟩ := h.basic
    have ht' : Tight (10+k) m y := by
      have e : 10+(k+1)-1 = 10+k := by omega
      rwa [e] at ht
    obtain ⟨c',rfl,a1,a2,a3⟩ := ih m y ht'
    have h3 := ht'.basic.2.1
    refine ⟨c,by omega,?_⟩
    push_cast
    have hcases : D = 3 ∨ D = 4 ∨ 5 ≤ D := by omega
    rcases hcases with rfl | rfl | hD5
    · push_cast at hn hy; omega
    · push_cast at hn hy; omega
    · clear hn; omega

/-- A reduced matrix at level `r ≥ 10` has at least `5r-12` edges. -/
theorem Level.edges {ι : Type} [Fintype ι] {T : Matrix ι ι ℝ} (h : Level r T) (hr : 10 ≤ r) :
    10*r ≤ (∑ i, deg T i) + 24 := by
  obtain ⟨C,hcl,h2,h3⟩ := h.component
  obtain ⟨m,x,ht,hm,hx⟩ := tighten (by omega) _ _ _ _ le_rfl h2 h3
  obtain ⟨k,rfl⟩ : ∃ k, r = 10+k := ⟨r-10,by omega⟩
  obtain ⟨c,rfl,_,_,h4⟩ := tight_potential k m x ht
  rw [exc_eq] at hx
  have h5 : (∑ i, deg (sub T C) i) ≤ ∑ i, deg T i := by
    have h6 (i : C) : deg (sub T C) i ≤ deg T i.val := by
      rw [deg_sub,deg_eq]; exact card_filter_le _ _
    refine (sum_le_sum fun i _ => h6 i).trans ?_
    rw [sum_coe_sort C (fun i => deg T i)]
    exact sum_le_sum_of_subset (subset_univ _)
  obtain ⟨e,he⟩ := deg_even h.symm
  have h7 : ((∑ i, deg (sub T C) i : ℕ) : ℤ) ≤ ((∑ i, deg T i : ℕ) : ℤ) := by exact_mod_cast h5
  have h8 : ((∑ i, deg T i : ℕ) : ℤ) = e + e := by exact_mod_cast he
  have h10 : 10*((10:ℤ)+k) ≤ ((∑ i, deg T i : ℕ) : ℤ) + 24 := by
    generalize ((∑ i, deg T i : ℕ) : ℤ) = s at *
    generalize ((∑ i, deg (sub T C) i : ℕ) : ℤ) = s' at *
    omega
  exact_mod_cast h10

/-- The degree sum after deleting a set. -/
theorem deg_compl (hs : ∀ i j, T i j = T j i) (A : Finset ι) :
    (∑ i, deg (sub T (univ \ A)) i) + 2*∑ i ∈ A, deg T i =
      (∑ i, deg T i) + ∑ i ∈ A, ((nb T i).filter fun j => j ∈ A).card := by
  have h1 : ∑ i, deg (sub T (univ \ A)) i =
      ∑ i ∈ univ \ A, ((nb T i).filter fun j => j ∉ A).card := by
    rw [← sum_coe_sort (univ \ A)]
    refine sum_congr rfl fun i _ => ?_
    rw [deg_sub]
    congr 1
    ext j
    simp
  have h2 (i : ι) : ((nb T i).filter fun j => j ∈ A).card +
      ((nb T i).filter fun j => j ∉ A).card = deg T i :=
    card_filter_add_card_filter_not (s := nb T i) (p := fun j => j ∈ A)
  have h3 : ∑ i ∈ univ \ A, ((nb T i).filter fun j => j ∈ A).card =
      ∑ i ∈ A, ((nb T i).filter fun j => j ∉ A).card := by
    have e1 (i : ι) : ((nb T i).filter fun j => j ∈ A).card =
        ∑ j ∈ A, if j ∈ nb T i then 1 else 0 := by
      rw [← card_filter]
      congr 1; ext j; simp only [mem_filter]; tauto
    have e2 (i : ι) : ((nb T i).filter fun j => j ∉ A).card =
        ∑ j ∈ univ \ A, if j ∈ nb T i then 1 else 0 := by
      rw [← card_filter]
      congr 1; ext j; simp only [mem_filter,mem_sdiff,mem_univ,true_and]; tauto
    rw [sum_congr rfl fun i _ => e1 i,sum_congr rfl fun i _ => e2 i,sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have : i ∈ nb T j ↔ j ∈ nb T i := by
      rw [mem_nb,mem_nb,hs i j]
      exact and_congr_left fun _ => ne_comm
    simp only [this]
  have h4 := sum_sdiff (f := fun i => deg T i) (subset_univ A)
  have h5 : ∑ i ∈ univ \ A, deg T i = ∑ i ∈ univ \ A, ((nb T i).filter fun j => j ∈ A).card +
      ∑ i ∈ univ \ A, ((nb T i).filter fun j => j ∉ A).card := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => (h2 i).symm
  have h6 : ∑ i ∈ A, deg T i = ∑ i ∈ A, ((nb T i).filter fun j => j ∈ A).card +
      ∑ i ∈ A, ((nb T i).filter fun j => j ∉ A).card := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => (h2 i).symm
  omega

/-- The number of edges meeting a set of `a` vertices, counted twice. -/
theorem Level.meets {ι : Type} [Fintype ι] {T : Matrix ι ι ℝ} (h : Level r T) (A : Finset ι)
    (ha : A.card + 10 ≤ r) :
    2*(∑ i ∈ A, deg T i) + 10*r ≤ (∑ i, deg T i) +
      (∑ i ∈ A, ((nb T i).filter fun j => j ∈ A).card) + 10*A.card + 24 := by
  have hc : (univ \ (univ \ A)).card = A.card := by
    rw [sdiff_sdiff_right_self,inf_eq_inter,univ_inter]
  have h1 := (h.delete (univ \ A) (by omega)).edges (by omega)
  have h2 := deg_compl h.symm A
  rw [hc] at h1
  omega

#print axioms Level.meets
end ContactProofs.PaperA
