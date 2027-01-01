/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourRank

/-! # Dimension 14 at 32 points -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ}

namespace Table
/-- At level 14 and 61 edges there are 25 to 28 vertices, the maximum degree is five and the number of
vertices of that degree is bounded. -/
def shape (t : Tab) : Bool := all 42 fun j => all 4 fun i =>
  Nat.blt (56-j) 15 || Nat.blt 30 (56-j) || Nat.blt ((i+1)*(56-j)) (2*(j+5)) ||
    Nat.beq (t.W (i+3) (j+5) (56-j)) 0 ||
    (Nat.beq i 2 && ((Nat.beq j 28 && Nat.ble (t.W 5 33 28) 11) || (Nat.beq j 29 && Nat.ble (t.W 5 34 27) 16) ||
      (Nat.beq j 30 && Nat.ble (t.W 5 35 26) 21) || (Nat.beq j 31 && Nat.ble (t.W 5 36 25) 24)))
verified shape14 : shape t14
verified k14 : floor 14 30 61 t14
verified k15 : floor 15 31 67 t15
verified k16 : floor 16 31 72 t16

theorem shape_sound {n c M H : ℕ} (hs : State 14 n c M H) (hn : n ≤ 30) (he : n+c = 61) (hM : M ≤ 6) :
    M = 5 ∧ ((n = 28 ∧ H ≤ 10) ∨ (n = 27 ∧ H ≤ 15) ∨ (n = 26 ∧ H ≤ 20) ∨ (n = 25 ∧ H ≤ 23)) := by
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩ := hs.basic
  have hc : c ≤ Cx 14 := by have : Cx 14 = 49 := by decide
                            omega
  have h1 := (inv14 n c M H hs (by omega) hc).2 (by omega) c n le_rfl hc le_rfl (by omega)
  have h2 := (all_iff _ _).mp ((all_iff _ _).mp shape14 (c-5) (by omega)) (M-3) (by omega)
  have e1 : 56-(c-5) = n := by omega
  have e2 : c-5+5 = c := by omega
  have e3 : M-3+3 = M := by omega
  have e4 : M-3+1 = M-2 := by omega
  rw [e1,e2,e3,e4] at h2
  simp only [Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.ble_eq] at h2
  rcases h2 with (((h2 | h2) | h2) | h2) | ⟨h2,h3⟩
  · omega
  · omega
  · omega
  · omega
  · have hM5 : M = 5 := by omega
    subst hM5
    refine ⟨rfl,?_⟩
    rcases h3 with ((⟨h3,h4⟩ | ⟨h3,h4⟩) | ⟨h3,h4⟩) | ⟨h3,h4⟩
    · obtain ⟨rfl,rfl⟩ : c = 33 ∧ n = 28 := by omega
      left; exact ⟨rfl,by omega⟩
    · obtain ⟨rfl,rfl⟩ : c = 34 ∧ n = 27 := by omega
      right; left; exact ⟨rfl,by omega⟩
    · obtain ⟨rfl,rfl⟩ : c = 35 ∧ n = 26 := by omega
      right; right; left; exact ⟨rfl,by omega⟩
    · obtain ⟨rfl,rfl⟩ : c = 36 ∧ n = 25 := by omega
      right; right; right; exact ⟨rfl,by omega⟩
end Table

/-- The numbers for the rank test on a sphere: a row of degree at most four satisfies
`rowsq ≤ c + ρ rowR + o rowR^2`, a row of degree five has `ν` more. -/
def RowOK (p k : ℕ) (c ρ o : ℝ) : Prop := ∀ w s y t : ℝ, 0 ≤ s → 0 ≤ y → 0 ≤ t → w ≤ 1 → p*s^2 ≤ w →
  w+p*(p-1)*s^2 ≤ t^2 → y ≤ (k-p)*s → w+s*y ≤ c+ρ*(t+y)+o*(t+y)^2

theorem RowOK.row (h : Level r T) {p k : ℕ} {c ρ o : ℝ} (hk : RowOK p k c ρ o) (hp : 1 ≤ p) (hpk : p ≤ k)
    {i : ι} (ht : Top T p i) (hd : deg T i ≤ k) : rowsq T i ≤ c+ρ*rowR T i+o*rowR T i^2 := by
  obtain ⟨w,s,y,t,h1,h2,h3,h4,h5,_,h7,_,h9,h10,h11⟩ := row_shape (fun j => -T i j) (nb T i)
    (row_nonneg h i) hp (by rwa [← deg_eq]) hpk fun B hB hc => by simpa using ht B hB hc
  have e : rowsq T i = ∑ j ∈ nb T i, (-T i j) ^ 2 := by
    rw [rowsq_eq]; exact sum_congr rfl fun _ _ => by ring
  rw [e,rowR,h10]
  exact h11.trans (hk w s y t h1 h2 h3 h4 h5 h7 h9)

theorem ok43 {c ρ o : ℝ} (hρ : 0 ≤ ρ) (ho : 0 ≤ o) (hs : ρ+7*o ≤ 1)
    (h : ∀ s y u : ℝ, 0 ≤ s → s ≤ 0.57736 → 0 ≤ y → y ≤ 1*s → 1 ≤ u → u ≤ 1.7323 → u^2 = 1+6*s^2 →
      1+s*y ≤ c+ρ*(u+y)+o*(u+y)^2) : RowOK 3 4 c ρ o := by
  intro w s y t h1 h2 h3 h4 h5 h7 h9
  norm_num at h5 h7 h9
  have hs1 : s ≤ 0.57736 := by nlinarith
  refine row_reduce (q := 6) (by norm_num) h2 (by linarith) h3 h4 h7 hρ ho hs fun u hu hu2 => ?_
  exact h s y u h1 hs1 h2 (by linarith) hu (by nlinarith) hu2

theorem ok52 {c ρ o : ℝ} (hρ : 0 ≤ ρ) (ho : 0 ≤ o) (hs : ρ+7*o ≤ 1)
    (h : ∀ s y u : ℝ, 0 ≤ s → s ≤ 0.70711 → 0 ≤ y → y ≤ 3*s → 1 ≤ u → u ≤ 1.4144 → u^2 = 1+2*s^2 →
      1+s*y ≤ c+ρ*(u+y)+o*(u+y)^2) : RowOK 2 5 c ρ o := by
  intro w s y t h1 h2 h3 h4 h5 h7 h9
  norm_num at h5 h7 h9
  have hs1 : s ≤ 0.70711 := by nlinarith
  refine row_reduce (q := 2) (by norm_num) h2 (by linarith) h3 h4 h7 hρ ho hs fun u hu hu2 => ?_
  exact h s y u h1 hs1 h2 h9 hu (by nlinarith) hu2

theorem a28 : RowOK 3 4 0.905 0.1041 0.03595 := ok43 (by norm_num) (by norm_num) (by norm_num)
  fun s y u h1 h2 h3 h4 h5 h6 h7 => row_piece (R := 2) h3 h4 h7 h5 h6 (by norm_num) h1 h2 (by norm_num)
    (by norm_num) (by norm_num) (fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
    fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
theorem b28 : RowOK 2 5 1.6855 0.1041 0.03595 := ok52 (by norm_num) (by norm_num) (by norm_num)
  fun s y u h1 h2 h3 h4 h5 h6 h7 => row_piece (R := 3.3) h3 h4 h7 h5 h6 (by norm_num) h1 h2 (by norm_num)
    (by norm_num) (by norm_num) (fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
    fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
theorem a27 : RowOK 3 4 0.8395 0.1389 0.0334 := ok43 (by norm_num) (by norm_num) (by norm_num)
  fun s y u h1 h2 h3 h4 h5 h6 h7 => by
    rcases le_total s 0.4 with h8 | h8
    · exact row_piece (R := 0.9) h3 h4 h7 h5 h6 (by norm_num) h1 h8 (by norm_num)
        (by norm_num) (by norm_num) (fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
        fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
    · exact row_piece (R := 1.95) (a := 1.4) h3 h4 h7 (by nlinarith) h6 (by norm_num) h8 h2 (by norm_num)
        (by norm_num) (by norm_num) (fun x hx => by
          nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)])
        fun x hx => by nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
theorem b27 : RowOK 2 5 1.5955 0.1389 0.0334 := ok52 (by norm_num) (by norm_num) (by norm_num)
  fun s y u h1 h2 h3 h4 h5 h6 h7 => row_piece (R := 3.2) h3 h4 h7 h5 h6 (by norm_num) h1 h2 (by norm_num)
    (by norm_num) (by norm_num) (fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
    fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
theorem a26 : RowOK 3 4 0.796 0.195 0.0269 := ok43 (by norm_num) (by norm_num) (by norm_num)
  fun s y u h1 h2 h3 h4 h5 h6 h7 => row_piece (R := 0.9) h3 h4 h7 h5 h6 (by norm_num) h1 h2 (by norm_num)
    (by norm_num) (by norm_num) (fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
    fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
theorem b26 : RowOK 2 5 1.498 0.195 0.0269 := ok52 (by norm_num) (by norm_num) (by norm_num)
  fun s y u h1 h2 h3 h4 h5 h6 h7 => row_piece (R := 2.65) h3 h4 h7 h5 h6 (by norm_num) h1 h2 (by norm_num)
    (by norm_num) (by norm_num) (fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
    fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
theorem a25 : RowOK 3 4 0.7 0.4 0 := ok43 (by norm_num) (by norm_num) (by norm_num)
  fun s y u h1 h2 h3 h4 h5 h6 h7 => row_piece (R := 0.9) h3 h4 h7 h5 h6 (by norm_num) h1 h2 (by norm_num)
    (by norm_num) (by norm_num) (fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
    fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
theorem b25 : RowOK 2 5 1.2 0.4 0 := ok52 (by norm_num) (by norm_num) (by norm_num)
  fun s y u h1 h2 h3 h4 h5 h6 h7 => row_piece (R := 0.9) h3 h4 h7 h5 h6 (by norm_num) h1 h2 (by norm_num)
    (by norm_num) (by norm_num) (fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)])
    fun x hx => by nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]

/-- The sum of the rows. -/
theorem rows_sum (h : Level r T) {c c' ρ o : ℝ} (ha : RowOK 3 4 c ρ o) (hb : RowOK 2 5 c' ρ o)
    (h3 : ∀ i, deg T i ≤ 4 → Top T 3 i) (h2 : ∀ i, Top T 2 i) (hd : ∀ i, deg T i ≤ 5) {n k : ℕ}
    (hn : Fintype.card ι = n) (hk : (univ.filter fun i => deg T i = 5).card ≤ k) (hc : c ≤ c') :
    ∑ i, rowsq T i ≤ n*c+k*(c'-c)+ρ*∑ i, rowR T i+o*∑ i, rowR T i^2 := by
  have key (i : ι) : rowsq T i ≤ c+(c'-c)*(if deg T i = 5 then 1 else 0)+ρ*rowR T i+o*rowR T i^2 := by
    split
    · have := hb.row h (by norm_num) (by norm_num) (h2 i) (hd i); linarith
    · rename_i h5
      have := hd i
      have h4 : deg T i ≤ 4 := by omega
      have := ha.row h (by norm_num) (by norm_num) (h3 i h4) h4; linarith
  refine (sum_le_sum fun i _ => key i).trans ?_
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,sum_boole,
    sum_const,card_univ,hn,nsmul_eq_mul]
  have : ((univ.filter fun i => deg T i = 5).card:ℝ) ≤ k := by exact_mod_cast hk
  nlinarith [mul_le_mul_of_nonneg_right this (sub_nonneg.mpr hc)]

/-- No configuration on a sphere has the numbers in the table. -/
theorem sphere_absurd (h : Level 14 T) {x : ι → E 14} (hx : ∀ i j, T i j = 1 - dist (x i) (x j) ^ 2)
    (hd : ∀ i, deg T i ≤ 5) (Z : Finset (E 14)) {n k : ℕ} (hn : Fintype.card ι = n)
    (hz : Z.card + n = 30) (hk : (univ.filter fun i => deg T i = 5).card ≤ k)
    (hs : (n = 28 ∧ k = 10) ∨ (n = 27 ∧ k = 15) ∨ (n = 26 ∧ k = 20) ∨ (n = 25 ∧ k = 23))
    (hZ : ∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → dist a b = 1) (hY : ∀ i, ∀ a ∈ Z, dist (x i) a = 1) : False := by
  have h1 : ∀ i, T i i = 1 := fun i => by rw [hx]; simp
  have h3 : ∀ i, deg T i ≤ 4 → Top T 3 i := fun i hi =>
    top_five h h1 hd (a := 4) (by norm_num) (by norm_num) i hi
  have h2 : ∀ i, Top T 2 i := fun i => top_five h h1 hd (a := 5) (by norm_num) (by norm_num) i (hd i)
  have hS0 : 0 ≤ ∑ i, rowR T i := sum_nonneg fun i _ => sum_nonneg (row_nonneg h i)
  have hS2 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := rowR T)
  rw [card_univ,hn] at hS2
  rcases hs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have a1 := rows_sum h a28 b28 h3 h2 hd hn hk (by norm_num)
    have a2 := sphere_test hx Z (n := 28) (z := 2) (f := 13) hn (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hZ hY 0.55 _ _ _ _ _ rfl rfl rfl rfl rfl
    generalize ∑ i, rowR T i = S at *
    generalize ∑ i, rowR T i^2 = S2 at *
    generalize ∑ i, rowsq T i = H at *
    norm_num at a1 a2 hS2
    nlinarith [sq_nonneg S]
  · have a1 := rows_sum h a27 b27 h3 h2 hd hn hk (by norm_num)
    have a2 := sphere_test hx Z (n := 27) (z := 3) (f := 12) hn (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hZ hY 0.4 _ _ _ _ _ rfl rfl rfl rfl rfl
    generalize ∑ i, rowR T i = S at *
    generalize ∑ i, rowR T i^2 = S2 at *
    generalize ∑ i, rowsq T i = H at *
    norm_num at a1 a2 hS2
    nlinarith [sq_nonneg (S-5)]
  · have a1 := rows_sum h a26 b26 h3 h2 hd hn hk (by norm_num)
    have a2 := sphere_test hx Z (n := 26) (z := 4) (f := 11) hn (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hZ hY 0.25 _ _ _ _ _ rfl rfl rfl rfl rfl
    generalize ∑ i, rowR T i = S at *
    generalize ∑ i, rowR T i^2 = S2 at *
    generalize ∑ i, rowsq T i = H at *
    norm_num at a1 a2 hS2
    nlinarith [sq_nonneg S]
  · have a1 := rows_sum h a25 b25 h3 h2 hd hn hk (by norm_num)
    have a2 := sphere_test hx Z (n := 25) (z := 5) (f := 10) hn (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hZ hY 0 _ _ _ _ _ rfl rfl rfl rfl rfl
    generalize ∑ i, rowR T i = S at *
    generalize ∑ i, rowR T i^2 = S2 at *
    generalize ∑ i, rowsq T i = H at *
    norm_num at a1 a2 hS2
    nlinarith [sq_nonneg S]

end ContactProofs.PaperA
