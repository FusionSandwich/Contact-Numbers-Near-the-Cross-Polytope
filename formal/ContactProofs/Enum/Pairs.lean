/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Three2

/-! # Certificates from the two signs of an affine dependence

After the triangular step the signs `A,B` lie in a small set `U`. All ways to choose them are
listed, with the conditions of the support lemma. -/

open Finset
namespace ContactProofs.Enum
open Next Classical

variable {d n : ℕ}

local notation:36 a " ?& " b:35 => @Bool.rec (fun _ => Bool) false b a
local notation:31 a " ?| " b:30 => @Bool.rec (fun _ => Bool) b true a

/-- The number of labels with rows missing `A`. -/
def misses (n : ℕ) (R : ℕ → ℕ) (A : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun i ih => @Bool.rec (fun _ => ℕ) ih (Nat.succ ih)
    (Nat.beq (Nat.land (R i) A) 0)) n

/-- `A` and `B` cannot be the signs: not disjoint, a single label, an isolated label,
different exterior rows, or crossing with a pair having more than `d` common contacts. -/
def unfit (d n : ℕ) (R : ℕ → ℕ) (A B : ℕ) : Bool :=
  (Nat.beq (Nat.land A B) 0 ?& (
    (Nat.ble 2 (Fast.size A n) ?& Nat.ble 2 (Fast.size B n)) ?& (
    (Fast.every n fun v =>
      (Nat.beq (Nat.land (Nat.shiftRight A v) 1) 0 ?| Bool.not (Nat.beq (Nat.land (R v) A) (Nat.pow 2 v)))) ?& (
    (Fast.every n fun v =>
      (Nat.beq (Nat.land (Nat.shiftRight B v) 1) 0 ?| Bool.not (Nat.beq (Nat.land (R v) B) (Nat.pow 2 v)))) ?& (
    (Fast.every n fun v =>
      (Nat.beq (Nat.land (Nat.shiftRight (Nat.lor A B) v) 1) 1 ?|
        @Bool.rec (fun _ => Bool) (Bool.not (Nat.beq (Nat.land (R v) B) 0)) (Nat.beq (Nat.land (R v) B) 0)
          (Nat.beq (Nat.land (R v) A) 0))) ?&
    ((Fast.every n fun v =>
      (Nat.beq (Nat.land (Nat.shiftRight A v) 1) 0 ?| Nat.beq (Nat.land (R v) B) 0)) ?|
     ((Bool.not (Nat.beq (Fast.size A n) 2) ?| Nat.ble (misses n R A) d) ?&
      (Bool.not (Nat.beq (Fast.size B n) 2) ?| Nat.ble (misses n R B) d)))))))).not

/-- `a && b` as a term for the kernel. -/
def Fast.both (a b : Bool) : Bool := a ?& b

/-- All subsets of `U` below bit `m`, added to `A`. -/
def subs (U : ℕ) (f : ℕ → Bool) (m : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun A => f A) (fun i ih A =>
    ih A ?& (Nat.beq (Nat.land (Nat.shiftRight U i) 1) 0 ?| ih (Nat.lor A (Nat.pow 2 i)))) m

/-- Every fit pair inside `U` satisfies `g`. -/
def fits (d n : ℕ) (R : ℕ → ℕ) (U : ℕ) (g : ℕ → ℕ → Bool) : Bool :=
  subs U (fun A => subs U (fun B => unfit d n R A B ?| g A B) n 0) n 0

/-- The set `U` grows to `d+3` labels, or to `d+2` labels with no dominating part. -/
def reach (d n : ℕ) (R : ℕ → ℕ) (U code : ℕ) : Bool :=
  Nat.ble (Fast.size U n) (Nat.add d 2) ?& @Nat.rec (fun _ => Bool)
    (Fast.grow n R (fun _ => true) (Nat.sub (Nat.add d 3) (Fast.size U n)) (Nat.shiftRight code 4) U)
    (fun t _ => Fast.grow n R (fun Y => Fast.cuts n R Y t
      (Nat.shiftRight code (Nat.add 4 (Nat.shiftLeft (Nat.sub (Nat.add d 2) (Fast.size U n)) 3))) Y)
        (Nat.sub (Nat.add d 2) (Fast.size U n)) (Nat.shiftRight code 4) U) (Nat.land code 15)

theorem subs_sound {U : ℕ} {f : ℕ → Bool} : ∀ m A, subs U f m A = true →
    ∀ W, (∀ u, W.testBit u = true → u < m ∧ U.testBit u = true) → f (A ||| W) = true
  | 0, A, h, W, hW => by
    have : W = 0 := Nat.eq_of_testBit_eq fun u => by
      rw [Nat.zero_testBit]; by_contra hc
      exact absurd (hW u (by simpa using hc)).1 (by omega)
    subst this; rw [Nat.or_zero]; exact h
  | m+1, A, h, W, hW => by
    change (subs U f m A ?& (Nat.beq (Nat.land (Nat.shiftRight U m) 1) 0 ?|
      subs U f m (Nat.lor A (Nat.pow 2 m)))) = true at h
    rw [Fast.and_eq, Fast.or_eq, Fast.not_tb, Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hm : W.testBit m = true
    · rw [(hW m hm).2, Bool.not_true, Bool.false_or] at h2
      let V := W % 2 ^ m
      have := subs_sound m _ h2 V fun u hu => by
        rw [Nat.testBit_mod_two_pow, Bool.and_eq_true, decide_eq_true_eq] at hu
        exact ⟨hu.1, (hW u hu.2).2⟩
      convert this using 2
      refine Nat.eq_of_testBit_eq fun u => ?_
      change (A ||| W).testBit u = ((A ||| 2 ^ m) ||| W % 2 ^ m).testBit u
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_two_pow,
        Bool.or_assoc]
      congr 1
      rcases lt_trichotomy u m with h | h | h
      · simp [h, h.ne']
      · subst h; simp [hm]
      · have : W.testBit u = false := by
          by_contra hc; have := (hW u (by simpa using hc)).1; omega
        simp [this, h.ne, not_lt.2 h.le]
    · refine subs_sound m _ h1 W fun u hu => ⟨?_, (hW u hu).2⟩
      have := (hW u hu).1
      rcases Nat.lt_succ_iff_lt_or_eq.1 this with h | h
      · exact h
      · subst h; exact absurd hu hm

/-- The mask of a set of labels. -/
def mask (P : Finset (Fin n)) : ℕ := Nat.ofBits fun i => decide (i ∈ P)

theorem mask_bit (P : Finset (Fin n)) (u : ℕ) :
    (mask P).testBit u = true ↔ ∃ h : u < n, (⟨u,h⟩ : Fin n) ∈ P := by
  by_cases h : u < n
  · rw [mask, Nat.testBit_ofBits_lt _ _ h]; simp [h]
  · rw [mask, Nat.testBit_ofBits_ge _ _ (not_lt.1 h)]; simp [h]

theorem mask_mem {P : Finset (Fin n)} {i : Fin n} : (mask P).testBit i = true ↔ i ∈ P := by
  rw [mask_bit]; exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.2, h⟩⟩

theorem bits_mask (P : Finset (Fin n)) : bits n (mask P) = P := by
  ext i; rw [mem_bits, mask_mem]

theorem land_zero {A B : ℕ} : Nat.beq (Nat.land A B) 0 = true ↔
    ∀ u, A.testBit u = true → B.testBit u = true → False := by
  constructor
  · intro h u ha hb
    have := congrArg (fun x => Nat.testBit x u) (Nat.eq_of_beq_eq_true h)
    change (A &&& B).testBit u = Nat.testBit 0 u at this
    rw [Nat.testBit_and, ha, hb, Nat.zero_testBit] at this
    simp at this
  · intro h
    have : A &&& B = 0 := Nat.eq_of_testBit_eq fun u => by
      rw [Nat.testBit_and, Nat.zero_testBit]
      by_contra hc
      have := Bool.and_eq_true_iff.1 (by simpa using hc : (A.testBit u && B.testBit u) = true)
      exact h u this.1 this.2
    change Nat.beq (A &&& B) 0 = true
    rw [this]; rfl

theorem misses_card (R : ℕ → ℕ) (A : ℕ) : ∀ m (hm : m ≤ n),
    misses m R A = ((univ : Finset (Fin n)).filter fun i : Fin n => i.val < m ∧ R i &&& A = 0).card
  | 0, _ => by simp [misses]
  | m+1, hm => by
    have ih := misses_card R A m (by omega)
    change @Bool.rec (fun _ => ℕ) (misses m R A) (Nat.succ (misses m R A))
      (Nat.beq (Nat.land (R m) A) 0) = _
    cases h : Nat.beq (Nat.land (R m) A) 0 with
    | false =>
      change misses m R A = _
      rw [ih]; congr 1; ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨lt_of_le_of_ne (by omega) fun e => ?_, h2⟩
        rw [e] at h2
        have : Nat.beq (Nat.land (R m) A) 0 = true := by
          change Nat.beq (R m &&& A) 0 = true; rw [h2]; rfl
        rw [this] at h; exact Bool.noConfusion h
    | true =>
      change misses m R A + 1 = _
      have h2 : R m &&& A = 0 := Nat.eq_of_beq_eq_true h
      rw [ih, ← card_insert_of_notMem (a := (⟨m, by omega⟩ : Fin n)) (by simp)]
      congr 1; ext i
      simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
      constructor
      · rintro (e | ⟨h1, h2⟩)
        · rw [e]; exact ⟨by omega, h2⟩
        · exact ⟨by omega, h2⟩
      · rintro ⟨h1, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
        · exact Or.inr ⟨h, h3⟩
        · exact Or.inl h

theorem size_bits (Y : ℕ) : Fast.size Y n = (bits n Y).card := by
  rw [Fast.size_eq, size_eq]
  refine (card_bij (fun (i : Fin n) _ => i.val) ?_ ?_ ?_).symm
  · intro i hi; exact mem_filter.2 ⟨mem_range.2 i.2, mem_bits.1 hi⟩
  · intro i _ j _ e; exact Fin.ext e
  · intro j hj
    obtain ⟨h1, h2⟩ := mem_filter.1 hj
    exact ⟨⟨j, mem_range.1 h1⟩, mem_bits.2 h2, rfl⟩

section
variable {R : ℕ → ℕ} {p : Fin n → E d}

/-- A pair of weight above one has at most `d` common contacts. -/
theorem no_heavy (hl : Layout p) (hs : Shows R p) {A : ℕ} {i j : Fin n}
    (hA : ∀ u, A.testBit u = true ↔ u = i ∨ u = j) (h : d < misses n R A) :
    paint p i j ≠ 3 := by
  intro h3
  have := hl.common univ i (mem_univ _) j (mem_univ _) h3
  refine absurd (h.trans_le ?_) (not_lt.2 this)
  rw [misses_card R A n le_rfl]
  refine card_le_card fun x hx => ?_
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  have key : ∀ k : Fin n, A.testBit k = true → Test.touch (paint p) k x := by
    intro k hk
    have hb : (R x).testBit k = false := by
      by_contra hc
      exact land_zero.1 (by change Nat.beq (R x &&& A) 0 = true; rw [hx.2]; rfl) k (by simpa using hc) hk
    have := (hit_bit hs x k).not.1 (by rw [hb]; simp)
    push Not at this
    refine ⟨this.1.symm, ?_⟩
    have h0 := this.2
    unfold paint at h0 ⊢; rwa [dist_comm]
  exact ⟨key i ((hA i).2 (Or.inl rfl)), key j ((hA j).2 (Or.inr rfl))⟩

theorem isolated (hs : Shows R p) {P : Finset (Fin n)} (h2 : 2 ≤ P.card)
    (hc : Test.connected (paint p) P) {v : Fin n} (hv : v ∈ P) :
    Nat.beq (Nat.land (R v) (mask P)) (Nat.pow 2 v) = false := by
  obtain ⟨x, hx, hxv, y, hy, hyv, he⟩ := hc {v} ⟨v, hv, by simp⟩ (fun h => by
    have := card_le_card h; simp at this; omega)
  simp only [mem_singleton] at hxv hyv
  subst hyv
  by_contra hcon
  have e := congrArg (fun z => Nat.testBit z x) (Nat.eq_of_beq_eq_true (by simpa using hcon))
  change (R y &&& mask P).testBit x = (2 ^ y.val).testBit x at e
  rw [Nat.testBit_and, mask_mem.2 hx, (hit_bit hs y x).2 (Or.inr (by
    unfold paint at he ⊢; rwa [dist_comm])), Nat.testBit_two_pow] at e
  exact hxv (Fin.ext (by simpa using e : y.val = x.val).symm)

theorem row_hits (hs : Shows R p) {P : Finset (Fin n)} {v : Fin n} (hv : v ∉ P) :
    Nat.beq (Nat.land (R v) (mask P)) 0 = true ↔ ¬ Test.hits (paint p) v P := by
  rw [land_zero]
  constructor
  · rintro h ⟨j, hj, he⟩
    exact h j ((hit_bit hs v j).2 (Or.inr he)) (mask_mem.2 hj)
  · intro h u h1 h2
    obtain ⟨hu, hm⟩ := (mask_bit P u).1 h2
    refine h ⟨⟨u,hu⟩, hm, ((hit_bit hs v ⟨u,hu⟩).1 h1).resolve_left fun e => hv (e ▸ hm)⟩

theorem heavy_ok (hl : Layout p) (hs : Shows R p) {P : Finset (Fin n)}
    (h : Test.heavySide (paint p) P) :
    (Bool.not (Nat.beq (Fast.size (mask P) n) 2) || Nat.ble (misses n R (mask P)) d) = true := by
  rw [size_bits, bits_mask]
  by_cases h2 : P.card = 2
  · obtain ⟨i, hi, j, hj, h3⟩ := h h2
    have hij : i ≠ j := by rintro rfl; norm_num [paint] at h3
    have hP : P = {i, j} := (eq_of_subset_of_card_le (by
      intro x hx; rcases mem_insert.1 hx with rfl | hx
      · exact hi
      · exact mem_singleton.1 hx ▸ hj) (by rw [h2, card_pair hij])).symm
    rw [Bool.or_eq_true]; right
    refine Nat.ble_eq_true_of_le (not_lt.1 fun hlt => no_heavy hl hs (i := i) (j := j) ?_ hlt h3)
    intro u; rw [mask_bit, hP]
    constructor
    · rintro ⟨hu, hm⟩
      rcases mem_insert.1 hm with e | e
      · left; exact congrArg Fin.val e
      · right; exact congrArg Fin.val (mem_singleton.1 e)
    · rintro (rfl | rfl)
      · exact ⟨i.2, by simp⟩
      · exact ⟨j.2, by simp⟩
  · rw [Bool.or_eq_true]; left
    rw [Bool.not_eq_true', ← Bool.not_eq_true]
    exact fun e => h2 (Nat.eq_of_beq_eq_true e)

/-- The signs found by the support lemma are not unfit. -/
theorem signs (hl : Layout p) (hs : Shows R p) {U code : ℕ}
    (h : reach d n R U code = true) :
    ∃ A B : Finset (Fin n), A ⊆ bits n U ∧ B ⊆ bits n U ∧ unfit d n R (mask A) (mask B) = false ∧
      ((∃ x ∈ A, Test.hits (paint p) x B) ∨
        Test.criticalSide (paint p) univ A ∧ Test.criticalSide (paint p) univ B) := by
  have hp : ∃ Y, Test.pair (paint p) univ (bits n Y) ∧
      ∀ W : Finset (Fin n), Even R W → W ⊆ bits n Y → W ⊆ bits n U := by
    unfold reach at h
    rw [Fast.and_eq, Bool.and_eq_true] at h
    obtain ⟨h0, h⟩ := h
    have h0 : (bits n U).card ≤ d + 2 := size_bits (n := n) U ▸ Nat.le_of_ble_eq_true h0
    cases ht : Nat.land code 15 with
    | zero =>
      rw [ht] at h
      change Fast.grow n R _ _ _ _ = true at h
      rw [Fast.grow_eq, size_bits] at h
      obtain ⟨Z, -, hc, hU⟩ := grow_sound _ _ _ h
      exact ⟨Z, (hl.supportAt univ _ (subset_univ _)).2 (by
        rw [hc]; change _ + (d + 3 - _) = _; omega), hU⟩
    | succ t =>
      rw [ht] at h
      change Fast.grow n R _ _ _ _ = true at h
      rw [Fast.grow_eq, size_bits] at h
      obtain ⟨Z, hZ, hc, hU⟩ := grow_sound _ _ _ h
      rw [Fast.cuts_eq] at hZ
      rcases (hl.supportAt univ _ (subset_univ (bits n Z))).1 (by
        rw [hc]; change _ + (d + 2 - _) = _; omega) with ⟨C, hC, h2, hcon, hdom⟩ | hp
      · obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < C.card)
        have := cuts_sound hs hC h2 hcon hdom t _ Z hZ v hv
        rw [mem_bits.1 (hC hv)] at this
        exact absurd this (by simp)
      · exact ⟨Z, hp, hU⟩
  obtain ⟨Y, hpair, hY⟩ := hp
  obtain ⟨A, B, hA, hB, hdis, a2, b2, cA, cB, hx, hopt⟩ := hpair
  have hW := hY (A ∪ B) (even_union hs a2 b2 cA cB hdis hx) (union_subset hA hB)
  refine ⟨A, B, subset_union_left.trans hW, subset_union_right.trans hW, ?_, ?_⟩
  · have e1 : Nat.beq (Nat.land (mask A) (mask B)) 0 = true := land_zero.2 fun u h1 h2 => by
      obtain ⟨hu, h1⟩ := (mask_bit A u).1 h1
      obtain ⟨_, h2⟩ := (mask_bit B u).1 h2
      exact disjoint_left.1 hdis h1 h2
    have e2 : Nat.ble 2 (Fast.size (mask A) n) = true := by
      rw [size_bits, bits_mask]; exact Nat.ble_eq_true_of_le a2
    have e3 : Nat.ble 2 (Fast.size (mask B) n) = true := by
      rw [size_bits, bits_mask]; exact Nat.ble_eq_true_of_le b2
    have lone : ∀ P : Finset (Fin n), 2 ≤ P.card → Test.connected (paint p) P →
        Fast.every n (fun v => (Nat.beq (Nat.land (Nat.shiftRight (mask P) v) 1) 0 ?|
          Bool.not (Nat.beq (Nat.land (R v) (mask P)) (Nat.pow 2 v)))) = true := by
      intro P h2 hc
      rw [Fast.every_eq]
      refine every_true fun v hv => ?_
      rw [Fast.or_eq, Fast.not_tb]
      by_cases hm : (⟨v,hv⟩ : Fin n) ∈ P
      · rw [isolated hs h2 hc hm]; simp
      · have : (mask P).testBit v = false := by
          rw [← Bool.not_eq_true, mask_bit]; rintro ⟨_, h⟩; exact hm h
        rw [this]; rfl
    have e6 : Fast.every n (fun v =>
        (Nat.beq (Nat.land (Nat.shiftRight (Nat.lor (mask A) (mask B)) v) 1) 1 ?|
        @Bool.rec (fun _ => Bool) (Bool.not (Nat.beq (Nat.land (R v) (mask B)) 0))
          (Nat.beq (Nat.land (R v) (mask B)) 0) (Nat.beq (Nat.land (R v) (mask A)) 0))) = true := by
      rw [Fast.every_eq]
      refine every_true fun v hv => ?_
      rw [Fast.or_eq]
      change (Fast.tb (mask A ||| mask B) v || _) = true
      rw [Fast.tb_eq, Nat.testBit_or]
      by_cases hmA : (⟨v,hv⟩ : Fin n) ∈ A
      · rw [mask_mem (i := ⟨v,hv⟩) |>.2 hmA]; rfl
      by_cases hmB : (⟨v,hv⟩ : Fin n) ∈ B
      · rw [mask_mem (i := ⟨v,hv⟩) |>.2 hmB]; simp
      rw [Bool.or_eq_true]; right
      have he := hx ⟨v,hv⟩ (mem_univ _) hmA hmB
      have hA' := row_hits hs hmA
      have hB' := row_hits hs hmB
      cases ea : Nat.beq (Nat.land (R v) (mask A)) 0 with
      | true => exact hB'.2 fun h => hA'.1 ea (he.2 h)
      | false =>
        change Bool.not _ = true
        rw [Bool.not_eq_true', ← Bool.not_eq_true]
        exact fun eb => hB'.1 eb (he.1 (by
          by_contra hc; have := hA'.2 hc; change Nat.beq (Nat.land (R v) (mask A)) 0 = true at this
          rw [ea] at this; exact Bool.noConfusion this))
    unfold unfit
    simp only [Fast.and_eq] at *
    rw [e1, e2, e3, lone A a2 cA, lone B b2 cB, e6]
    simp only [Bool.true_and, Bool.not_eq_false']
    rw [Fast.or_eq, Bool.or_eq_true]
    by_cases hc : ∃ x ∈ A, Test.hits (paint p) x B
    · right
      rw [if_pos hc] at hopt
      rw [Fast.or_eq, Fast.or_eq, heavy_ok hl hs hopt.1, heavy_ok hl hs hopt.2]; rfl
    · left
      rw [Fast.every_eq]
      refine every_true fun v hv => ?_
      rw [Fast.or_eq, Fast.not_tb]
      by_cases hm : (⟨v,hv⟩ : Fin n) ∈ A
      · rw [Bool.or_eq_true]; right
        exact (row_hits hs (disjoint_left.1 hdis hm)).2 fun h => hc ⟨_, hm, h⟩
      · have : (mask A).testBit v = false := by
          rw [← Bool.not_eq_true, mask_bit]; rintro ⟨_, h⟩; exact hm h
        rw [this]; rfl
  · by_cases hc : ∃ x ∈ A, Test.hits (paint p) x B
    · exact Or.inl hc
    · rw [if_neg hc] at hopt; exact Or.inr hopt

theorem fits_sound {U : ℕ} {g : ℕ → ℕ → Bool} (h : fits d n R U g = true)
    {A B : Finset (Fin n)} (hA : A ⊆ bits n U) (hB : B ⊆ bits n U)
    (hu : unfit d n R (mask A) (mask B) = false) : g (mask A) (mask B) = true := by
  have sub : ∀ P : Finset (Fin n), P ⊆ bits n U → ∀ u, (mask P).testBit u = true →
      u < n ∧ U.testBit u = true := fun P hP u hm => by
    obtain ⟨hu, hm⟩ := (mask_bit P u).1 hm
    exact ⟨hu, mem_bits.1 (hP hm)⟩
  have h1 := subs_sound n 0 h (mask A) (sub A hA)
  have h2 := subs_sound n 0 h1 (mask B) (sub B hB)
  rw [Nat.zero_or, Nat.zero_or, Fast.or_eq, hu, Bool.false_or] at h2
  exact h2

/-- No choice of signs. -/
theorem dead_none {U code : ℕ} (h : reach d n R U code = true)
    (hf : fits d n R U (fun _ _ => false) = true) : Dead d n R := by
  intro p hl hs
  obtain ⟨A, B, hA, hB, hu, -⟩ := signs hl hs h
  exact Bool.noConfusion (fits_sound hf hA hB hu)

/-- The signs can only be the pair `2 ^ a + 2 ^ b` and the rest of `U`, with no edge between. -/
def only (d n : ℕ) (R : ℕ → ℕ) (U code a b : ℕ) : Bool :=
  (fun P => (fun Q =>
    Nat.blt a n ?& (Nat.blt b n ?& (Bool.not (Nat.beq a b) ?&
    (Nat.beq (Nat.land (R a) Q) 0 ?& (Nat.beq (Nat.land (R b) Q) 0 ?&
    (reach d n R U code ?&
      fits d n R U fun A B => (Nat.beq A P ?& Nat.beq B Q) ?| (Nat.beq A Q ?& Nat.beq B P)))))))
    (Nat.xor U P)) (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b))

theorem only_sound (hl : Layout p) (hs : Shows R p) {U code a b : ℕ}
    (h : only d n R U code a b = true) : ∃ (ha : a < n) (hb : b < n) (Q : Finset (Fin n)),
      mask Q = U ^^^ (2 ^ a ||| 2 ^ b) ∧ paint p ⟨a,ha⟩ ⟨b,hb⟩ = 2 ∧
      (∀ i ∈ Q, Test.touch (paint p) ⟨a,ha⟩ i ∧ Test.touch (paint p) ⟨b,hb⟩ i) ∧
      Test.criticalSide (paint p) univ Q := by
  unfold only at h
  simp only [Fast.and_eq, Bool.and_eq_true] at h
  obtain ⟨ha, hb, hab, ea, eb, hr, hf⟩ := h
  have ha : a < n := Nat.le_of_ble_eq_true ha
  have hb : b < n := Nat.le_of_ble_eq_true hb
  have hab : a ≠ b := by rintro rfl; simp at hab
  refine ⟨ha, hb, ?_⟩
  obtain ⟨A, B, hA, hB, hu, ho⟩ := signs hl hs hr
  have := fits_sound hf hA hB hu
  simp only [Fast.and_eq, Fast.or_eq, Bool.or_eq_true, Bool.and_eq_true] at this
  have main : ∀ P Q : Finset (Fin n), mask P = 2 ^ a ||| 2 ^ b → mask Q = U ^^^ (2 ^ a ||| 2 ^ b) →
      ((∃ x ∈ P, Test.hits (paint p) x Q) ∨
        Test.criticalSide (paint p) univ P ∧ Test.criticalSide (paint p) univ Q) →
      mask Q = U ^^^ (2 ^ a ||| 2 ^ b) ∧ paint p ⟨a,ha⟩ ⟨b,hb⟩ = 2 ∧
      (∀ i ∈ Q, Test.touch (paint p) ⟨a,ha⟩ i ∧ Test.touch (paint p) ⟨b,hb⟩ i) ∧
      Test.criticalSide (paint p) univ Q := by
    intro P Q hP hQ ho
    have mP : ∀ i : Fin n, i ∈ P ↔ i = ⟨a,ha⟩ ∨ i = ⟨b,hb⟩ := by
      intro i
      rw [← mask_mem, hP, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow,
        Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, Fin.ext_iff, Fin.ext_iff]
      exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
    have ta : ∀ i ∈ Q, Test.touch (paint p) ⟨a,ha⟩ i := by
      intro i hi
      have := (hit_bit hs ⟨a,ha⟩ i).not.1 fun hc => land_zero.1 ea i hc (by
        change (U ^^^ (2 ^ a ||| 2 ^ b)).testBit i = true; rw [← hQ, mask_mem]; exact hi)
      push Not at this; exact this
    have tb : ∀ i ∈ Q, Test.touch (paint p) ⟨b,hb⟩ i := by
      intro i hi
      have := (hit_bit hs ⟨b,hb⟩ i).not.1 fun hc => land_zero.1 eb i hc (by
        change (U ^^^ (2 ^ a ||| 2 ^ b)).testBit i = true; rw [← hQ, mask_mem]; exact hi)
      push Not at this; exact this
    have hcrit := ho.resolve_left (by
      rintro ⟨x, hx, y, hy, he⟩
      rcases (mP x).1 hx with rfl | rfl
      · exact he (ta y hy).2
      · exact he (tb y hy).2)
    refine ⟨hQ, ?_, fun i hi => ⟨ta i hi, tb i hi⟩, hcrit.2⟩
    have hPe : P = {⟨a,ha⟩, ⟨b,hb⟩} := by ext i; rw [mP]; simp
    have hne : (⟨a,ha⟩ : Fin n) ≠ ⟨b,hb⟩ := fun e => hab (congrArg Fin.val e)
    exact (hcrit.1.1 _ ((mP _).2 (Or.inl rfl)) _ ((mP _).2 (Or.inr rfl)) hne).1 (by
      rw [hPe, card_pair hne])
  rcases this with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact ⟨B, main A B (Nat.eq_of_beq_eq_true e1) (Nat.eq_of_beq_eq_true e2) ho⟩
  · refine ⟨A, main B A (Nat.eq_of_beq_eq_true e2) (Nat.eq_of_beq_eq_true e1) ?_⟩
    rcases ho with ⟨x, hx, y, hy, he⟩ | ⟨h1, h2⟩
    · left; exact ⟨y, hy, x, hx, by unfold paint at he ⊢; rwa [dist_comm]⟩
    · right; exact ⟨h2, h1⟩

/-- Two pairs `a,b` and `x,a` of weight one, where the first is a sign with the critical set `Q`.
The only contact missing from `x` to `Q` then has weight above one. -/
def clash (d n : ℕ) (R : ℕ → ℕ) (U c V e a b x y : ℕ) : Bool :=
  (fun Q => only d n R U c a b ?& (only d n R V e x a ?&
    (Nat.blt y n ?& (Bool.not (Nat.beq x y) ?&
    (Bool.not (Nat.beq (Fast.size Q n) 2) ?& (Nat.beq (Nat.land (R x) (Nat.pow 2 b)) 0 ?&
    (Nat.beq (Nat.land (R x) Q) (Nat.pow 2 y) ?&
    (Nat.beq (Nat.land Q (Nat.pow 2 x)) 0 ?&
      Nat.blt d (misses n R (Nat.lor (Nat.pow 2 x) (Nat.pow 2 y)))))))))))
    (Nat.xor U (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)))

theorem dead_clash {U c V e a b x y : ℕ} (h : clash d n R U c V e a b x y = true) :
    Dead d n R := by
  intro p hl hs
  unfold clash at h
  simp only [Fast.and_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, hy, hxy, hQ2, hxb, hxQ, hxn, hm⟩ := h
  obtain ⟨ha, hb, Q, hQ, uab, tQ, cQ⟩ := only_sound hl hs h1
  obtain ⟨hx, _, _, _, uxa, _, _⟩ := only_sound hl hs h2
  have hy : y < n := Nat.le_of_ble_eq_true hy
  have hQ' : Nat.xor U (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) = mask Q := hQ.symm
  rw [hQ'] at hQ2 hxQ hxn
  have row : ∀ u, ((R x).testBit u && (mask Q).testBit u) = decide (y = u) := by
    intro u
    have := congrArg (fun z => Nat.testBit z u) (Nat.eq_of_beq_eq_true hxQ)
    change (R x &&& mask Q).testBit u = (2 ^ y).testBit u at this
    rwa [Nat.testBit_and, Nat.testBit_two_pow] at this
  have hxQ' : (⟨x,hx⟩ : Fin n) ∉ Q := fun hc =>
    land_zero.1 hxn x (mask_mem (i := ⟨x,hx⟩) |>.2 hc) (Nat.testBit_two_pow_self ..)
  have hyQ : (⟨y,hy⟩ : Fin n) ∈ Q := by
    have := row y; simp only [decide_true, Bool.and_eq_true] at this
    exact mask_mem (i := ⟨y,hy⟩) |>.1 this.2
  have hne : x ≠ y := by rintro rfl; simp at hxy
  have txb : Test.touch (paint p) ⟨x,hx⟩ ⟨b,hb⟩ := by
    have := (hit_bit hs ⟨x,hx⟩ ⟨b,hb⟩).not.1 fun hc =>
      land_zero.1 hxb b hc (Nat.testBit_two_pow_self ..)
    push Not at this; exact this
  have hit : paint p ⟨x,hx⟩ ⟨y,hy⟩ ≠ 0 := by
    have := row y; simp only [decide_true, Bool.and_eq_true] at this
    exact ((hit_bit hs ⟨x,hx⟩ ⟨y,hy⟩).1 this.1).resolve_left fun e => hne (congrArg Fin.val e)
  have h3 := ((cQ.2 ⟨x,hx⟩ (mem_univ _) hxQ'
    ⟨⟨a,ha⟩, mem_univ _, ⟨b,hb⟩, mem_univ _, uab, uxa, txb, tQ⟩ ⟨y,hy⟩ hyQ hit).1 (by
      intro j hj hjy
      by_contra hc
      have := row j
      rw [(hit_bit hs ⟨x,hx⟩ j).2 (Or.inr hc), mask_mem.2 hj] at this
      exact hjy (Fin.ext (by simpa using this : y = j.val).symm))).2 (by
        intro hc; rw [size_bits, bits_mask, hc] at hQ2; simp at hQ2)
  refine no_heavy hl hs ?_ (Nat.le_of_ble_eq_true hm) h3
  intro u
  change (2 ^ x ||| 2 ^ y).testBit u = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩

/-- A graph and its certificate. If `V` is zero, only `U` and `c` are used. -/
structure Kill where
  graph : ℕ
  U : ℕ
  c : ℕ
  V : ℕ
  e : ℕ
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ

def Kill.check (d n : ℕ) (k : Kill) : Bool :=
  @Bool.rec (fun _ => Bool)
    (clash d n (Fast.row k.graph) k.U k.c k.V k.e k.a k.b k.x k.y)
    (reach d n (Fast.row k.graph) k.U k.c ?&
      fits d n (Fast.row k.graph) k.U fun _ _ => false) (Nat.beq k.V 0)

def kills (d n : ℕ) (l : List Kill) : Bool :=
  @List.rec Kill (fun _ => Bool) true (fun k _ ih => Kill.check d n k ?& ih) l

theorem kills_sound {l : List Kill} (h : kills d n l = true) :
    ∀ G ∈ l.map Kill.graph, Dead d n (row G) := by
  induction l with
  | nil => simp
  | cons k l ih =>
    change (Kill.check d n k ?& kills d n l) = true at h
    rw [Fast.and_eq, Bool.and_eq_true] at h
    intro G hG
    rcases List.mem_cons.1 hG with rfl | hG
    · have e : Fast.row k.graph = row k.graph := funext fun i => Fast.row_eq _ i
      have h := h.1
      unfold Kill.check at h
      rw [e] at h
      cases h0 : Nat.beq k.V 0 with
      | true =>
        rw [h0] at h; rw [Fast.and_eq, Bool.and_eq_true] at h
        exact dead_none h.1 h.2
      | false => rw [h0] at h; exact dead_clash h
    · exact ih h.2 G hG

/-- Each entry of `M` is the next entry of `L` or the next graph with a certificate. -/
def parts (M : List ℕ) : List ℕ → List Kill → Bool :=
  @List.rec ℕ (fun _ => List ℕ → List Kill → Bool) (fun _ _ => true) (fun G _ ih L K =>
    @Bool.rec (fun _ => Bool)
      (@List.rec Kill (fun _ => Bool) false (fun k K _ => Nat.beq G k.graph ?& ih L K) K)
      (ih L.tail K) (Nat.beq G (L.headD 0) ?& Bool.not (Nat.beq G 0))) M

theorem parts_sound : ∀ (M L : List ℕ) (K : List Kill), parts M L K = true →
    ∀ G ∈ M, G ∈ L ∨ G ∈ K.map Kill.graph
  | [], _, _, _, _, h => absurd h (by simp)
  | H :: M, L, K, h, G, hG => by
    change @Bool.rec (fun _ => Bool)
      (@List.rec Kill (fun _ => Bool) false (fun k K _ => Nat.beq H k.graph ?& parts M L K) K)
      (parts M L.tail K) (Nat.beq H (L.headD 0) ?& Bool.not (Nat.beq H 0)) = true at h
    cases e : (Nat.beq H (L.headD 0) ?& Bool.not (Nat.beq H 0)) with
    | true =>
      rw [e] at h
      rw [Fast.and_eq, Bool.and_eq_true] at e
      have e1 := Nat.eq_of_beq_eq_true e.1
      cases L with
      | nil => rw [e1] at e; simp at e
      | cons a L =>
        rcases List.mem_cons.1 hG with rfl | hG
        · left; rw [e1]; simp
        · exact (parts_sound M L K h G hG).imp (List.mem_cons_of_mem _) id
    | false =>
      rw [e] at h
      cases K with
      | nil => exact Bool.noConfusion h
      | cons k K =>
        change (Nat.beq H k.graph ?& parts M L K) = true at h
        rw [Fast.and_eq, Bool.and_eq_true] at h
        rcases List.mem_cons.1 hG with rfl | hG
        · right; rw [Nat.eq_of_beq_eq_true h.1]; simp
        · exact (parts_sound M L K h.2 G hG).imp id (List.mem_cons_of_mem _)

/-- Remove the graphs with certificates from a list. -/
theorem Listed.kill {k c : ℕ} {M L : List ℕ} (h : Listed d n k c M) {l : List Kill}
    (hk : Fast.both (kills d n l) (parts M L l) = true) : Listed d n k c L := by
  rw [Fast.both, Fast.and_eq, Bool.and_eq_true] at hk
  exact h.shrink fun G hG => (parts_sound M L l hk.2 G hG).imp id (kills_sound hk.1 G)

end

end ContactProofs.Enum
