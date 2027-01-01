/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Transfer

/-! # A verified search over noncontact graphs

A graph on `0,…,n-1` is given by its closed rows: bit `j` of `R i` is set when `i = j` or
the pair does not touch. `Listed d n k c L` says that every set of `n` separated points with
`k` noncontacts, at most `c` at each point, has its graph in the list `L` up to labels.
Certificates are checked by the kernel. -/

open Finset Classical
namespace ContactProofs.Enum
open Next

variable {d n k c : ℕ}

def Shows (R : ℕ → ℕ) (p : Fin n → E d) : Prop :=
  ∀ i j : Fin n, (R i).testBit j = true ↔ i = j ∨ 1 < dist (p i) (p j)

/-- No separated set has this graph. -/
def Dead (d n : ℕ) (R : ℕ → ℕ) : Prop := ∀ p : Fin n → E d, Layout p → ¬ Shows R p

/-! ## Triangular certificates -/

/-- The set of labels in a mask. -/
def bits (n Y : ℕ) : Finset (Fin n) := univ.filter fun i => Y.testBit i = true

theorem mem_bits {Y : ℕ} {i : Fin n} : i ∈ bits n Y ↔ Y.testBit i = true := by simp [bits]

theorem bits_or {Y w : ℕ} (hw : w < n) : bits n (Y ||| 2 ^ w) = insert ⟨w,hw⟩ (bits n Y) := by
  ext i
  simp only [mem_bits, mem_insert, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, Fin.ext_iff]
  rw [or_comm, eq_comm]

/-- Add `w` to `Y` when row `v` contains `w` and misses `Y`. Digits of `code` are `v,w`. -/
def grow (n : ℕ) (R : ℕ → ℕ) (last : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, Y => last Y
  | s+1, code, Y =>
    Nat.blt (code % 16) n && (Nat.blt (code / 16 % 16) n &&
      (Nat.beq (Nat.land (R (code % 16)) Y) 0 && (Nat.testBit (R (code % 16)) (code / 16 % 16) &&
        grow n R last s (code / 256) (Y ||| 2 ^ (code / 16 % 16)))))

/-- `U` meets no closed row in exactly one label. -/
def Even (R : ℕ → ℕ) (U : Finset (Fin n)) : Prop :=
  ∀ v w : Fin n, w ∈ U → (R v).testBit w = true → ∃ u ∈ U, u ≠ w ∧ (R v).testBit u = true

theorem grow_sound {R : ℕ → ℕ} {last : ℕ → Bool} : ∀ s code Y, grow n R last s code Y = true →
    ∃ Z, last Z = true ∧ (bits n Z).card = (bits n Y).card + s ∧
      ∀ U : Finset (Fin n), Even R U → U ⊆ bits n Z → U ⊆ bits n Y
  | 0, _, Y, h => ⟨Y, h, rfl, fun _ _ h => h⟩
  | s+1, code, Y, h => by
    simp only [grow, Bool.and_eq_true] at h
    obtain ⟨hv, hw, h0, hb, hr⟩ := h
    replace hv : code % 16 < n := Nat.le_of_ble_eq_true hv
    replace hw : code / 16 % 16 < n := Nat.le_of_ble_eq_true hw
    replace h0 := Nat.eq_of_beq_eq_true h0
    generalize code % 16 = v at *
    generalize code / 16 % 16 = w at *
    have miss : ∀ u, (R v).testBit u = true → Y.testBit u = false := by
      intro u hu
      have := congrArg (fun x => Nat.testBit x u) h0
      simp only [Nat.zero_testBit] at this
      change (R v &&& Y).testBit u = false at this
      rw [Nat.testBit_and, hu] at this
      simpa using this
    obtain ⟨Z, hZ, hc, hU⟩ := grow_sound s _ _ hr
    refine ⟨Z, hZ, ?_, fun U he hs => ?_⟩
    · rw [hc, bits_or hw, card_insert_of_notMem]
      · omega
      · rw [mem_bits]; simp [miss w hb]
    · have h1 := hU U he hs
      rw [bits_or hw] at h1
      have hn : (⟨w,hw⟩ : Fin n) ∉ U := by
        intro hm
        obtain ⟨u, hu, hne, ht⟩ := he ⟨v,hv⟩ _ hm hb
        have := (mem_insert.1 (h1 hu)).resolve_left hne
        rw [mem_bits, miss _ ht] at this
        exact absurd this (by simp)
      intro u hu
      exact (mem_insert.1 (h1 hu)).resolve_left fun e => hn (e ▸ hu)

/-- Three starting labels, then `s` steps. -/
def start (n : ℕ) (R : ℕ → ℕ) (last : ℕ → Bool) (s code : ℕ) : Bool :=
  Nat.blt (code % 16) (code / 16 % 16) && (Nat.blt (code / 16 % 16) (code / 256 % 16) &&
    (Nat.blt (code / 256 % 16) n &&
      grow n R last s (code / 4096)
        (2 ^ (code % 16) ||| 2 ^ (code / 16 % 16) ||| 2 ^ (code / 256 % 16))))

theorem start_sound {R : ℕ → ℕ} {last : ℕ → Bool} {s code : ℕ}
    (h : start n R last s code = true) :
    ∃ Z, last Z = true ∧ (bits n Z).card = s + 3 ∧
      ∀ U : Finset (Fin n), Even R U → U ⊆ bits n Z → U.card ≤ 3 := by
  simp only [start, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h⟩ := h
  replace h1 := Nat.le_of_ble_eq_true h1
  replace h2 := Nat.le_of_ble_eq_true h2
  replace h3 := Nat.le_of_ble_eq_true h3
  generalize code % 16 = a at *
  generalize code / 16 % 16 = b at *
  generalize code / 256 % 16 = c at *
  have hc : (bits n (2 ^ a ||| 2 ^ b ||| 2 ^ c)).card = 3 := by
    have e : bits n (2 ^ a) = {⟨a, by omega⟩} := by
      ext i; simp [mem_bits, Nat.testBit_two_pow, Fin.ext_iff, eq_comm]
    rw [bits_or (by omega), bits_or (by omega), e, card_insert_of_notMem, card_pair]
    · simp [Fin.ext_iff]; omega
    · simp [Fin.ext_iff]; omega
  obtain ⟨Z, hZ, hcard, hU⟩ := grow_sound _ _ _ h
  exact ⟨Z, hZ, by omega, fun U he hs => hc ▸ card_le_card (hU U he hs)⟩

theorem hit_bit {R : ℕ → ℕ} {p : Fin n → E d} (hs : Shows R p) (i j : Fin n) :
    (R i).testBit j = true ↔ i = j ∨ paint p i j ≠ 0 := by rw [hs, painted]

theorem even_union {R : ℕ → ℕ} {p : Fin n → E d} (hs : Shows R p) {A B : Finset (Fin n)}
    (a2 : 2 ≤ A.card) (b2 : 2 ≤ B.card) (cA : Test.connected (paint p) A)
    (cB : Test.connected (paint p) B) (hd : Disjoint A B) (hx : ∀ x ∈ (univ : Finset (Fin n)), x ∉ A → x ∉ B →
      (Test.hits (paint p) x A ↔ Test.hits (paint p) x B)) : Even R (A ∪ B) := by
  have own : ∀ P : Finset (Fin n), 2 ≤ P.card → Test.connected (paint p) P → ∀ v ∈ P,
      ∃ u ∈ P, u ≠ v ∧ paint p v u ≠ 0 := by
    intro P h2 hc v hv
    obtain ⟨x, hx, hxv, y, hy, hyv, he⟩ := hc {v} ⟨v, hv, by simp⟩ (fun h => by
      have := card_le_card h; simp at this; omega)
    simp only [mem_singleton] at hxv hyv
    subst hyv
    refine ⟨x, hx, hxv, ?_⟩
    rw [painted] at he ⊢; rwa [dist_comm]
  intro v w hw hb
  have inner : ∀ P : Finset (Fin n), P ⊆ A ∪ B → 2 ≤ P.card → Test.connected (paint p) P →
      v ∈ P → ∃ u ∈ A ∪ B, u ≠ w ∧ (R v).testBit u = true := by
    intro P hP h2 hc hv
    obtain ⟨u, hu, hne, he⟩ := own P h2 hc v hv
    by_cases e : v = w
    · exact ⟨u, hP hu, e ▸ hne, (hit_bit hs v u).2 (Or.inr he)⟩
    · exact ⟨v, hP hv, e, (hit_bit hs v v).2 (Or.inl rfl)⟩
  by_cases vA : v ∈ A
  · exact inner A subset_union_left a2 cA vA
  by_cases vB : v ∈ B
  · exact inner B subset_union_right b2 cB vB
  have e := hx v (mem_univ _) vA vB
  have hvw : paint p v w ≠ 0 := by
    refine ((hit_bit hs v w).1 hb).resolve_left ?_
    rintro rfl; rcases mem_union.1 hw with h | h <;> contradiction
  rcases mem_union.1 hw with h | h
  · obtain ⟨u, hu, hh⟩ := e.1 ⟨w, h, hvw⟩
    exact ⟨u, mem_union_right _ hu, fun e => disjoint_left.1 hd h (e ▸ hu),
      (hit_bit hs v u).2 (Or.inr hh)⟩
  · obtain ⟨u, hu, hh⟩ := e.2 ⟨w, h, hvw⟩
    exact ⟨u, mem_union_left _ hu, fun e => disjoint_left.1 hd hu (e ▸ h),
      (hit_bit hs v u).2 (Or.inr hh)⟩

theorem pair_even {R : ℕ → ℕ} {p : Fin n → E d} (hl : Layout p) (hs : Shows R p)
    {Y : Finset (Fin n)} (h : Test.pair (paint p) univ Y) :
    ∃ U ⊆ Y, Even R U ∧ 4 ≤ U.card := by
  obtain ⟨A, B, hA, hB, hd, a2, b2, cA, cB, hx, -⟩ := h
  exact ⟨A ∪ B, union_subset hA hB, even_union hs a2 b2 cA cB hd hx, by
    rw [card_union_of_disjoint hd]; omega⟩

theorem dead_long {R : ℕ → ℕ} {code : ℕ} (h : start n R (fun _ => true) d code = true) :
    Dead d n R := by
  intro p hl hs
  obtain ⟨Z, -, hc, hU⟩ := start_sound h
  obtain ⟨U, hUZ, he, h4⟩ := pair_even hl hs ((hl.supportAt univ _ (subset_univ _)).2 hc)
  have := hU U he hUZ
  omega

/-! ## Sets of `d+2` labels -/

def every : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | m+1, f => f m && every m f

theorem every_sound {f : ℕ → Bool} : ∀ {m}, every m f = true → ∀ i < m, f i = true
  | m+1, h, i, hi => by
    simp only [every, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact every_sound h.2 i h'
    · exact h.1

theorem every_true {f : ℕ → Bool} : ∀ {m}, (∀ i < m, f i = true) → every m f = true
  | 0, _ => rfl
  | m+1, h => by
    rw [every, h m (by omega), every_true fun i hi => h i (by omega)]; rfl

/-- `Y` is covered by closed parts, each a single label or missed by a row outside `Y`. -/
def cuts (n : ℕ) (R : ℕ → ℕ) (Y : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, rest => Nat.beq rest 0
  | t+1, code, rest =>
    every n (fun v => !(Nat.testBit (code % 65536) v) ||
      Nat.beq (Nat.land (R v) Y ||| code % 65536) (code % 65536)) &&
    ((Nat.beq (code % 65536) (2 ^ (code / 65536 % 16)) ||
      (Nat.blt (code / 65536 % 16) n && (!(Nat.testBit Y (code / 65536 % 16)) &&
        Nat.beq (Nat.land (R (code / 65536 % 16)) (code % 65536)) 0))) &&
    cuts n R Y t (code / 1048576) (Nat.land rest (Nat.xor (2 ^ n - 1) (code % 65536))))

theorem cuts_sound {R : ℕ → ℕ} {p : Fin n → E d} (hs : Shows R p) {Y : ℕ}
    {C : Finset (Fin n)} (hC : C ⊆ bits n Y) (h2 : 2 ≤ C.card)
    (hc : Test.connected (paint p) C) (hd : ∀ x ∈ (univ : Finset (Fin n)), x ∉ bits n Y →
      Test.hits (paint p) x C) : ∀ t code rest, cuts n R Y t code rest = true →
      ∀ v ∈ C, rest.testBit v = false
  | 0, _, rest, h, v, _ => by
    rw [Nat.eq_of_beq_eq_true h]; simp
  | t+1, code, rest, h, v, hv => by
    simp only [cuts, Bool.and_eq_true] at h
    obtain ⟨h1, h3, h4⟩ := h
    generalize code % 65536 = K at *
    generalize code / 65536 % 16 = x at *
    have ih := cuts_sound hs hC h2 hc hd t _ _ h4 v hv
    change (rest &&& ((2 ^ n - 1) ^^^ K)).testBit v = false at ih
    rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at ih
    simp only [v.2, decide_true, Bool.true_xor, Bool.and_eq_false_iff, Bool.not_eq_false'] at ih
    refine ih.resolve_right fun hK => ?_
    have closed : ∀ a b : Fin n, a ∈ C → b ∈ C → K.testBit a = true → paint p b a ≠ 0 →
        K.testBit b = true := by
      intro a b _ hb ha he
      have := every_sound h1 a a.2
      simp only [ha, Bool.not_true, Bool.false_or] at this
      have := congrArg (fun z => Nat.testBit z b) (Nat.eq_of_beq_eq_true this)
      change ((R a &&& Y) ||| K).testBit b = K.testBit b at this
      rw [Nat.testBit_or, Nat.testBit_and, (hit_bit hs a b).2 (Or.inr (by
        rw [painted] at he ⊢; rwa [dist_comm])), mem_bits.1 (hC hb)] at this
      simpa using this.symm
    have sub : ∀ b ∈ C, K.testBit b = true := by
      by_contra hcon
      push Not at hcon
      obtain ⟨b, hb, hbK⟩ := hcon
      obtain ⟨x, hx, hxT, y, hy, hyT, he⟩ := hc (bits n K) ⟨v, hv, mem_bits.2 hK⟩
        fun h => hbK (mem_bits.1 (h hb))
      exact hxT (mem_bits.2 (closed y x hy hx (mem_bits.1 hyT) he))
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h3
    rcases h3 with h3 | ⟨hx, hxY, hm⟩
    · have e := Nat.eq_of_beq_eq_true h3
      have : C.card ≤ 1 := card_le_one.2 fun a ha b hb => by
        have h1 := sub a ha; have h2 := sub b hb
        rw [e, Nat.testBit_two_pow] at h1 h2
        exact Fin.ext (by simp at h1 h2; omega)
      omega
    · have hx' : x < n := Nat.le_of_ble_eq_true hx
      obtain ⟨u, hu, he⟩ := hd ⟨x,hx'⟩ (mem_univ _) (by rw [mem_bits]; simpa using hxY)
      have := congrArg (fun z => Nat.testBit z u) (Nat.eq_of_beq_eq_true hm)
      change (R x &&& K).testBit u = Nat.testBit 0 u at this
      rw [Nat.testBit_and, (hit_bit hs ⟨x,hx'⟩ u).2 (Or.inr he), sub u hu] at this
      simp at this

theorem dead_short {R : ℕ → ℕ} {code t cut : ℕ} (hd : 1 ≤ d)
    (h : start n R (fun Y => cuts n R Y t cut Y) (d-1) code = true) : Dead d n R := by
  intro p hl hs
  obtain ⟨Z, hZ, hc, hU⟩ := start_sound h
  rcases (hl.supportAt univ _ (subset_univ (bits n Z))).1 (by omega) with ⟨C, hC, h2, hcon, hdom⟩ | hp
  · obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < C.card)
    have := cuts_sound hs hC h2 hcon hdom t cut Z hZ v hv
    rw [mem_bits.1 (hC hv)] at this
    exact absurd this (by simp)
  · obtain ⟨U, hUZ, he, h4⟩ := pair_even hl hs hp
    have := hU U he hUZ
    omega

/-- Two kinds of certificates, by the lowest digit. -/
def refute (d n : ℕ) (R : ℕ → ℕ) (code : ℕ) : Bool :=
  match code % 16 with
  | 0 => start n R (fun _ => true) d (code / 16)
  | t+1 => start n R (fun Y => cuts n R Y t (code / 16 / 16 ^ (2 * d + 1)) Y) (d-1) (code / 16)

theorem refute_sound (hd : 1 ≤ d) {R : ℕ → ℕ} {code : ℕ} (h : refute d n R code = true) :
    Dead d n R := by
  unfold refute at h
  split at h
  · exact dead_long h
  · exact dead_short hd h

end ContactProofs.Enum
