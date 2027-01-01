/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Bits

/-! # Certificates that a graph has no reduced matrix

A certificate names a set of `n-r+1` labels. Labels that cannot lie in either part of a
kernel vector are removed one at a time. The few labels left over are split in all ways. -/

open Classical Finset
namespace ContactProofs.Search
noncomputable local instance (priority := 5000) eqFin'' (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {n r K : ℕ}

theorem Pair.symm {g : SimpleGraph (Fin n)} {P Q : Finset (Fin n)} (h : Pair r g P Q) :
    Pair r g Q P := by
  refine ⟨h.rightNe,h.leftNe,h.disj.symm,h.right,h.left,fun x h1 h2 => (h.out x h2 h1).symm,?_⟩
  rcases h.size with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3,h4⟩
  · refine Or.inl ⟨fun hc => h1 ?_,h3,h2⟩
    rw [disjoint_left] at hc ⊢
    intro x hx hxQ
    rcases mem_hull.mp hx with hx | ⟨p,hp,hxp⟩
    · exact disjoint_left.mp h.disj hx hxQ
    · exact hc (mem_hull.mpr (Or.inr ⟨x,hxQ,hxp.symm⟩)) hp
  · exact Or.inr ⟨h2,h1,h4,h3⟩

theorem Pair.peel {g : SimpleGraph (Fin n)} {P Q Z : Finset (Fin n)} (h : Pair r g P Q)
    (hP : P ⊆ Z) (hQ : Q ⊆ Z) {x w : Fin n} (hw : ∀ j, (x = j ∨ g.Adj x j) → j ∈ Z → j = w)
    (hxw : x = w ∨ g.Adj x w)
    (hx : x ∈ Z → dg g x + 3 ≤ r) : w ∉ P := by
  intro hm
  by_cases hxZ : x ∈ Z
  · have he := hw x (Or.inl rfl) hxZ
    subst he
    have hP1 : P = {x} := (h.left.single hm).resolve_right fun ⟨u,hu,ha⟩ =>
      ha.ne (hw u (Or.inr ha) (hP hu)).symm
    have hc : (hull g P).card ≤ dg g x + 1 := by
      have : hull g P ⊆ insert x (nbr g x) := by
        intro y hy
        rw [hP1] at hy
        rcases mem_hull.mp hy with h1 | ⟨p,hp,h1⟩
        · exact mem_insert.mpr (Or.inl (mem_singleton.mp h1))
        · rw [mem_singleton] at hp
          rw [hp] at h1
          exact mem_insert.mpr (Or.inr (mem_nbr.mpr h1.symm))
      exact (card_le_card this).trans (card_insert_le _ _)
    have := hx hxZ
    have h1 : P.card = 1 := by rw [hP1]; simp
    rcases h.size with ⟨_,h2,_⟩ | ⟨_,_,h2,_⟩ <;> omega
  · replace hxw : g.Adj x w := hxw.resolve_left fun e => hxZ (e ▸ hP hm)
    have h1 : x ∈ hull g Q := (h.out x (fun hp => hxZ (hP hp)) (fun hq => hxZ (hQ hq))).mp
      (mem_hull.mpr (Or.inr ⟨w,hm,hxw⟩))
    rcases mem_hull.mp h1 with h1 | ⟨q,hq,h1⟩
    · exact hxZ (hQ h1)
    · have := hw q (Or.inr h1) (hQ hq)
      subst this
      exact disjoint_left.mp h.disj hm hq

/-- Remove labels from `Z`, then apply `last`. The digits of `code` name the rows. -/
def peel (r n K A : ℕ) (last : ℕ → ℕ → Bool) (s : ℕ) : ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun code Z => last code Z) (fun _ ih code Z =>
    force (Nat.land (row A (low code)) Z) fun t =>
      Nat.beq t (Nat.pow 2 (Nat.log2 t)) ?& (Nat.ble (Nat.succ (low code)) n ?&
        ((Nat.beq (Nat.land (Nat.shiftRight Z (low code)) 1) 0 ?|
          Nat.ble (Nat.add (pop (row A (low code)) K) 2) r) ?& ih (high code) (Nat.xor Z t)))) s

theorem not_tb {r j : ℕ} (h : Nat.beq (Nat.land (Nat.shiftRight r j) 1) 0 = true) :
    ¬ r.testBit j = true := by
  rw [← tb_eq,tb,(beq_iff _ _).mp h]
  decide

theorem draws_pop {A : ℕ} {g : SimpleGraph (Fin n)} (h : Draws n A g) (hn : n ≤ 32) (i : Fin n) :
    dg g i + 1 ≤ pop (row A i) (fours n) := by
  refine le_trans (le_of_eq ?_) (bits_le_pop n _)
  have : bits n (row A i) = insert i (nbr g i) := by
    ext j
    rw [mem_bits,h.row hn,mem_insert,mem_nbr,eq_comm]
  rw [this,card_insert_of_notMem (by simp [mem_nbr])]
  rfl

theorem peel_sound {A : ℕ} {last : ℕ → ℕ → Bool} {g : SimpleGraph (Fin n)} (hA : Draws n A g)
    (hn : n ≤ 32) {P Q : Finset (Fin n)} (h : Pair r g P Q) : ∀ s code Z,
    peel r n (fours n) A last s code Z = true → P ⊆ bits n Z → Q ⊆ bits n Z →
    ∃ code' Z', last code' Z' = true ∧ P ⊆ bits n Z' ∧ Q ⊆ bits n Z'
  | 0, code, Z, hl, hP, hQ => ⟨code,Z,hl,hP,hQ⟩
  | s+1, code, Z, hl, hP, hQ => by
    change force (Nat.land (row A (low code)) Z) (fun t =>
      Nat.beq t (Nat.pow 2 (Nat.log2 t)) ?& (Nat.ble (Nat.succ (low code)) n ?&
        ((Nat.beq (Nat.land (Nat.shiftRight Z (low code)) 1) 0 ?|
          Nat.ble (Nat.add (pop (row A (low code)) (fours n)) 2) r) ?&
          peel r n (fours n) A last s (high code) (Nat.xor Z t)))) = true at hl
    rw [force_eq] at hl
    simp only [and_iff,or_iff] at hl
    obtain ⟨h1,h2,h3,h4⟩ := hl
    set x := low code
    rw [ble_iff] at h2 h3
    replace h1 := (beq_iff _ _).mp h1
    set t := Nat.land (row A x) Z
    have ht (j : ℕ) : ((row A x).testBit j = true ∧ Z.testBit j = true) ↔ j = Nat.log2 t := by
      rw [← land_bit]
      change t.testBit j = true ↔ _
      conv_lhs => rw [h1]
      rw [pow_bit]
    have hx : x < n := h2
    have key (P Q : Finset (Fin n)) (h : Pair r g P Q) (hP : P ⊆ bits n Z) (hQ : Q ⊆ bits n Z) :
        P ⊆ bits n (Nat.xor Z t) := by
      intro j hj
      rw [mem_bits,xor_bit]
      have hZ := mem_bits.mp (hP hj)
      simp only [hZ,true_iff]
      intro hjt
      rw [h1,pow_bit] at hjt
      have h5 := (ht j).mpr hjt
      refine h.peel hP hQ (x := ⟨x,hx⟩) (w := j) (fun i hi hiZ => ?_)
        ((hA.row hn ⟨x,hx⟩ j).mp h5.1) (fun hxZ => ?_) hj
      · exact Fin.ext (((ht i).mp ⟨(hA.row hn ⟨x,hx⟩ i).mpr hi,mem_bits.mp hiZ⟩).trans hjt.symm)
      · have h6 := h3.resolve_left fun h => not_tb h (mem_bits.mp hxZ)
        have h7 := draws_pop hA hn ⟨x,hx⟩
        have : pop (row A x) (fours n) + 2 ≤ r := h6
        change dg g ⟨x,hx⟩ + 1 ≤ pop (row A x) (fours n) at h7
        omega
    exact peel_sound hA hn h s _ _ h4 (key P Q h hP hQ) (key Q P h.symm hQ hP)

/-- Labels of `P` in the closed neighborhood of `C`, for `C` among the digits. -/
def spread (A P a : ℕ) (code C : ℕ) : ℕ := Nat.land (@Nat.rec (fun _ => ℕ → ℕ) (fun _ => 0)
  (fun _ ih code => Nat.lor (@Bool.rec (fun _ => ℕ) 0 (row A (low code)) (tb C (low code)))
    (ih (high code))) a code) P

/-- The part of `P` near its last label is closed and is not all of `P`. -/
def apart (A a code P : ℕ) : Bool :=
  force (@Nat.rec (fun _ => ℕ) (Nat.pow 2 (Nat.log2 P)) (fun _ C => spread A P a code C) a) fun C =>
    Nat.beq (spread A P a code C) C ?& (pick (Nat.beq C 0) false true ?&
      pick (Nat.beq C P) false true)

theorem spread_bit (A P C : ℕ) : ∀ a code q, (spread A P a code C).testBit q = true ↔
    (∃ j < a, C.testBit (digit a code j) = true ∧ (row A (digit a code j)).testBit q = true) ∧
      P.testBit q = true := by
  intro a code q
  unfold spread
  rw [land_bit]
  refine and_congr_left' ?_
  induction a generalizing code with
  | zero => simp
  | succ a ih =>
    change (Nat.lor (@Bool.rec (fun _ => ℕ) 0 (row A (low code)) (tb C (low code))) _).testBit q
      = true ↔ _
    rw [lor_bit,ih]
    constructor
    · rintro (h | ⟨j,hj,h1,h2⟩)
      · refine ⟨a,by omega,?_⟩
        simp only [digit,if_true]
        cases h1 : tb C (low code)
        · rw [h1] at h; simp at h
        · rw [h1] at h; exact ⟨by rw [← tb_eq]; exact h1,h⟩
      · exact ⟨j,by omega,by simpa [digit,hj.ne] using ⟨h1,h2⟩⟩
    · rintro ⟨j,hj,h1,h2⟩
      by_cases e : j = a
      · subst e
        simp only [digit,if_true] at h1 h2
        left
        rw [← tb_eq] at h1
        rw [h1]; exact h2
      · exact Or.inr ⟨j,by omega,by simpa [digit,e] using h1,by simpa [digit,e] using h2⟩

theorem apart_sound {A a code P' : ℕ} {g : SimpleGraph (Fin n)} (hA : Draws n A g) (hn : n ≤ 32)
    {P : Finset (Fin n)} (hP : ∀ q, P'.testBit q = true ↔ q ∈ P.map Fin.valEmbedding)
    (hc : ∀ i ∈ P, ∃ j < a, digit a code j = i.val) (hw : Whole g P) :
    ¬ apart A a code P' = true := by
  intro h
  unfold apart at h
  rw [force_eq,and_iff,and_iff,beq_iff] at h
  obtain ⟨h1,h2,h3⟩ := h
  generalize @Nat.rec (fun _ => ℕ) (Nat.pow 2 (Nat.log2 P')) (fun _ C => spread A P' a code C) a = C at *
  have hCP (q) (hq : C.testBit q = true) : P'.testBit q = true := by
    rw [← h1,spread_bit] at hq; exact hq.2
  have mem (i : Fin n) : i.val ∈ P.map Fin.valEmbedding ↔ i ∈ P := by simp [Fin.val_inj]
  have h0 : (bits n C).Nonempty := by
    by_contra hn'
    have : C = 0 := Nat.eq_of_testBit_eq fun j => by
      rw [Nat.zero_testBit,Bool.eq_false_iff]
      intro hj
      obtain ⟨i,_,rfl⟩ := mem_map.mp ((hP _).mp (hCP j hj))
      exact hn' ⟨i,mem_bits.mpr hj⟩
    subst this
    cases h2
  have hne : bits n C ≠ P := by
    intro he
    have : C = P' := Nat.eq_of_testBit_eq fun j => by
      rw [Bool.eq_iff_iff]
      refine ⟨hCP j,fun hj => ?_⟩
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ((hP _).mp hj)
      rw [← he] at hi
      exact mem_bits.mp hi
    rw [this,(beq_iff _ _).mpr rfl] at h3
    cases h3
  obtain ⟨i,hi,j,hj,hjC,hij⟩ := hw (bits n C)
    (fun i hi => (mem i).mp ((hP _).mp (hCP _ (mem_bits.mp hi)))) h0 hne
  refine hjC (mem_bits.mpr ?_)
  rw [← h1,spread_bit]
  obtain ⟨k,hk,hki⟩ := hc i ((mem i).mp ((hP _).mp (hCP _ (mem_bits.mp hi))))
  refine ⟨⟨k,hk,?_⟩,(hP _).mpr ((mem j).mpr hj)⟩
  rw [hki]
  exact ⟨mem_bits.mp hi,(hA.row hn i j).mpr (Or.inr hij)⟩

/-- No pair has parts `P`, `Q` with closed neighborhoods `cP`, `cQ`. -/
def refute (r n K : ℕ) (chk : ℕ → Bool) (P cP Q cQ : ℕ) : Bool :=
  Nat.beq P 0 ?| (Nat.beq Q 0 ?|
    pick (Nat.beq (Nat.land (Nat.xor cP cQ) (Nat.xor (Nat.pred (Nat.pow 2 n)) (Nat.lor P Q))) 0)
      (pick (Nat.beq (Nat.land cP Q) 0) (Nat.ble (Nat.add (pop cP K) 3) (Nat.add r (pop P K)))
        (Nat.ble (pop cP K) r ?| Nat.ble (pop cQ K) r) ?| (chk P ?| chk Q)) true)

/-- Put the digits into `P`, into `Q`, or into neither. -/
def split (r n K A : ℕ) (chk : ℕ → Bool) (a : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → ℕ → Bool) (fun _ P cP Q cQ => refute r n K chk P cP Q cQ)
    (fun _ ih code P cP Q cQ => ih (high code) P cP Q cQ ?&
      (ih (high code) (Nat.lor P (Nat.pow 2 (low code))) (Nat.lor cP (row A (low code))) Q cQ ?&
        ih (high code) P cP (Nat.lor Q (Nat.pow 2 (low code))) (Nat.lor cQ (row A (low code))))) a

theorem split_sound {A : ℕ} {chk : ℕ → Bool} : ∀ a code P cP Q cQ, split r n K A chk a code P cP Q cQ = true →
    ∀ U V : Finset ℕ, Disjoint U V → (∀ x ∈ U ∪ V, ∃ j < a, digit a code j = x) →
    ∃ P' cP' Q' cQ', refute r n K chk P' cP' Q' cQ' = true ∧
      (∀ q, P'.testBit q = true ↔ P.testBit q = true ∨ q ∈ U) ∧
      (∀ q, Q'.testBit q = true ↔ Q.testBit q = true ∨ q ∈ V) ∧
      (∀ q, cP'.testBit q = true ↔ cP.testBit q = true ∨ ∃ u ∈ U, (row A u).testBit q = true) ∧
      (∀ q, cQ'.testBit q = true ↔ cQ.testBit q = true ∨ ∃ u ∈ V, (row A u).testBit q = true)
  | 0, code, P, cP, Q, cQ, h, U, V, _, hc => by
    have hU : U = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨j,hj,_⟩ := hc x (mem_union_left _ hx); omega
    have hV : V = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨j,hj,_⟩ := hc x (mem_union_right _ hx); omega
    subst hU hV
    exact ⟨P,cP,Q,cQ,h,by simp,by simp,by simp,by simp⟩
  | a+1, code, P, cP, Q, cQ, h, U, V, hd, hc => by
    change (split r n K A chk a (high code) P cP Q cQ ?&
      (split r n K A chk a (high code) (Nat.lor P (Nat.pow 2 (low code)))
        (Nat.lor cP (row A (low code))) Q cQ ?&
      split r n K A chk a (high code) P cP (Nat.lor Q (Nat.pow 2 (low code)))
        (Nat.lor cQ (row A (low code))))) = true at h
    simp only [and_iff] at h
    obtain ⟨h0,hP,hQ⟩ := h
    set x := low code
    have rest (y) (hy : y ∈ U ∪ V) (hne : y ≠ x) : ∃ j < a, digit a (high code) j = y := by
      obtain ⟨j,hj,e⟩ := hc y hy
      by_cases hja : j = a
      · subst hja
        exact absurd (by simpa [digit] using e.symm) hne
      · exact ⟨j,by omega,by simpa [digit,hja] using e⟩
    by_cases hxU : x ∈ U
    · have hxV := disjoint_left.mp hd hxU
      obtain ⟨P',cP',Q',cQ',h1,h2,h3,h4,h5⟩ := split_sound a _ _ _ _ _ hP (U.erase x) V
        (hd.mono_left (erase_subset _ _)) (fun y hy => by
          rcases mem_union.mp hy with hy | hy
          · exact rest y (mem_union_left _ (mem_of_mem_erase hy)) (ne_of_mem_erase hy)
          · exact rest y (mem_union_right _ hy) fun e => hxV (e ▸ hy))
      refine ⟨P',cP',Q',cQ',h1,fun q => ?_,h3,fun q => ?_,h5⟩
      · rw [h2,lor_bit,pow_bit,mem_erase]
        by_cases hq : q = x
        · subst hq; simp [hxU]
        · simp [hq]
      · rw [h4,lor_bit]
        constructor
        · rintro ((h | h) | ⟨u,hu,h⟩)
          · exact Or.inl h
          · exact Or.inr ⟨x,hxU,h⟩
          · exact Or.inr ⟨u,mem_of_mem_erase hu,h⟩
        · rintro (h | ⟨u,hu,h⟩)
          · exact Or.inl (Or.inl h)
          · by_cases e : u = x
            · subst e; exact Or.inl (Or.inr h)
            · exact Or.inr ⟨u,mem_erase.mpr ⟨e,hu⟩,h⟩
    · by_cases hxV : x ∈ V
      · obtain ⟨P',cP',Q',cQ',h1,h2,h3,h4,h5⟩ := split_sound a _ _ _ _ _ hQ U (V.erase x)
          (hd.mono_right (erase_subset _ _)) (fun y hy => by
            rcases mem_union.mp hy with hy | hy
            · exact rest y (mem_union_left _ hy) fun e => hxU (e ▸ hy)
            · exact rest y (mem_union_right _ (mem_of_mem_erase hy)) (ne_of_mem_erase hy))
        refine ⟨P',cP',Q',cQ',h1,h2,fun q => ?_,h4,fun q => ?_⟩
        · rw [h3,lor_bit,pow_bit,mem_erase]
          by_cases hq : q = x
          · subst hq; simp [hxV]
          · simp [hq]
        · rw [h5,lor_bit]
          constructor
          · rintro ((h | h) | ⟨u,hu,h⟩)
            · exact Or.inl h
            · exact Or.inr ⟨x,hxV,h⟩
            · exact Or.inr ⟨u,mem_of_mem_erase hu,h⟩
          · rintro (h | ⟨u,hu,h⟩)
            · exact Or.inl (Or.inl h)
            · by_cases e : u = x
              · subst e; exact Or.inl (Or.inr h)
              · exact Or.inr ⟨u,mem_erase.mpr ⟨e,hu⟩,h⟩
      · exact split_sound a _ _ _ _ _ h0 U V hd fun y hy => rest y hy fun e => by
          subst e
          rcases mem_union.mp hy with h | h
          · exact hxU h
          · exact hxV h

theorem refute_sound {A : ℕ} {chk : ℕ → Bool} {g : SimpleGraph (Fin n)} (hA : Draws n A g)
    (hn : n ≤ 32) {P Q : Finset (Fin n)} (h : Pair r g P Q) {P' cP' Q' cQ' : ℕ}
    (hP : ∀ q, P'.testBit q = true ↔ q ∈ P.map Fin.valEmbedding)
    (hQ : ∀ q, Q'.testBit q = true ↔ q ∈ Q.map Fin.valEmbedding)
    (hcP : ∀ q, cP'.testBit q = true ↔ ∃ u ∈ P.map Fin.valEmbedding, (row A u).testBit q = true)
    (hcQ : ∀ q, cQ'.testBit q = true ↔ ∃ u ∈ Q.map Fin.valEmbedding, (row A u).testBit q = true)
    (hkP : ¬ chk P' = true) (hkQ : ¬ chk Q' = true) :
    ¬ refute r n (fours n) chk P' cP' Q' cQ' = true := by
  have mem (P : Finset (Fin n)) (i : Fin n) : i.val ∈ P.map Fin.valEmbedding ↔ i ∈ P := by
    simp [Fin.val_inj]
  have hull_iff {P : Finset (Fin n)} {c : ℕ}
      (hc : ∀ q, c.testBit q = true ↔ ∃ u ∈ P.map Fin.valEmbedding, (row A u).testBit q = true)
      (i : Fin n) : c.testBit i = true ↔ i ∈ hull g P := by
    rw [hc,mem_hull]
    constructor
    · rintro ⟨u,hu',hb⟩
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hu'
      rcases (hA.row hn u i).mp hb with e | e
      · exact Or.inl (e ▸ hu)
      · exact Or.inr ⟨u,hu,e.symm⟩
    · rintro (hi | ⟨p,hp,hi⟩)
      · exact ⟨i,(mem P i).mpr hi,(hA.row hn i i).mpr (Or.inl rfl)⟩
      · exact ⟨p,(mem P p).mpr hp,(hA.row hn p i).mpr (Or.inr hi.symm)⟩
  have hcard {P : Finset (Fin n)} {c : ℕ}
      (hc : ∀ q, c.testBit q = true ↔ ∃ u ∈ P.map Fin.valEmbedding, (row A u).testBit q = true) :
      (hull g P).card ≤ pop c (fours n) := by
    refine le_trans (card_le_card fun i hi => ?_) (bits_le_pop n c)
    rw [mem_bits,hull_iff hc]; exact hi
  intro hr
  unfold refute at hr
  simp only [or_iff] at hr
  obtain ⟨p,hp⟩ := h.leftNe
  obtain ⟨q,hq⟩ := h.rightNe
  rcases hr with hr | hr | hr
  · exact zero_bit hr p ((hP _).mpr ((mem _ _).mpr hp))
  · exact zero_bit hr q ((hQ _).mpr ((mem _ _).mpr hq))
  · have hsame : Nat.beq (Nat.land (Nat.xor cP' cQ')
        (Nat.xor (Nat.pred (Nat.pow 2 n)) (Nat.lor P' Q'))) 0 = true := by
      rw [beq_iff]
      refine Nat.eq_of_testBit_eq fun j => ?_
      rw [Nat.zero_testBit,Bool.eq_false_iff,ne_eq,land_bit,xor_bit,xor_bit,full_bit,lor_bit]
      rintro ⟨h1,h2⟩
      have hj : j < n := by
        by_contra hj
        refine h2 ⟨fun h => absurd h hj,fun h => ?_⟩
        rcases h with h | h
        · obtain ⟨i,_,rfl⟩ := mem_map.mp ((hP _).mp h); exact i.2
        · obtain ⟨i,_,rfl⟩ := mem_map.mp ((hQ _).mp h); exact i.2
      have h3 : ¬ (P'.testBit j = true ∨ Q'.testBit j = true) := fun h => h2 ⟨fun _ => h,fun _ => hj⟩
      push Not at h3
      refine h1 ?_
      rw [hull_iff hcP ⟨j,hj⟩,hull_iff hcQ ⟨j,hj⟩]
      exact h.out _ (fun h => h3.1 ((hP _).mpr ((mem P ⟨j,hj⟩).mpr h)))
        (fun h => h3.2 ((hQ _).mpr ((mem Q ⟨j,hj⟩).mpr h)))
    rw [hsame,pick_true,or_iff,or_iff] at hr
    replace hr := hr.resolve_right (by tauto)
    have hmeet : Nat.beq (Nat.land cP' Q') 0 = true ↔ Disjoint (hull g P) Q := by
      rw [disjoint_left]
      constructor
      · intro h0 i hi hiQ
        exact zero_bit h0 i ((land_bit _ _ _).mpr
          ⟨(hull_iff hcP i).mpr hi,(hQ _).mpr ((mem _ _).mpr hiQ)⟩)
      · intro h0
        rw [beq_iff]
        refine Nat.eq_of_testBit_eq fun j => ?_
        rw [Nat.zero_testBit,Bool.eq_false_iff,ne_eq,land_bit]
        rintro ⟨h1,h2⟩
        obtain ⟨i,hi,rfl⟩ := mem_map.mp ((hQ _).mp h2)
        exact h0 ((hull_iff hcP i).mp h1) hi
    rcases h.size with ⟨h1,h2,h3⟩ | ⟨h1,-,h2,-⟩
    · rw [Bool.eq_false_iff.mpr fun h => h1 (hmeet.mp h),pick_false,or_iff,ble_iff,ble_iff] at hr
      have := hcard hcP
      have := hcard hcQ
      omega
    · rw [hmeet.mpr h1,pick_true,ble_iff] at hr
      have h4 : P.card = pop P' (fours n) := by
        rw [← bits_eq_pop fun j hj => ?_]
        · congr 1
          ext i
          rw [mem_bits,hP,mem]
        · obtain ⟨i,_,rfl⟩ := mem_map.mp ((hP _).mp hj); exact i.2
      have h5 := hcard hcP
      have : pop cP' (fours n) + 3 ≤ r + pop P' (fours n) := hr
      omega

/-- At most one label is left, or the `a` digits of the code cover the rest. -/
def finale (r n K A a code Z : ℕ) : Bool :=
  pick (Nat.beq a 0) (Nat.beq Z (Nat.pow 2 (Nat.log2 Z)))
    (Nat.beq (Nat.lor Z (cover a code)) (cover a code) ?&
      split r n K A (apart A a code) a code 0 0 0 0)

theorem finale_sound {A a code Z : ℕ} {g : SimpleGraph (Fin n)} (hA : Draws n A g)
    (hn : n ≤ 32) {P Q : Finset (Fin n)} (h : Pair r g P Q) (hP : P ⊆ bits n Z) (hQ : Q ⊆ bits n Z) :
    ¬ finale r n (fours n) A a code Z = true := by
  intro hf
  unfold finale at hf
  cases ha : Nat.beq a 0
  · rw [ha,pick_false,and_iff,beq_iff] at hf
    obtain ⟨h1,h2⟩ := hf
    have hc (i : Fin n) (hi : i ∈ bits n Z) : ∃ j < a, digit a code j = i := by
      rw [← cover_bit,← h1,lor_bit]
      exact Or.inl (mem_bits.mp hi)
    obtain ⟨P',cP',Q',cQ',h3,h4,h5,h6,h7⟩ := split_sound a code 0 0 0 0 h2
      (P.map Fin.valEmbedding) (Q.map Fin.valEmbedding) ((disjoint_map _).mpr h.disj) (fun x hx => by
        rcases mem_union.mp hx with hx | hx
        · obtain ⟨i,hi,rfl⟩ := mem_map.mp hx; exact hc i (hP hi)
        · obtain ⟨i,hi,rfl⟩ := mem_map.mp hx; exact hc i (hQ hi))
    have h4' : ∀ q, P'.testBit q = true ↔ q ∈ P.map Fin.valEmbedding := by simpa using h4
    have h5' : ∀ q, Q'.testBit q = true ↔ q ∈ Q.map Fin.valEmbedding := by simpa using h5
    exact refute_sound hA hn h h4' h5' (by simpa using h6) (by simpa using h7)
      (apart_sound hA hn h4' (fun i hi => hc i (hP hi)) h.left)
      (apart_sound hA hn h5' (fun i hi => hc i (hQ hi)) h.right) h3
  · rw [ha,pick_true,beq_iff] at hf
    obtain ⟨p,hp⟩ := h.leftNe
    obtain ⟨q,hq⟩ := h.rightNe
    have h1 := mem_bits.mp (hP hp)
    have h2 := mem_bits.mp (hQ hq)
    rw [hf,pow_bit] at h1 h2
    exact disjoint_left.mp h.disj hp ((Fin.ext (h1.trans h2.symm) : p = q) ▸ hq)

/-- A certificate: it is tried when the labels of `Y` attached to the last vertex are `W`. -/
structure Cert where
  Y : ℕ
  W : ℕ
  Z : ℕ
  s : ℕ
  a : ℕ
  code : ℕ

noncomputable def Cert.valid (r n K : ℕ) (c : Cert) : Bool :=
  @Cert.rec (fun _ => Bool) (fun _ _ Z _ _ _ =>
    Nat.ble Z (Nat.pred (Nat.pow 2 n)) ?& (Nat.ble (Nat.succ n) (Nat.add (pop Z K) r) ?&
      Nat.ble 3 r)) c

noncomputable def Cert.kills (r n K A S : ℕ) (c : Cert) : Bool :=
  @Cert.rec (fun _ => Bool) (fun Y W Z s a code =>
    Nat.beq (Nat.land S Y) W ?& peel r n K A (finale r n K A a) s code Z) c

theorem Cert.sound {A S : ℕ} {g : SimpleGraph (Fin n)} (hA : Draws n A g) (hn : n ≤ 32)
    (c : Cert) (h1 : c.valid r n (fours n) = true)
    (h2 : c.kills r n (fours n) A S = true) : ¬ Reduced r g := by
  intro hg
  obtain ⟨Y,W,Z,s,a,code⟩ := c
  obtain ⟨h3,h4⟩ := (and_iff _ _).mp h1
  obtain ⟨h4,hr⟩ := (and_iff _ _).mp h4
  rw [ble_iff] at hr
  obtain ⟨-,h5⟩ := (and_iff _ _).mp h2
  rw [ble_iff] at h4
  have hc := bits_eq_pop (n := n) fun j hj => no_bit h3 hj
  obtain ⟨P,hP,Q,hQ,h⟩ := hg.pair hr (bits n Z) (by rw [hc]; exact h4)
  obtain ⟨code',Z',h6,h7,h8⟩ := peel_sound hA hn h s code Z h5 hP hQ
  exact finale_sound hA hn h h7 h8 h6

end ContactProofs.Search
