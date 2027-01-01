/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Dead

/-! # Attaching a vertex of greatest degree -/

open Classical Finset
namespace ContactProofs.Search
noncomputable local instance (priority := 5000) eqFin3 (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {n r : ℕ}

/-! ### Degrees -/

/-- Entry `i` of a list of degrees. -/
def dig (dv i : ℕ) : ℕ := Nat.land (Nat.shiftRight dv (Nat.shiftLeft i 3)) 255

def pack (G n : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun i ih =>
    Nat.lor (Nat.shiftLeft (Nat.pred (pop (row G i) (fours n))) (Nat.shiftLeft i 3)) ih) n

/-- The number is a graph on `n` labels with these degrees. -/
def clean (n G dv : ℕ) : Bool :=
  Nat.ble G (Nat.pred (Nat.pow 2 (Nat.shiftLeft n 5))) ?& every n fun i =>
    Nat.ble (row G i) (Nat.pred (Nat.pow 2 n)) ?&
      Nat.beq (pop (row G i) (fours n)) (Nat.succ (dig dv i))

theorem shift5 (i : ℕ) : Nat.shiftLeft i 5 = 32*i := (Nat.shiftLeft_eq i 5).trans (by ring)

theorem clean_out {G dv : ℕ} (h : clean n G dv = true) {q : ℕ} (hq : G.testBit q = true) :
    q < 32*n := by
  obtain ⟨h1,-⟩ := (and_iff _ _).mp h
  rw [shift5] at h1
  exact no_bit h1 hq

theorem clean_in {G dv : ℕ} (h : clean n G dv = true) {i j : ℕ} (hi : i < n) (hj : j < 32)
    (hq : G.testBit (32*i+j) = true) : j < n := by
  obtain ⟨-,h1⟩ := (and_iff _ _).mp h
  exact no_bit ((and_iff _ _).mp (every_sound h1 i hi)).1 ((row_bit _ _ _).mpr ⟨hj,hq⟩)

theorem clean_dg {G dv : ℕ} (h : clean n G dv = true) (hn : n ≤ 32) {g : SimpleGraph (Fin n)}
    (hG : Draws n G g) (i : Fin n) : dg g i = dig dv i := by
  obtain ⟨-,h1⟩ := (and_iff _ _).mp h
  obtain ⟨h2,h3⟩ := (and_iff _ _).mp (every_sound h1 i i.2)
  rw [beq_iff,← bits_eq_pop fun j hj => no_bit h2 hj] at h3
  have : bits n (row G i) = insert i (nbr g i) := by
    ext j
    rw [mem_bits,hG.row hn,mem_insert,mem_nbr,eq_comm]
  rw [this,card_insert_of_notMem (by simp [mem_nbr])] at h3
  exact Nat.succ_injective h3

/-- Sum of `f` over the first labels. -/
def total (f : ℕ → ℕ) (n : ℕ) : ℕ := @Nat.rec (fun _ => ℕ) 0 (fun i ih => Nat.add (f i) ih) n

theorem total_eq (f : ℕ → ℕ) : ∀ n, total f n = ∑ i : Fin n, f i
  | 0 => by simp [total]
  | n+1 => by
    change f n + total f n = _
    rw [total_eq f n,Fin.sum_univ_castSucc,add_comm]
    rfl

/-! ### Choices of neighbors -/

/-- The two bits of the edge from `b` to the new label `n`. -/
def link (n b : ℕ) : ℕ :=
  Nat.lor (Nat.pow 2 (Nat.add (Nat.shiftLeft b 5) n)) (Nat.pow 2 (Nat.add (Nat.shiftLeft n 5) b))

theorem link_bit (n b q : ℕ) : (link n b).testBit q = true ↔ q = 32*b+n ∨ q = 32*n+b := by
  unfold link
  rw [lor_bit,pow_bit,pow_bit,shift5,shift5]
  rfl

/-- `A` with the edges from the new label to the labels in `U`. -/
def Joined (n : ℕ) (A : ℕ) (U : Finset ℕ) (A' : ℕ) : Prop :=
  ∀ q, A'.testBit q = true ↔ A.testBit q = true ∨ ∃ b ∈ U, (link n b).testBit q = true

/-- `f` holds for every choice of `k` labels of the list. -/
def each (n : ℕ) (f : ℕ → Bool) (l : List ℕ) : ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → Bool) (fun k A => pick (Nat.beq k 0) (f A) true)
    (fun b _ ih k A => pick (Nat.beq k 0) (f A)
      (ih (Nat.pred k) (Nat.lor A (link n b)) ?& ih k A)) l

theorem each_sound {f : ℕ → Bool} : ∀ (l : List ℕ) (k A : ℕ), each n f l k A = true →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ∈ l) → U.card = k → ∃ A', f A' = true ∧ Joined n A U A'
  | l, 0, A, h, U, _, hc => by
    have hf : f A = true := by cases l <;> exact h
    rw [card_eq_zero] at hc
    subst hc
    exact ⟨A,hf,fun q => by simp⟩
  | [], k+1, A, _, U, hU, hc => by
    obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < U.card)
    exact absurd (hU u hu) (by simp)
  | b :: l, k+1, A, h, U, hU, hc => by
    obtain ⟨h1,h2⟩ := (and_iff _ _).mp
      (show (each n f l k (Nat.lor A (link n b)) ?& each n f l (k+1) A) = true from h)
    by_cases hb : b ∈ U
    · obtain ⟨A',h3,h4⟩ := each_sound l _ _ h1 (U.erase b) (fun u hu => by
        obtain ⟨h5,h6⟩ := mem_erase.mp hu
        exact (List.mem_cons.mp (hU u h6)).resolve_left h5) (by rw [card_erase_of_mem hb,hc]; rfl)
      refine ⟨A',h3,fun q => ?_⟩
      rw [h4,lor_bit]
      constructor
      · rintro ((h | h) | ⟨u,hu,h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨b,hb,h⟩
        · exact Or.inr ⟨u,mem_of_mem_erase hu,h⟩
      · rintro (hq | ⟨u,hu,hq⟩)
        · exact Or.inl (Or.inl hq)
        · by_cases e : u = b
          · subst e; exact Or.inl (Or.inr hq)
          · exact Or.inr ⟨u,mem_erase.mpr ⟨e,hu⟩,hq⟩
    · exact each_sound l _ _ h2 U (fun u hu =>
        (List.mem_cons.mp (hU u hu)).resolve_left fun e => hb (e ▸ hu)) hc

/-- Labels of degree `δ-1` are attached, those of degree `D` are not, the others are free. -/
def build (n δ D dv : ℕ) (f : ℕ → Bool) (i : ℕ) : ℕ → ℕ → List ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → ℕ → List ℕ → Bool)
    (fun A c l => pick (Nat.ble c D) (each n f l (Nat.sub D c) A) true)
    (fun i ih A c l => force (dig dv i) fun d =>
      pick (Nat.beq (Nat.succ d) δ) (ih (Nat.lor A (link n i)) (Nat.succ c) l)
        (pick (Nat.ble δ d ?& Nat.ble d D) (pick (Nat.beq d D) (ih A c l) (ih A c (i :: l))) true)) i

theorem build_sound {δ D dv : ℕ} {f : ℕ → Bool} (S : Finset ℕ) (hSD : S.card = D) :
    ∀ i A c l, build n δ D dv f i A c l = true →
    (∀ b < i, δ ≤ dig dv b + (if b ∈ S then 1 else 0) ∧ dig dv b + (if b ∈ S then 1 else 0) ≤ D) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ∈ l) → (∀ u ∈ U, i ≤ u) →
      c + U.card + (S.filter fun b => b < i).card = D →
    ∃ A', f A' = true ∧ Joined n A (U ∪ S.filter fun b => b < i) A'
  | 0, A, c, l, h, _, U, hU, _, hc => by
    have h0 : (S.filter fun b => b < 0) = ∅ := by simp
    rw [h0,card_empty] at hc
    rw [h0,union_empty]
    have h1 : Nat.ble c D = true := (ble_iff _ _).mpr (by omega)
    change pick (Nat.ble c D) (each n f l (Nat.sub D c) A) true = true at h
    rw [h1,pick_true] at h
    exact each_sound l _ _ h U hU (by change _ = D - c; omega)
  | i+1, A, c, l, h, hd, U, hU, hi, hc => by
    change force (dig dv i) (fun d =>
      pick (Nat.beq (Nat.succ d) δ) (build n δ D dv f i (Nat.lor A (link n i)) (Nat.succ c) l)
        (pick (Nat.ble δ d ?& Nat.ble d D)
          (pick (Nat.beq d D) (build n δ D dv f i A c l) (build n δ D dv f i A c (i :: l))) true)) =
        true at h
    rw [force_eq] at h
    have hdi := hd i (by omega)
    have hd' := fun b (hb : b < i) => hd b (by omega)
    have hfil : (S.filter fun b => b < i+1) =
        if i ∈ S then insert i (S.filter fun b => b < i) else S.filter fun b => b < i := by
      ext b
      split_ifs with hiS
      · simp only [mem_filter,mem_insert]
        constructor
        · rintro ⟨h1,h2⟩
          by_cases e : b = i
          · exact Or.inl e
          · exact Or.inr ⟨h1,by omega⟩
        · rintro (rfl | ⟨h1,h2⟩)
          · exact ⟨hiS,by omega⟩
          · exact ⟨h1,by omega⟩
      · simp only [mem_filter]
        constructor
        · rintro ⟨h1,h2⟩
          have : b ≠ i := fun e => hiS (e ▸ h1)
          exact ⟨h1,by omega⟩
        · rintro ⟨h1,h2⟩; exact ⟨h1,by omega⟩
    have hiF : i ∉ S.filter fun b => b < i := by simp
    have hiU : i ∉ U := fun h => by have := hi i h; omega
    by_cases h1 : dig dv i + 1 = δ
    · have h2 : Nat.beq (Nat.succ (dig dv i)) δ = true := (beq_iff _ _).mpr h1
      rw [h2,pick_true] at h
      have hiS : i ∈ S := by by_contra hn; simp only [hn,if_false] at hdi; omega
      rw [if_pos hiS] at hfil
      rw [hfil,card_insert_of_notMem hiF] at hc
      obtain ⟨A',h3,h4⟩ := build_sound S hSD i _ _ _ h hd' U hU (fun u hu => by
        have := hi u hu; omega) (by change c+1+_+_ = _; omega)
      refine ⟨A',h3,fun q => ?_⟩
      rw [h4,lor_bit,hfil]
      constructor
      · rintro ((h | h) | ⟨b,hb,h⟩)
        · exact Or.inl h
        · exact Or.inr ⟨i,by simp,h⟩
        · exact Or.inr ⟨b,by simp only [mem_union,mem_insert] at hb ⊢; tauto,h⟩
      · rintro (hq | ⟨b,hb,hq⟩)
        · exact Or.inl (Or.inl hq)
        · simp only [mem_union,mem_insert] at hb
          rcases hb with hb | rfl | hb
          · exact Or.inr ⟨b,mem_union_left _ hb,hq⟩
          · exact Or.inl (Or.inr hq)
          · exact Or.inr ⟨b,mem_union_right _ hb,hq⟩
    · have h2 : Nat.beq (Nat.succ (dig dv i)) δ = false :=
        Bool.eq_false_iff.mpr fun h => h1 ((beq_iff _ _).mp h)
      have h9 : (Nat.ble δ (dig dv i) ?& Nat.ble (dig dv i) D) = true := by
        rw [and_iff,ble_iff,ble_iff]
        split_ifs at hdi <;> omega
      rw [h2,pick_false,h9,pick_true] at h
      by_cases hiS : i ∈ S
      · rw [if_pos hiS] at hfil
        simp only [hiS,if_true] at hdi
        have h3 : Nat.beq (dig dv i) D = false :=
          Bool.eq_false_iff.mpr fun h => by have := (beq_iff _ _).mp h; omega
        rw [h3,pick_false] at h
        rw [hfil,card_insert_of_notMem hiF] at hc
        obtain ⟨A',h3,h4⟩ := build_sound S hSD i _ _ _ h hd' (insert i U) (fun u hu => by
          rcases mem_insert.mp hu with rfl | hu
          · simp
          · exact List.mem_cons_of_mem _ (hU u hu)) (fun u hu => by
          rcases mem_insert.mp hu with rfl | hu
          · exact le_rfl
          · have := hi u hu; omega) (by rw [card_insert_of_notMem hiU]; omega)
        refine ⟨A',h3,?_⟩
        rw [hfil]
        convert h4 using 1
        ext b
        simp only [mem_union,mem_insert]
        tauto
      · rw [if_neg hiS] at hfil
        rw [hfil] at hc ⊢
        have hU' : ∀ u ∈ U, i ≤ u := fun u hu => by have := hi u hu; omega
        cases h3 : Nat.beq (dig dv i) D
        · rw [h3,pick_false] at h
          exact build_sound S hSD i _ _ _ h hd' U (fun u hu => List.mem_cons_of_mem _ (hU u hu)) hU' hc
        · rw [h3,pick_true] at h
          exact build_sound S hSD i _ _ _ h hd' U hU hU' hc

/-! ### The check of one graph -/

/-- An attachment that leads to entry `k` of the next list. -/
structure Hit where
  S : ℕ
  k : ℕ
  code : ℕ

noncomputable def Hit.ok (n N A S : ℕ) (t : Tree) (h : Hit) : Bool :=
  @Hit.rec (fun _ => Bool) (fun S' k code =>
    Nat.beq S S' ?& (Nat.ble (Nat.succ k) N ?& same n (t.get k) A code)) h

noncomputable def leaf (r n N : ℕ) (t : Tree) (cs : List Cert) (hs : List Hit) (A : ℕ) : Bool :=
  force (Nat.shiftRight A (Nat.shiftLeft n 5)) fun S =>
    any cs (fun c => c.kills r (Nat.succ n) (fours (Nat.succ n)) A S) ?|
      any hs fun h => h.ok (Nat.succ n) N A S t

/-- All attachments of a new label of degree at most `n` to the graph. The sum of the degrees is at
most `b`, and at most `b₄` when the greatest degree is four. -/
noncomputable def attach (r n δ b b₄ N : ℕ) (t : Tree) (G dv : ℕ) (cs : List Cert) (hs : List Hit) : Bool :=
  all cs (fun c => c.valid r (Nat.succ n) (fours (Nat.succ n))) ?&
    force (total (dig dv) n) fun s => force (Nat.lor G (Nat.pow 2 (Nat.mul 33 n))) fun G₁ =>
      every (Nat.succ n) fun D => force (Nat.add s (Nat.mul 2 D)) fun s' =>
        pick (Nat.ble s' (@Bool.rec (fun _ => ℕ) b b₄ (Nat.beq D 4)) ?&
            Nat.ble s' (Nat.mul D (Nat.succ n)))
          (build n δ D dv (leaf r n N t cs hs) n G₁ 0 []) true

theorem del_last (g : SimpleGraph (Fin (n+1))) (i j : Fin n) :
    (del g (Fin.last n)).Adj i j ↔ g.Adj i.castSucc j.castSucc := by
  change g.Adj ((Fin.last n).succAbove i) ((Fin.last n).succAbove j) ↔ _
  rw [Fin.succAbove_last]

theorem draws_new {G dv A : ℕ} (hn : n + 1 ≤ 32) (hc : clean n G dv = true)
    {g : SimpleGraph (Fin (n+1))} (hG : Draws n G (del g (Fin.last n))) {S : Finset ℕ}
    (hS : ∀ b, b ∈ S ↔ ∃ h : b < n, g.Adj (Fin.last n) (Fin.castSucc ⟨b,h⟩))
    (hA : Joined n (Nat.lor G (Nat.pow 2 (Nat.mul 33 n))) S A) : Draws (n+1) A g := by
  have key (q) : A.testBit q = true ↔ G.testBit q = true ∨ q = 33*n ∨ ∃ b ∈ S, q = 32*b+n ∨ q = 32*n+b := by
    rw [hA q,lor_bit,pow_bit,or_assoc]
    simp only [link_bit]
    rfl
  have hSn (b) (hb : b ∈ S) : b < n := ((hS b).mp hb).1
  intro i j
  rw [key]
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Fin.val_last,true_or,iff_true]
    exact Or.inr (Or.inl (by ring))
  · simp only [Fin.val_last,Fin.val_castSucc]
    have h0 : ¬ G.testBit (32*n+j) = true := fun h => by have := clean_out hc h; omega
    have hb := hS j
    simp only [j.2,exists_true_left,Fin.eta] at hb
    constructor
    · rintro (h | h | ⟨b,hb',h⟩)
      · exact absurd h h0
      · have := j.2; omega
      · right
        have := hSn b hb'
        have hbj : b = j := by have := j.2; omega
        exact hb.mp (hbj ▸ hb')
    · rintro (h | h)
      · exact absurd h (Fin.castSucc_lt_last j).ne'
      · exact Or.inr (Or.inr ⟨j,hb.mpr h,Or.inr rfl⟩)
  · simp only [Fin.val_last,Fin.val_castSucc]
    have h0 : ¬ G.testBit (32*i+n) = true := fun h => by
      have := clean_in hc i.2 (by omega) h; omega
    have hb := hS i
    simp only [i.2,exists_true_left,Fin.eta] at hb
    constructor
    · rintro (h | h | ⟨b,hb',h⟩)
      · exact absurd h h0
      · have := i.2; omega
      · right
        have := hSn b hb'
        have hbj : b = i := by have := i.2; omega
        exact (hb.mp (hbj ▸ hb')).symm
    · rintro (h | h)
      · exact absurd h (Fin.castSucc_lt_last i).ne
      · exact Or.inr (Or.inr ⟨i,hb.mpr h.symm,Or.inl rfl⟩)
  · simp only [Fin.val_castSucc]
    have hi := i.2
    have hj := j.2
    have h1 : ¬ (32*i.val+j.val = 33*n ∨ ∃ b ∈ S, 32*i.val+j.val = 32*b+n ∨ 32*i.val+j.val = 32*n+b) := by
      rintro (h | ⟨b,hb,h⟩)
      · omega
      · have := hSn b hb; omega
    rw [or_iff_left h1,hG i j,del_last,(Fin.castSucc_injective n).eq_iff]

theorem attach_sound {δ b b₄ N G dv : ℕ} {t : Tree} {cs : List Cert} {hs : List Hit}
    (hn : n + 1 ≤ 32) (hc : clean n G dv = true) (h : attach r n δ b b₄ N t G dv cs hs = true)
    {g : SimpleGraph (Fin (n+1))} (hg : Reduced r g) (hG : Draws n G (del g (Fin.last n)))
    (hδ : ∀ i, δ ≤ dg g i) (hD : ∀ i, dg g i ≤ dg g (Fin.last n)) (hb : tot g ≤ b)
    (hb₄ : dg g (Fin.last n) = 4 → tot g ≤ b₄) : Found N t g := by
  obtain ⟨hv,h⟩ := (and_iff _ _).mp h
  rw [force_eq,force_eq] at h
  set D := dg g (Fin.last n) with hDdef
  let S : Finset ℕ := (univ.filter fun i : Fin n => g.Adj (Fin.last n) i.castSucc).map Fin.valEmbedding
  have hS (b) : b ∈ S ↔ ∃ h : b < n, g.Adj (Fin.last n) (Fin.castSucc ⟨b,h⟩) := by
    simp only [S,mem_map,mem_filter,mem_univ,true_and,Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨i.2,hi⟩
    · rintro ⟨h1,h2⟩; exact ⟨⟨b,h1⟩,h2,rfl⟩
  have hcard : S.card = D := by
    rw [card_map,hDdef,← dg_sum,card_filter]
    simp only [Fin.succAbove_last]
  have hdeg (i : Fin n) : dig dv i + (if i.val ∈ S then 1 else 0) = dg g i.castSucc := by
    have h1 := dg_del g (Fin.last n) i
    rw [clean_dg hc (by omega) hG,Fin.succAbove_last] at h1
    rw [← h1]
    congr 1
    have h2 := hS i
    simp only [i.2,exists_true_left,Fin.eta] at h2
    simp only [h2]
  have hDn : D < n+1 := by
    rw [← hcard]
    have : S ⊆ range n := fun b hb => mem_range.mpr ((hS b).mp hb).1
    have := card_le_card this
    rw [card_range] at this
    omega
  have hsum : total (dig dv) n + 2*D = tot g := by
    rw [total_eq,← tot_del g (Fin.last n)]
    unfold tot
    rw [sum_congr rfl fun i _ => clean_dg hc (by omega) hG i]
  replace h := every_sound h D hDn
  rw [force_eq] at h
  have h1 : (Nat.ble (Nat.add (total (dig dv) n) (Nat.mul 2 D))
      (@Bool.rec (fun _ => ℕ) b b₄ (Nat.beq D 4)) ?&
      Nat.ble (Nat.add (total (dig dv) n) (Nat.mul 2 D)) (Nat.mul D (Nat.succ n))) = true := by
    have he : Nat.add (total (dig dv) n) (Nat.mul 2 D) = tot g := hsum
    rw [he,and_iff,ble_iff,ble_iff]
    constructor
    · cases h4 : Nat.beq D 4
      · exact hb
      · exact hb₄ ((beq_iff _ _).mp h4)
    · have h5 : tot g ≤ ∑ _i : Fin (n+1), D := sum_le_sum fun i _ => hD i
      rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at h5
      exact h5
  rw [h1,pick_true] at h
  have hfil : (S.filter fun b => b < n) = S := filter_true_of_mem fun b hb => ((hS b).mp hb).1
  obtain ⟨A,h2,h3⟩ := build_sound S hcard n _ _ _ h (fun b hb => by
      have := hdeg ⟨b,hb⟩
      simp only at this
      rw [this]
      exact ⟨hδ _,hD _⟩) ∅ (by simp) (by simp) (by rw [hfil]; simp [hcard])
  rw [empty_union,hfil] at h3
  have hA := draws_new hn hc hG hS h3
  unfold leaf at h2
  rw [force_eq,or_iff] at h2
  rcases h2 with h2 | h2
  · obtain ⟨c,hcm,hk⟩ := any_sound h2
    exact absurd hg (Cert.sound hA hn c (all_sound hv c hcm) hk)
  · obtain ⟨⟨S',k,code⟩,-,hk⟩ := any_sound h2
    obtain ⟨-,hk⟩ := (and_iff _ _).mp hk
    obtain ⟨h5,h6⟩ := (and_iff _ _).mp hk
    obtain ⟨e,he⟩ := same_sound hn h6 hA
    exact ⟨k,(ble_iff _ _).mp h5,e,he⟩

/-! ### Relabeling around a vertex -/

/-- Labels with `v` in the last place. -/
theorem place (v : Fin (n+1)) (e : Fin n ≃ Fin n) :
    ∃ f : Fin (n+1) ≃ Fin (n+1), f (Fin.last n) = v ∧ ∀ i, f i.castSucc = v.succAbove (e i) := by
  refine ⟨finSuccEquivLast.trans ((Equiv.optionCongr e).trans (finSuccEquiv' v).symm),?_,fun i => ?_⟩
  · simp
  · simp

theorem del_place {g : SimpleGraph (Fin (n+1))} {v : Fin (n+1)} {e : Fin n ≃ Fin n}
    {f : Fin (n+1) ≃ Fin (n+1)} (h : ∀ i, f i.castSucc = v.succAbove (e i)) :
    del (g.comap f) (Fin.last n) = (del g v).comap e := by
  ext i j
  rw [del_last,SimpleGraph.comap_adj,h,h]
  rfl

theorem elim_place {g : SimpleGraph (Fin (n+1))} {v : Fin (n+1)} {e : Fin n ≃ Fin n}
    {f : Fin (n+1) ≃ Fin (n+1)} (h0 : f (Fin.last n) = v) (h : ∀ i, f i.castSucc = v.succAbove (e i)) :
    elim (g.comap f) (Fin.last n) = (elim g v).comap e := by
  ext i j
  change (i ≠ j ∧ (g.Adj (f _) (f _) ∨ (g.Adj (f _) (f _) ∧ g.Adj (f _) (f _)))) ↔ e i ≠ e j ∧ _
  rw [Fin.succAbove_last,h,h,h0,e.injective.ne_iff]

end ContactProofs.Search
