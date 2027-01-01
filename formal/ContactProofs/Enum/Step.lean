/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Core

/-! # One point more

Remove a point with the greatest number `r` of noncontacts. The rest is in a shorter list,
and the point is attached to `r` labels with fewer than `r` noncontacts among themselves. -/

open Finset Classical
namespace ContactProofs.Enum
open Next

variable {d n k c : ℕ}

/-- Row `i` of a graph packed in one number. -/
def row (G i : ℕ) : ℕ := Nat.shiftRight G (16 * i) % 65536

/-- Number of noncontacts at a label. -/
noncomputable def far (p : Fin n → E d) (i : Fin n) : ℕ :=
  (univ.filter fun j => 1 < dist (p i) (p j)).card

def Listed (d n k c : ℕ) (L : List ℕ) : Prop :=
  ∀ p : Fin n → E d, Layout p → ∑ i, far p i = 2 * k → (∀ i, far p i ≤ c) →
    ∃ G ∈ L, ∃ f : Fin n → Fin n, Function.Injective f ∧ Shows (row G) (p ∘ f)

theorem Layout.comp {m : ℕ} {p : Fin n → E d} (h : Layout p) {f : Fin m → Fin n}
    (hf : Function.Injective f) : Layout (p ∘ f) :=
  ⟨h.inj.comp hf, fun _ _ e => h.sep _ _ (hf.ne e)⟩

theorem far_comp {p : Fin n → E d} {f : Fin n → Fin n} (hf : Function.Injective f) (i : Fin n) :
    far (p ∘ f) i = far p (f i) := by
  have hb := Finite.injective_iff_bijective.1 hf
  refine card_bij (fun j _ => f j) (by simp) (fun _ _ _ _ h => hf h) fun j hj => ?_
  obtain ⟨u, rfl⟩ := hb.2 j
  exact ⟨u, by simpa using hj, rfl⟩

/-- Lists may be shortened by dead graphs. -/
theorem Listed.shrink {L M : List ℕ} (h : Listed d n k c L)
    (hs : ∀ G ∈ L, G ∈ M ∨ Dead d n (row G)) : Listed d n k c M := by
  intro p hl hk hc
  obtain ⟨G, hG, f, hf, hS⟩ := h p hl hk hc
  rcases hs G hG with hM | hD
  · exact ⟨G, hM, f, hf, hS⟩
  · exact absurd hS (hD _ (Layout.comp hl hf))

/-! ## Attaching a label -/

def attach (n G S v : ℕ) : ℕ :=
  bif Nat.beq v n then Nat.lor S (2 ^ n)
  else Nat.lor (row G v) (bif Nat.testBit S v then 2 ^ n else 0)

theorem attach_new {G S : ℕ} : attach n G S n = S ||| 2 ^ n := by simp [attach]

theorem attach_old {G S v : ℕ} (hv : v < n) :
    attach n G S v = row G v ||| (bif Nat.testBit S v then 2 ^ n else 0) := by
  have : Nat.beq v n = false := by
    rw [Bool.eq_false_iff]; intro h; exact absurd (Nat.eq_of_beq_eq_true h) hv.ne
  simp only [attach, this, cond_false]
  first | done | rfl

theorem row_wide {G v : ℕ} (hG : ∀ v < n, row G v < 2 ^ n) (hv : v < n) :
    (row G v).testBit n = false := Nat.testBit_lt_two_pow (hG v hv)

theorem shows_attach {G S : ℕ} {q : Fin n → E d} {x : E d} (hS : Shows (row G) q)
    (hG : ∀ v < n, row G v < 2 ^ n)
    (h : ∀ i : Fin n, S.testBit i = true ↔ 1 < dist x (q i)) :
    Shows (attach n G S) (Fin.snoc q x : Fin (n+1) → E d) := by
  intro i j
  refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [attach_new, Nat.testBit_or]
  · simp only [Fin.val_last, attach_new, Nat.testBit_or, Nat.testBit_two_pow, Fin.val_castSucc,
      Fin.snoc_last, Fin.snoc_castSucc, Bool.or_eq_true, h, decide_eq_true_eq]
    have : (Fin.last n) ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
    simp [this, j.2.ne']
  · simp only [Fin.val_castSucc, attach_old i.2, Nat.testBit_or, Fin.val_last, Fin.snoc_last,
      Fin.snoc_castSucc, row_wide hG i.2, Bool.false_or]
    have : i.castSucc ≠ Fin.last n := (Fin.castSucc_lt_last i).ne
    rw [dist_comm, ← h i]
    cases e : S.testBit i <;> simp [this]
  · simp only [Fin.val_castSucc, attach_old i.2, Nat.testBit_or, Fin.snoc_castSucc]
    have : (bif S.testBit i then 2 ^ n else 0).testBit j = false := by
      cases S.testBit i
      · simp
      · simp only [cond_true, Nat.testBit_two_pow, decide_eq_false_iff_not]; exact j.2.ne'
    rw [this, Bool.or_false, hS i j]
    simp [Fin.ext_iff]

/-! ## Isomorphisms -/

/-- Image of the mask `r` under the digits of `code`. -/
def image (r : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, code => Nat.lor (bif Nat.testBit r m then 2 ^ (code % 16) else 0) (image r m (code / 16))

/-- Digit used for the label `j < m`. -/
def digit : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m+1, code, j => if j = m then code % 16 else digit m (code / 16) j

theorem image_bit (r u : ℕ) : ∀ m code, (image r m code).testBit u = true ↔
    ∃ j < m, r.testBit j = true ∧ digit m code j = u
  | 0, _ => by simp [image]
  | m+1, code => by
    change ((bif r.testBit m then 2 ^ (code % 16) else 0) ||| image r m (code / 16)).testBit u
      = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, image_bit r u m]
    constructor
    · rintro (h | ⟨j, hj, h1, h2⟩)
      · cases e : r.testBit m
        · simp [e] at h
        · simp only [e, cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
          exact ⟨m, by omega, e, by simp [digit, h]⟩
      · exact ⟨j, by omega, h1, by simp [digit, hj.ne, h2]⟩
    · rintro ⟨j, hj, h1, h2⟩
      by_cases e : j = m
      · subst e; left; simp only [digit, if_true] at h2; simp [h1, h2]
      · right; exact ⟨j, by omega, h1, by simpa [digit, e] using h2⟩

/-- `C` becomes the graph `R` after its labels are replaced by the digits of `code`. -/
def same (n C : ℕ) (R : ℕ → ℕ) (code : ℕ) : Bool :=
  Nat.beq (image (2 ^ n - 1) n code) (2 ^ n - 1) &&
    every n (fun i => Nat.beq (R (digit n code i)) (image (row C i) n code))

theorem same_sound {C : ℕ} {R : ℕ → ℕ} {code : ℕ} (h : same n C R code = true) {q : Fin n → E d}
    (hR : Shows R q) : ∃ f : Fin n → Fin n, Function.Injective f ∧ Shows (row C) (q ∘ f) := by
  simp only [same, Bool.and_eq_true] at h
  have hsurj : ∀ u < n, ∃ j < n, digit n code j = u := by
    intro u hu
    have := (image_bit (2^n-1) u n code).1 (by
      rw [Nat.eq_of_beq_eq_true h.1, Nat.testBit_two_pow_sub_one]; simpa using hu)
    obtain ⟨j, hj, -, e⟩ := this; exact ⟨j, hj, e⟩
  have hlt : ∀ j < n, digit n code j < n := by
    intro j hj
    have := (image_bit (2^n-1) (digit n code j) n code).2 ⟨j, hj, by
      rw [Nat.testBit_two_pow_sub_one]; simpa using hj, rfl⟩
    rw [Nat.eq_of_beq_eq_true h.1, Nat.testBit_two_pow_sub_one] at this
    simpa using this
  let f : Fin n → Fin n := fun j => ⟨digit n code j, hlt j j.2⟩
  have hf : Function.Injective f := Finite.injective_iff_surjective.2 fun u => by
    obtain ⟨j, hj, e⟩ := hsurj u u.2
    exact ⟨⟨j,hj⟩, Fin.ext e⟩
  refine ⟨f, hf, fun i j => ?_⟩
  have hi := Nat.eq_of_beq_eq_true (every_sound h.2 i i.2)
  have e : (row C i).testBit j = true ↔ (R (f i)).testBit (f j) = true := by
    change _ ↔ (R (digit n code i)).testBit (digit n code j) = true
    rw [hi, image_bit]
    constructor
    · intro hb; exact ⟨j, j.2, hb, rfl⟩
    · rintro ⟨u, hu, hb, e⟩
      have : (⟨u,hu⟩ : Fin n) = j := hf (Fin.ext e)
      rw [← this]; exact hb
  rw [e, hR (f i) (f j), hf.eq_iff]; rfl

/-! ## All attachments -/

/-- `f` holds for every choice of `r` labels of the list, added to `S`. -/
def each (f : ℕ → Bool) : List ℕ → ℕ → ℕ → Bool
  | _, 0, S => f S
  | [], _+1, _ => true
  | b :: bs, r+1, S => each f bs r (Nat.lor S (2 ^ b)) && each f bs (r+1) S

theorem each_sound {f : ℕ → Bool} {bs l : List ℕ} (h : l.Sublist bs) :
    ∀ S, each f bs l.length S = true → f (l.foldl (fun a b => a ||| 2 ^ b) S) = true := by
  induction h with
  | slnil => intro S hS; simpa [each] using hS
  | @cons l bs b h ih =>
    intro S hS
    cases l with
    | nil => simpa [each] using hS
    | cons a l => simp only [List.length_cons, each, Bool.and_eq_true] at hS ⊢
                  exact ih _ hS.2
  | @cons_cons l bs b h ih =>
    intro S hS
    simp only [List.length_cons, each, Bool.and_eq_true] at hS
    exact ih _ hS.1

theorem fold_bit (u : ℕ) : ∀ (l : List ℕ) (S : ℕ),
    (l.foldl (fun a b => a ||| 2 ^ b) S).testBit u = true ↔ S.testBit u = true ∨ u ∈ l
  | [], S => by simp
  | b :: l, S => by
    rw [List.foldl_cons, fold_bit u l, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    rw [eq_comm (a := b), or_assoc]

def size (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => (bif Nat.testBit r m then 1 else 0) + size r m

theorem size_eq (r : ℕ) : ∀ m, size r m = ((range m).filter fun j => r.testBit j = true).card
  | 0 => rfl
  | m+1 => by
    rw [size, size_eq r m, range_add_one, filter_insert]
    cases r.testBit m <;> simp [Nat.add_comm]

theorem size_far {R : ℕ → ℕ} {p : Fin n → E d} (h : Shows R p) (i : Fin n) :
    size (R i) n = far p i + 1 := by
  rw [size_eq]
  have : (range n).filter (fun j => (R i).testBit j = true) =
      (insert i (univ.filter fun j => 1 < dist (p i) (p j))).map Fin.valEmbedding := by
    ext u
    simp only [mem_filter, mem_range, mem_map, mem_insert, mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨hu, hb⟩
      exact ⟨⟨u,hu⟩, ((h i ⟨u,hu⟩).1 hb).imp Eq.symm id, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j.2, (h i j).2 (hj.imp Eq.symm id)⟩
  rw [this, card_map, card_insert_of_notMem (by simp), far]

/-- Labels with fewer than `r` noncontacts. -/
def free (n G r : ℕ) : List ℕ := (List.range n).filter fun v => Nat.ble (size (row G v) n) r

/-- A graph, its certificates, and the attachments found in the next list. -/
structure Entry where
  graph : ℕ
  dead : List ℕ
  found : List (ℕ × ℕ × ℕ)

/-- Every attachment of a label to `r` free labels is dead or in the list `M`. -/
def Entry.Ok (d n r : ℕ) (M : List ℕ) (e : Entry) : Prop :=
  (∀ v < n, row e.graph v < 2 ^ n) ∧
  ∀ l : List ℕ, l.Sublist (free n e.graph r) → l.length = r →
    Dead d (n+1) (attach n e.graph (l.foldl (fun a b => a ||| 2 ^ b) 0)) ∨
    ∃ C ∈ M, ∃ code,
      same (n+1) C (attach n e.graph (l.foldl (fun a b => a ||| 2 ^ b) 0)) code = true

theorem step {M : List ℕ} (D : ℕ → List Entry)
    (hL : ∀ r ≤ c, r ≤ k → r ≤ n → 2 * k ≤ r * (n+1) → Listed d n (k-r) r ((D r).map Entry.graph))
    (hD : ∀ r ≤ c, r ≤ k → r ≤ n → 2 * k ≤ r * (n+1) → ∀ e ∈ D r, e.Ok d n r M) :
    Listed d (n+1) k c M := by
  intro p hl hk hc
  obtain ⟨v, -, hv⟩ := exists_max_image univ (far p) univ_nonempty
  set r := far p v with hrdef
  have symm : ∀ i j, (1 < dist (p i) (p j) ↔ 1 < dist (p j) (p i)) := fun i j => by
    rw [dist_comm]
  have hrn : r ≤ n := by
    have : (univ.filter fun j => 1 < dist (p v) (p j)) ⊆ univ.erase v := by
      intro j hj; simp only [mem_filter] at hj
      exact mem_erase.2 ⟨by rintro rfl; simp at hj; linarith, mem_univ _⟩
    have := card_le_card this
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    exact this
  let q : Fin n → E d := p ∘ v.succAbove
  have hq : Layout q := Layout.comp hl Fin.succAbove_right_injective
  have hfar : ∀ i, far p (v.succAbove i) =
      far q i + if 1 < dist (p v) (p (v.succAbove i)) then 1 else 0 := by
    intro i
    unfold far
    rw [card_filter, card_filter, Fin.sum_univ_succAbove _ v, add_comm]
    congr 1
    rw [dist_comm]
  have hrs : r = ∑ i, if 1 < dist (p v) (p (v.succAbove i)) then 1 else 0 := by
    rw [hrdef]; unfold far
    rw [card_filter, Fin.sum_univ_succAbove _ v]; simp
  have hsum : ∑ i, far q i + r + r = 2 * k := by
    rw [← hk, Fin.sum_univ_succAbove _ v, sum_congr rfl fun i _ => hfar i, sum_add_distrib, ← hrs]
    omega
  have hkr : 2 * k ≤ r * (n+1) := by
    rw [← hk]
    refine (sum_le_card_nsmul _ _ r fun i _ => hv i (mem_univ _)).trans ?_
    simp [mul_comm]
  have hle : ∀ i, far q i ≤ r := fun i => by
    have := hv (v.succAbove i) (mem_univ _); rw [hfar] at this; omega
  obtain ⟨G, hG, f, hf, hS⟩ := hL r (hc v) (by omega) hrn hkr q hq (by omega) hle
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hG
  have hok := hD r (hc v) (by omega) hrn hkr e he
  have hwide : ∀ v < n, row e.graph v < 2 ^ n := hok.1
  let l := (List.range n).filter fun i => decide (∃ h : i < n, 1 < dist (p v) ((q ∘ f) ⟨i,h⟩))
  have hml : ∀ i : Fin n, i.1 ∈ l ↔ 1 < dist (p v) ((q ∘ f) i) := by
    intro i; simp [l]
  have hlen : l.length = r := by
    have h1 : l.toFinset.card = l.length :=
      List.toFinset_card_of_nodup (List.nodup_range.filter _)
    have h2 : l.toFinset = (univ.filter fun i : Fin n => 1 < dist (p v) ((q ∘ f) i)).map
        Fin.valEmbedding := by
      ext u
      simp only [List.mem_toFinset, mem_map, mem_filter, mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · intro hu
        have hu' : u < n := by simp [l] at hu; exact hu.1
        exact ⟨⟨u,hu'⟩, (hml ⟨u,hu'⟩).1 hu, rfl⟩
      · rintro ⟨i, hi, rfl⟩; exact (hml i).2 hi
    rw [← h1, h2, card_map, hrs, ← card_filter]
    have hb := Finite.injective_iff_bijective.1 hf
    refine card_bij (fun j _ => f j) (by simp [q]) (fun _ _ _ _ h => hf h) fun j hj => ?_
    obtain ⟨u, rfl⟩ := hb.2 j
    exact ⟨u, by simpa [q] using hj, rfl⟩
  have hsub : l.Sublist (free n e.graph r) := by
    have hll : l = (free n e.graph r).filter
        fun i => decide (∃ h : i < n, 1 < dist (p v) ((q ∘ f) ⟨i,h⟩)) := by
      unfold free
      rw [List.filter_filter]
      refine List.filter_congr fun i hi => ?_
      by_cases h : ∃ h : i < n, 1 < dist (p v) ((q ∘ f) ⟨i,h⟩)
      · rw [decide_eq_true h, Bool.true_and]
        obtain ⟨hi, h⟩ := h
        have a := size_far hS ⟨i,hi⟩
        rw [far_comp hf] at a
        have b := hv (v.succAbove (f ⟨i,hi⟩)) (mem_univ _)
        rw [hfar, if_pos (show 1 < dist (p v) (p (v.succAbove (f ⟨i,hi⟩))) from h)] at b
        have : size (row e.graph i) n ≤ r := by change size (row e.graph (⟨i,hi⟩ : Fin n)) n ≤ r; omega
        exact (Nat.ble_eq_true_of_le this).symm
      · rw [decide_eq_false h, Bool.false_and]
    rw [hll]; exact List.filter_sublist
  have hfin := hok.2 l hsub hlen
  set S := l.foldl (fun a b => a ||| 2 ^ b) 0 with hSdef
  have hbit : ∀ i : Fin n, S.testBit i = true ↔ 1 < dist (p v) ((q ∘ f) i) := by
    intro i; rw [hSdef, fold_bit]; simp [hml]
  have hSn : S < 2 ^ n := by
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rw [Bool.eq_false_iff]; intro h
    rw [hSdef, fold_bit] at h
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, l, List.mem_filter,
      List.mem_range] at h
    omega
  have hatt := shows_attach hS hwide hbit
  let g : Fin (n+1) → Fin (n+1) := Fin.snoc (v.succAbove ∘ f) v
  have hg : (Fin.snoc (q ∘ f) (p v) : Fin (n+1) → E d) = p ∘ g := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [g, q]
  have hgi : Function.Injective g := by
    intro i j
    refine Fin.lastCases ?_ (fun i => ?_) i <;> refine Fin.lastCases ?_ (fun j => ?_) j
    · simp
    · intro h; simp [g, eq_comm] at h; try exact absurd h (Fin.succAbove_ne _ _)
    · intro h; simp [g] at h; try exact absurd h (Fin.succAbove_ne _ _)
    · intro h; simp [g] at h; rw [hf h]
  rw [hg] at hatt
  rcases hfin with h | ⟨C, hM, code, h⟩
  · exact absurd hatt (h _ (Layout.comp hl hgi))
  · obtain ⟨u, hu, hsh⟩ := same_sound h hatt
    exact ⟨_, hM, g ∘ u, hgi.comp hu, hsh⟩

/-- A point touches the others, or is far from them. -/
theorem _root_.ContactProofs.Next.Layout.degree_far {p : Fin n → E d} (hl : Layout p) (i : Fin n) :
    degree (univ.image p) (p i) + far p i + 1 = n := by
  have h1 : degree (univ.image p) (p i) = (univ.filter fun j => dist (p i) (p j) = 1).card := by
    unfold degree
    rw [filter_image, card_image_of_injective _ hl.inj]
  have h2 : (univ : Finset (Fin n)) = insert i ((univ.filter fun j => dist (p i) (p j) = 1) ∪
      univ.filter fun j => 1 < dist (p i) (p j)) := by
    ext j
    simp only [mem_univ, mem_insert, mem_union, mem_filter, true_and, true_iff]
    by_cases e : j = i
    · exact Or.inl e
    · exact Or.inr ((hl.sep i j (Ne.symm e)).eq_or_lt.imp Eq.symm id)
  have h3 := congrArg card h2
  rw [card_insert_of_notMem (by simp), card_union_of_disjoint, card_univ, Fintype.card_fin,
    ← h1] at h3
  · unfold far; omega
  · rw [disjoint_left]; intro j hj hj'
    simp only [mem_filter] at hj hj'; linarith [hj.2, hj'.2]

/-- No set has fewer noncontacts than a known bound allows. -/
theorem listed_nil {m : ℕ} (hm : ∀ e ∈ contactCounts d n, e ≤ m) (h : m + k < n.choose 2) :
    Listed d n k c [] := by
  intro p hl hk _
  exfalso
  have hX := hm _ ⟨univ.image p, by rw [hl.size]; simp, hl.separated univ, rfl⟩
  have hh := Values.handshake (univ.image p)
  rw [sum_image fun a _ b _ h => hl.inj h] at hh
  have hd := fun i => hl.degree_far i
  have hs := sum_congr rfl fun i (_ : i ∈ univ) => hd i
  rw [sum_add_distrib, sum_add_distrib, hh, hk] at hs
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  rw [Nat.choose_two_right] at h
  have : n * (n-1) % 2 = 0 := Nat.even_iff.1 (Nat.even_mul_pred_self n)
  cases n with
  | zero => simp at h
  | succ n => simp at h this hs; ring_nf at h this hs; omega

end ContactProofs.Enum
