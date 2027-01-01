/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Recursion

/-! # Graphs packed in one number

Bit `32*i+j` of the number is set when `i = j` or `i`, `j` are adjacent. All definitions use
recursors and operations on numerals, so that the kernel evaluates them quickly. -/

open Classical Finset
namespace ContactProofs.Search

/-- `a ?& b` is `a && b`. -/
scoped notation:36 a " ?& " b:35 => @Bool.rec (fun _ => Bool) false b a
/-- `a ?| b` is `a || b`. -/
scoped notation:31 a " ?| " b:30 => @Bool.rec (fun _ => Bool) b true a

theorem and_iff (a b : Bool) : (a ?& b) = true ↔ a = true ∧ b = true := by cases a <;> simp
theorem or_iff (a b : Bool) : (a ?| b) = true ↔ a = true ∨ b = true := by cases a <;> simp

/-- `if c then a else b`. -/
def pick (c : Bool) (a b : Bool) : Bool := @Bool.rec (fun _ => Bool) b a c
theorem pick_true (a b : Bool) : pick true a b = a := rfl
theorem pick_false (a b : Bool) : pick false a b = b := rfl

/-- Evaluate `x` before `f`. -/
def force (x : ℕ) (f : ℕ → Bool) : Bool :=
  @Nat.rec (fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) x
theorem force_eq (x : ℕ) (f : ℕ → Bool) : force x f = f x := by cases x <;> rfl

def every (m : ℕ) (f : ℕ → Bool) : Bool :=
  @Nat.rec (fun _ => Bool) true (fun i ih => f i ?& ih) m

theorem every_sound {f : ℕ → Bool} : ∀ {m}, every m f = true → ∀ i < m, f i = true
  | m+1, h, i, hi => by
    obtain ⟨h1,h2⟩ := (and_iff _ _).mp (show (f m ?& every m f) = true from h)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h' | rfl
    · exact every_sound h2 i h'
    · exact h1

def any {α : Type} (l : List α) (f : α → Bool) : Bool :=
  @List.rec α (fun _ => Bool) false (fun a _ ih => f a ?| ih) l

theorem any_sound {α : Type} {f : α → Bool} : ∀ {l : List α}, any l f = true → ∃ a ∈ l, f a = true
  | [], h => by cases h
  | a :: l, h => by
    rcases (or_iff _ _).mp (show (f a ?| any l f) = true from h) with h | h
    · exact ⟨a,by simp,h⟩
    · obtain ⟨b,hb,h⟩ := any_sound h
      exact ⟨b,by simp [hb],h⟩

def all {α : Type} (l : List α) (f : α → Bool) : Bool :=
  @List.rec α (fun _ => Bool) true (fun a _ ih => f a ?& ih) l

theorem all_sound {α : Type} {f : α → Bool} : ∀ {l : List α}, all l f = true → ∀ a ∈ l, f a = true
  | [], _, a, ha => by cases ha
  | b :: l, h, a, ha => by
    obtain ⟨h1,h2⟩ := (and_iff _ _).mp (show (f b ?& all l f) = true from h)
    rcases List.mem_cons.mp ha with rfl | ha
    · exact h1
    · exact all_sound h2 a ha

theorem beq_iff (a b : ℕ) : Nat.beq a b = true ↔ a = b := by
  constructor
  · exact Nat.eq_of_beq_eq_true
  · rintro rfl; exact Nat.beq_refl a
theorem ble_iff (a b : ℕ) : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

/-! ### Bits -/

def tb (r j : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight r j) 1) 1

theorem tb_eq (r j : ℕ) : tb r j = Nat.testBit r j := by
  unfold tb Nat.testBit
  change Nat.beq (r >>> j &&& 1) 1 = (1 &&& r >>> j != 0)
  rw [Nat.and_comm, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (r >>> j) with h | h <;> rw [h] <;> rfl

def low (c : ℕ) : ℕ := Nat.land c 31
def high (c : ℕ) : ℕ := Nat.shiftRight c 5
theorem low_eq (c : ℕ) : low c = c % 32 := Nat.and_two_pow_sub_one_eq_mod c 5
theorem high_eq (c : ℕ) : high c = c / 32 := Nat.shiftRight_eq_div_pow c 5
theorem low_lt (c : ℕ) : low c < 32 := by rw [low_eq]; omega

def row (G i : ℕ) : ℕ := Nat.land (Nat.shiftRight G (Nat.shiftLeft i 5)) 4294967295

theorem row_bit (G i j : ℕ) : (row G i).testBit j = true ↔ j < 32 ∧ G.testBit (32*i+j) = true := by
  have h : row G i = (G >>> (32*i)) % 2^32 := by
    unfold row
    have : Nat.shiftLeft i 5 = 32*i := (Nat.shiftLeft_eq i 5).trans (by ring)
    rw [this]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
  rw [h,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp

theorem land_bit (a b j : ℕ) : (Nat.land a b).testBit j = true ↔
    a.testBit j = true ∧ b.testBit j = true := by
  change (a &&& b).testBit j = true ↔ _
  rw [Nat.testBit_and,Bool.and_eq_true]
theorem lor_bit (a b j : ℕ) : (Nat.lor a b).testBit j = true ↔
    a.testBit j = true ∨ b.testBit j = true := by
  change (a ||| b).testBit j = true ↔ _
  rw [Nat.testBit_or,Bool.or_eq_true]
theorem xor_bit (a b j : ℕ) : (Nat.xor a b).testBit j = true ↔
    ¬ (a.testBit j = true ↔ b.testBit j = true) := by
  change (a ^^^ b).testBit j = true ↔ _
  rw [Nat.testBit_xor]
  cases a.testBit j <;> cases b.testBit j <;> simp
theorem pow_bit (w j : ℕ) : (Nat.pow 2 w).testBit j = true ↔ j = w := by
  change (2^w).testBit j = true ↔ _
  rw [Nat.testBit_two_pow,decide_eq_true_eq,eq_comm]
theorem full_bit (n j : ℕ) : (Nat.pred (Nat.pow 2 n)).testBit j = true ↔ j < n := by
  change (2^n-1).testBit j = true ↔ _
  rw [Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem no_bit {x n : ℕ} (h : Nat.ble x (Nat.pred (Nat.pow 2 n)) = true) {j : ℕ}
    (hj : x.testBit j = true) : j < n := by
  rw [ble_iff] at h
  by_contra hn
  have h1 : x < 2^n := by
    have : 0 < 2^n := by positivity
    have h2 : Nat.pred (Nat.pow 2 n) = 2^n-1 := rfl
    omega
  have h3 : 2^n ≤ 2^j := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hn)
  rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h1 h3)] at hj
  cases hj

theorem zero_bit {x : ℕ} (h : Nat.beq x 0 = true) (j : ℕ) : ¬ x.testBit j = true := by
  rw [(beq_iff _ _).mp h]; simp

/-- The labels in a mask. -/
def bits (n Y : ℕ) : Finset (Fin n) := univ.filter fun i => Y.testBit i = true
theorem mem_bits {n Y : ℕ} {i : Fin n} : i ∈ bits n Y ↔ Y.testBit i = true := by simp [bits]

/-! ### Counting bits, four at a time -/

def pop (x K : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 0) (fun _ ih x =>
    Nat.add (Nat.land (Nat.shiftRight 0x4332322132212110 (Nat.shiftLeft (Nat.land x 15) 2)) 15)
      (ih (Nat.shiftRight x 4))) K x

theorem pop_eq : ∀ K x, pop x K = ((range (4*K)).filter fun j => x.testBit j = true).card
  | 0, x => by simp [pop]
  | K+1, x => by
    change Nat.land (Nat.shiftRight 0x4332322132212110 (Nat.shiftLeft (Nat.land x 15) 2)) 15 +
      pop (Nat.shiftRight x 4) K = _
    rw [pop_eq K]
    have h1 : ((range (4*(K+1))).filter fun j => x.testBit j = true) =
        ((range 4).filter fun j => (x % 16).testBit j = true) ∪
        ((range (4*K)).filter fun j => (Nat.shiftRight x 4).testBit j = true).map
          (addRightEmbedding 4) := by
      ext j
      simp only [mem_filter,mem_range,mem_union,mem_map,addRightEmbedding_apply]
      have h2 : ∀ i, (Nat.shiftRight x 4).testBit i = x.testBit (4+i) := fun i => by
        change (x >>> 4).testBit i = _
        rw [Nat.testBit_shiftRight]
      have h3 : (x % 16).testBit j = (decide (j < 4) && x.testBit j) :=
        Nat.testBit_mod_two_pow x 4 j
      constructor
      · rintro ⟨h4,h5⟩
        by_cases hj : j < 4
        · exact Or.inl ⟨hj,by rw [h3]; simp [hj,h5]⟩
        · exact Or.inr ⟨j-4,⟨by omega,by rw [h2]; convert h5 using 2; omega⟩,by omega⟩
      · rintro (⟨h4,h5⟩ | ⟨i,⟨h4,h5⟩,rfl⟩)
        · rw [h3] at h5
          exact ⟨by omega,by simpa [h4] using h5⟩
        · rw [h2] at h5
          exact ⟨by omega,by rwa [add_comm]⟩
    rw [h1,card_union_of_disjoint,card_map]
    · congr 1
      have h15 : Nat.land x 15 = x % 16 := Nat.and_two_pow_sub_one_eq_mod x 4
      rw [h15]
      have key : ∀ y < 16, Nat.land (Nat.shiftRight 0x4332322132212110 (Nat.shiftLeft y 2)) 15 =
          ((range 4).filter fun j => y.testBit j = true).card := by decide
      exact key _ (Nat.mod_lt _ (by norm_num))
    · rw [disjoint_left]
      intro j hj hj'
      simp only [mem_filter,mem_range,mem_map,addRightEmbedding_apply] at hj hj'
      obtain ⟨i,_,rfl⟩ := hj'
      omega

/-- Number of groups of four bits. -/
def fours (n : ℕ) : ℕ := Nat.shiftRight (Nat.add n 3) 2
theorem fours_le (n : ℕ) : n ≤ 4 * fours n := by
  have : fours n = (n+3)/4 := Nat.shiftRight_eq_div_pow (n+3) 2
  rw [this]; omega

theorem bits_card (n Y : ℕ) :
    (bits n Y).card = ((range n).filter fun j => Y.testBit j = true).card := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext j
  simp only [mem_map,mem_bits,Fin.valEmbedding_apply,mem_filter,mem_range]
  constructor
  · rintro ⟨i,hi,rfl⟩; exact ⟨i.2,hi⟩
  · rintro ⟨h1,h2⟩; exact ⟨⟨j,h1⟩,h2,rfl⟩

theorem bits_le_pop (n Y : ℕ) : (bits n Y).card ≤ pop Y (fours n) := by
  rw [bits_card,pop_eq]
  exact card_le_card (filter_subset_filter _ (range_mono (fours_le n)))

theorem bits_eq_pop {n Y : ℕ} (h : ∀ j, Y.testBit j = true → j < n) :
    (bits n Y).card = pop Y (fours n) := by
  rw [bits_card,pop_eq]
  congr 1
  ext j
  simp only [mem_filter,mem_range]
  exact ⟨fun ⟨h1,h2⟩ => ⟨by have := fours_le n; omega,h2⟩,fun ⟨_,h2⟩ => ⟨h j h2,h2⟩⟩

/-! ### Graphs -/

variable {n m r : ℕ}

/-- The number `G` describes the graph `g`. -/
def Draws (n G : ℕ) (g : SimpleGraph (Fin n)) : Prop :=
  ∀ i j : Fin n, G.testBit (32*i+j) = true ↔ i = j ∨ g.Adj i j

theorem Draws.row {G : ℕ} {g : SimpleGraph (Fin n)} (h : Draws n G g) (hn : n ≤ 32) (i j : Fin n) :
    (row G i).testBit j = true ↔ i = j ∨ g.Adj i j := by
  rw [row_bit,h i j]
  exact and_iff_right (lt_of_lt_of_le j.2 hn)

/-- A table of numbers. -/
inductive Tree
  | leaf (x : ℕ)
  | node (a b : Tree)

/-- Look up an entry, lowest digit first. -/
noncomputable def Tree.get (t : Tree) : ℕ → ℕ :=
  @Tree.rec (fun _ => ℕ → ℕ) (fun x _ => x)
    (fun _ _ ia ib k => @Bool.rec (fun _ => ℕ) (ia (Nat.shiftRight k 1)) (ib (Nat.shiftRight k 1))
      (Nat.beq (Nat.land k 1) 1)) t

/-- The graph is among the first `N` in the table, up to labels. -/
def Found (N : ℕ) (t : Tree) (g : SimpleGraph (Fin n)) : Prop :=
  ∃ k < N, ∃ e : Fin n ≃ Fin n, Draws n (t.get k) (g.comap e)

theorem Found.map {N : ℕ} {t : Tree} {g : SimpleGraph (Fin n)} {e : Fin n ≃ Fin n}
    (h : Found N t (g.comap e)) : Found N t g := by
  obtain ⟨k,hk,f,hf⟩ := h
  exact ⟨k,hk,f.trans e,hf⟩

/-! ### Relabeling -/

/-- Digit used for the label `j < m`. -/
def digit : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | m+1, code, j => if j = m then low code else digit m (high code) j

theorem digit_lt : ∀ m code j, digit m code j < 32
  | 0, _, _ => by simp [digit]
  | m+1, code, j => by
    unfold digit; split_ifs
    · exact low_lt _
    · exact digit_lt m _ _

/-- Union of the powers of two at the digits. -/
def cover (m : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih code => Nat.lor (Nat.pow 2 (low code)) (ih (high code))) m

theorem cover_bit (u : ℕ) : ∀ m code, (cover m code).testBit u = true ↔ ∃ j < m, digit m code j = u
  | 0, _ => by simp [cover]
  | m+1, code => by
    change (Nat.lor (Nat.pow 2 (low code)) (cover m (high code))).testBit u = true ↔ _
    rw [lor_bit,pow_bit,cover_bit u m]
    constructor
    · rintro (h | ⟨j,hj,h⟩)
      · exact ⟨m,by omega,by simp [digit,h]⟩
      · exact ⟨j,by omega,by simp [digit,hj.ne,h]⟩
    · rintro ⟨j,hj,h⟩
      by_cases e : j = m
      · subst e; left; simpa [digit,eq_comm] using h
      · right; exact ⟨j,by omega,by simpa [digit,e] using h⟩

/-- Bit `0` of 32 lanes of width 32. -/
def ones : ℕ := 0x0000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001

theorem ones_bit (q : ℕ) : ones.testBit q = true ↔ q % 32 = 0 ∧ q < 1024 := by
  by_cases h : q < 1024
  · have : ∀ q < 1024, ones.testBit q = true ↔ q % 32 = 0 := by decide +kernel
    simp [this q h, h]
  · have : ones < 2 ^ q := lt_of_lt_of_le (by decide +kernel)
      (Nat.pow_le_pow_right (by decide) (not_lt.1 h))
    simp [Nat.testBit_lt_two_pow this, h]

/-- Lane `i` is the image of row `i` of `C`. -/
def lanes (C m : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 0) (fun j ih code =>
    Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight C j) ones) (low code)) (ih (high code))) m

theorem lanes_bit (C i u : ℕ) (hi : i < 32) (hu : u < 32) : ∀ m ≤ 32, ∀ code,
    (lanes C m code).testBit (32*i+u) = true ↔
      ∃ j < m, C.testBit (32*i+j) = true ∧ digit m code j = u
  | 0, _, _ => by simp [lanes]
  | m+1, hm, code => by
    change (Nat.lor ((Nat.land (C >>> m) ones) <<< (low code))
      (lanes C m (high code))).testBit (32*i+u) = true ↔ _
    rw [lor_bit,lanes_bit C i u hi hu m (by omega)]
    have hd := low_lt code
    have first : ((Nat.land (C >>> m) ones) <<< (low code)).testBit (32*i+u) = true ↔
        C.testBit (32*i+m) = true ∧ low code = u := by
      rw [Nat.testBit_shiftLeft,Bool.and_eq_true,land_bit,Nat.testBit_shiftRight,ones_bit,
        decide_eq_true_eq]
      constructor
      · rintro ⟨h1,h2,h3,h4⟩
        have : 32*i+u-low code = 32*i := by omega
        rw [this,Nat.add_comm] at h2
        exact ⟨h2,by omega⟩
      · rintro ⟨h1,h2⟩
        have : 32*i+u-low code = 32*i := by omega
        rw [this]
        exact ⟨by omega,by rw [Nat.add_comm]; exact h1,by omega,by omega⟩
    rw [first]
    constructor
    · rintro (⟨h1,h2⟩ | ⟨j,hj,h1,h2⟩)
      · exact ⟨m,by omega,h1,by simp [digit,h2]⟩
      · exact ⟨j,by omega,h1,by simp [digit,hj.ne,h2]⟩
    · rintro ⟨j,hj,h1,h2⟩
      by_cases e : j = m
      · subst e; left; exact ⟨h1,by simpa [digit] using h2⟩
      · right; exact ⟨j,by omega,h1,by simpa [digit,e] using h2⟩

/-- Compare the rows of `R` at the digits of `code` with the lanes of `I`. -/
def rows (R I m : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => true) (fun i ih code =>
    Nat.beq (row R (low code)) (row I i) ?& ih (high code)) m

theorem rows_sound (R I : ℕ) : ∀ m code, rows R I m code = true →
    ∀ i < m, row R (digit m code i) = row I i
  | m+1, code, h, i, hi => by
    obtain ⟨h1,h2⟩ := (and_iff _ _).mp
      (show (Nat.beq (row R (low code)) (row I m) ?& rows R I m (high code)) = true from h)
    by_cases e : i = m
    · subst e; simpa [digit] using (beq_iff _ _).mp h1
    · simpa [digit,e] using rows_sound R I m _ h2 i (by omega)

/-- `C` is the graph `R` with other labels. -/
def same (n C R code : ℕ) : Bool :=
  Nat.beq (cover n code) (Nat.pred (Nat.pow 2 n)) ?&
    force (lanes C n code) fun I => rows R I n code

theorem same_sound (hn : n ≤ 32) {C R code : ℕ} (h : same n C R code = true)
    {g : SimpleGraph (Fin n)} (hR : Draws n R g) : ∃ e : Fin n ≃ Fin n, Draws n C (g.comap e) := by
  obtain ⟨h1,h2⟩ := (and_iff _ _).mp h
  rw [force_eq] at h2
  rw [beq_iff] at h1
  have hb (u : ℕ) : u < n ↔ ∃ j < n, digit n code j = u := by
    rw [← cover_bit,h1,full_bit]
  let f : Fin n → Fin n := fun j => ⟨digit n code j,(hb _).mpr ⟨j,j.2,rfl⟩⟩
  have hf : Function.Bijective f := Finite.surjective_iff_bijective.mp fun u => by
    obtain ⟨j,hj,e⟩ := (hb u).mp u.2
    exact ⟨⟨j,hj⟩,Fin.ext e⟩
  refine ⟨Equiv.ofBijective f hf,fun i j => ?_⟩
  have h3 := rows_sound _ _ _ _ h2 i i.2
  have h4 := lanes_bit C i (f j) (lt_of_lt_of_le i.2 hn) (digit_lt _ _ _) n hn code
  have h5 := hR.row hn (f i) (f j)
  change (row R (digit n code i)).testBit _ = true ↔ _ at h5
  rw [h3,row_bit,h4] at h5
  change _ ↔ i = j ∨ g.Adj (f i) (f j)
  rw [← hf.1.eq_iff,← h5]
  constructor
  · intro h
    exact ⟨digit_lt _ _ _,j,j.2,h,rfl⟩
  · rintro ⟨-,u,hu,h,e⟩
    have : (⟨u,hu⟩ : Fin n) = j := hf.1 (Fin.ext e)
    rw [← this]; exact h

end ContactProofs.Search
