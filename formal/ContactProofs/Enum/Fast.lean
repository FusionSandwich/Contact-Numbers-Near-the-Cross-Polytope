/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Low3

/-! # The same checks, written for the kernel

Recursors and operations on numerals are used directly. Every definition is proved equal to
the readable one. -/

namespace ContactProofs.Enum.Fast

variable {n : ℕ}

/-- `a ?& b` is `a && b`. -/
local notation:36 a " ?& " b:35 => @Bool.rec (fun _ => Bool) false b a
/-- `a ?| b` is `a || b`. -/
local notation:31 a " ?| " b:30 => @Bool.rec (fun _ => Bool) b true a

theorem and_eq (a b : Bool) : (a ?& b) = (a && b) := by cases a <;> rfl
theorem or_eq (a b : Bool) : (a ?| b) = (a || b) := by cases a <;> rfl

def tb (r j : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight r j) 1) 1

theorem tb_eq (r j : ℕ) : tb r j = Nat.testBit r j := by
  unfold tb Nat.testBit
  change Nat.beq (r >>> j &&& 1) 1 = (1 &&& r >>> j != 0)
  rw [Nat.and_comm, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (r >>> j) with h | h <;> rw [h] <;> rfl

theorem low (c : ℕ) : Nat.land c 15 = c % 16 := Nat.and_two_pow_sub_one_eq_mod c 4
theorem high (c : ℕ) : Nat.shiftRight c 4 = c / 16 := Nat.shiftRight_eq_div_pow c 4
theorem high8 (c : ℕ) : Nat.shiftRight c 8 = c / 256 := Nat.shiftRight_eq_div_pow c 8

def grow (n : ℕ) (R : ℕ → ℕ) (last : ℕ → Bool) (s : ℕ) : ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ Y => last Y) (fun _ ih code Y =>
    Nat.beq (Nat.land (R (Nat.land code 15)) Y) 0 ?&
    (tb (R (Nat.land code 15)) (Nat.land (Nat.shiftRight code 4) 15) ?&
    (Nat.blt (Nat.land code 15) n ?& (Nat.blt (Nat.land (Nat.shiftRight code 4) 15) n ?&
      ih (Nat.shiftRight code 8)
        (Nat.lor Y (Nat.pow 2 (Nat.land (Nat.shiftRight code 4) 15))))))) s

theorem grow_eq (R : ℕ → ℕ) (last : ℕ → Bool) : ∀ s code Y,
    grow n R last s code Y = Enum.grow n R last s code Y
  | 0, _, _ => rfl
  | s+1, code, Y => by
    have ih := grow_eq R last s
    change (_ ?& (_ ?& (_ ?& (_ ?& grow n R last s _ _)))) = _
    rw [ih]
    simp only [and_eq, tb_eq, low, high, high8, Enum.grow]
    change (_ && (_ && (_ && (_ && Enum.grow n R last s (code / 256) (Y ||| 2 ^ (code / 16 % 16)))))) = _
    ac_rfl

def every (m : ℕ) (f : ℕ → Bool) : Bool :=
  @Nat.rec (fun _ => Bool) true (fun i ih => f i ?& ih) m

theorem every_eq (f : ℕ → Bool) : ∀ m, every m f = Enum.every m f
  | 0 => rfl
  | m+1 => by
    change (f m ?& every m f) = _
    rw [every_eq f m, and_eq]; rfl

def any (l : List ℕ) (f : ℕ → Bool) : Bool :=
  @List.rec ℕ (fun _ => Bool) false (fun a _ ih => f a ?| ih) l

theorem any_eq (f : ℕ → Bool) : ∀ l, any l f = l.any f
  | [] => rfl
  | a :: l => by
    change (f a ?| any l f) = _
    rw [any_eq f l, or_eq]; rfl

def row (G i : ℕ) : ℕ := Nat.land (Nat.shiftRight G (Nat.shiftLeft i 4)) 65535

theorem row_eq (G i : ℕ) : row G i = Enum.row G i := by
  unfold row Enum.row
  have : Nat.shiftLeft i 4 = 16 * i := (Nat.shiftLeft_eq i 4).trans (by ring)
  rw [this]; exact Nat.and_two_pow_sub_one_eq_mod _ 16

/-- Bit `n` of row `v` is bit `v` of `S`. -/
def attach (n G S v : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
    (Nat.lor (row G v) (Nat.shiftLeft (Nat.land (Nat.shiftRight S v) 1) n))
    (Nat.lor S (Nat.pow 2 n)) (Nat.beq v n)

theorem attach_eq (n G S v : ℕ) : attach n G S v = Enum.attach n G S v := by
  unfold attach Enum.attach
  have h : Nat.shiftLeft (Nat.land (Nat.shiftRight S v) 1) n =
      bif Nat.testBit S v then 2 ^ n else 0 := by
    rw [← tb_eq, tb]
    have : Nat.land (Nat.shiftRight S v) 1 = S >>> v % 2 := by
      change S >>> v &&& 1 = _; rw [Nat.and_one_is_mod]
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one (S >>> v) with h | h <;> rw [h]
    · exact Nat.zero_shiftLeft n
    · exact Nat.one_shiftLeft n
  rw [h, row_eq]
  cases Nat.beq v n <;> rfl

/-- Powers of two at the digits of `code`. -/
def powers (m : ℕ) : ℕ → List ℕ :=
  @Nat.rec (fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ ih code => Nat.pow 2 (Nat.land code 15) :: ih (Nat.shiftRight code 4)) m

/-- Sum of the entries of the list at the bits of `r`, from bit `m-1` down. -/
def image (r : ℕ) (l : List ℕ) (m : ℕ) : ℕ :=
  @List.rec ℕ (fun _ => ℕ → ℕ) (fun _ => 0) (fun a _ ih m =>
    Nat.lor (@Bool.rec (fun _ => ℕ) 0 a (tb r (Nat.pred m))) (ih (Nat.pred m))) l m

theorem image_eq (r : ℕ) : ∀ m code, image r (powers m code) m = Enum.image r m code
  | 0, _ => rfl
  | m+1, code => by
    change Nat.lor (@Bool.rec (fun _ => ℕ) 0 (Nat.pow 2 (Nat.land code 15)) (tb r m))
      (image r (powers m (Nat.shiftRight code 4)) m) = _
    rw [image_eq r m, tb_eq, low, high]
    change _ = Nat.lor (bif Nat.testBit r m then 2 ^ (code % 16) else 0)
      (Enum.image r m (code / 16))
    cases Nat.testBit r m <;> rfl

/-! ### Images of all rows at once -/

/-- Bit `0` of sixteen lanes of width `16`. -/
def ones : ℕ := 0x0001000100010001000100010001000100010001000100010001000100010001

theorem ones_bit (q : ℕ) : ones.testBit q = true ↔ q % 16 = 0 ∧ q < 256 := by
  by_cases h : q < 256
  · have : ∀ q < 256, ones.testBit q = true ↔ q % 16 = 0 := by decide +kernel
    simp [this q h, h]
  · have : ones < 2 ^ q := lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) (not_lt.1 h))
    simp [Nat.testBit_lt_two_pow this, h]

/-- Lane `i` is the image of row `i` of `C`; `code` has the digits of labels `m-1,…,0`. -/
def lanes (C : ℕ) (m : ℕ) : ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ) (fun _ => 0) (fun j ih code =>
    Nat.lor (Nat.shiftLeft (Nat.land (Nat.shiftRight C j) ones) (Nat.land code 15))
      (ih (Nat.shiftRight code 4))) m

theorem lanes_bit (C i u : ℕ) (hi : i < 16) (hu : u < 16) : ∀ m ≤ 16, ∀ code,
    (lanes C m code).testBit (16 * i + u) = true ↔
      ∃ j < m, (Enum.row C i).testBit j = true ∧ digit m code j = u
  | 0, _, _ => by simp [lanes]
  | m+1, hm, code => by
    change (((C >>> m &&& ones) <<< (Nat.land code 15)) |||
      lanes C m (Nat.shiftRight code 4)).testBit (16 * i + u) = true ↔ _
    rw [low, high, Nat.testBit_or, Bool.or_eq_true, lanes_bit C i u hi hu m (by omega)]
    have hd : code % 16 < 16 := Nat.mod_lt _ (by decide)
    have first : ((C >>> m &&& ones) <<< (code % 16)).testBit (16 * i + u) = true ↔
        (Enum.row C i).testBit m = true ∧ code % 16 = u := by
      have hr : (Enum.row C i).testBit m = C.testBit (16 * i + m) := by
        change (C >>> (16 * i) % 2 ^ 16).testBit m = _
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]; simp [show m < 16 by omega]
      rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight, hr]
      simp only [Bool.and_eq_true, decide_eq_true_eq, ones_bit]
      constructor
      · rintro ⟨h1, h2, h3, h4⟩
        have : 16 * i + u - code % 16 = 16 * i := by omega
        rw [this, Nat.add_comm] at h2
        exact ⟨h2, by omega⟩
      · rintro ⟨h1, rfl⟩
        have : 16 * i + code % 16 - code % 16 = 16 * i := by omega
        rw [this]
        exact ⟨by omega, by rw [Nat.add_comm]; exact h1, by omega, by omega⟩
    rw [first]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨j, hj, h1, h2⟩)
      · exact ⟨m, by omega, h1, by simp [digit, h2]⟩
      · exact ⟨j, by omega, h1, by simp [digit, hj.ne, h2]⟩
    · rintro ⟨j, hj, h1, h2⟩
      by_cases e : j = m
      · subst e; left; exact ⟨h1, by simpa [digit] using h2⟩
      · right; exact ⟨j, by omega, h1, by simpa [digit, e] using h2⟩

theorem digit_lt : ∀ m code j, digit m code j < 16
  | 0, _, _ => by simp [digit]
  | m+1, code, j => by
    unfold digit; split_ifs
    · exact Nat.mod_lt _ (by decide)
    · exact digit_lt m _ _

theorem lanes_eq {C i m code : ℕ} (hi : i < 16) (hm : m ≤ 16) :
    row (lanes C m code) i = Enum.image (Enum.row C i) m code := by
  rw [row_eq]
  refine Nat.eq_of_testBit_eq fun u => Bool.eq_iff_iff.2 ?_
  rw [image_bit]
  change (lanes C m code >>> (16 * i) % 2 ^ 16).testBit u = true ↔ _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, h⟩; exact (lanes_bit C i u hi hu m hm code).1 h
  · rintro ⟨j, hj, h1, h2⟩
    have hu : u < 16 := h2 ▸ digit_lt m code j
    exact ⟨hu, (lanes_bit C i u hi hu m hm code).2 ⟨j, hj, h1, h2⟩⟩

/-- Compare the rows at the digits of `code` with the lanes of `I`. -/
def rows (R : ℕ → ℕ) (I : ℕ) (m : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun _ => true) (fun i ih code =>
    Nat.beq (R (Nat.land code 15)) (row I i) ?& ih (Nat.shiftRight code 4)) m

theorem rows_eq (R : ℕ → ℕ) {n C c : ℕ} (hn : n ≤ 16) : ∀ m ≤ n, ∀ code,
    rows R (lanes C n c) m code =
    Enum.every m fun i => Nat.beq (R (digit m code i)) (Enum.image (Enum.row C i) n c)
  | 0, _, _ => rfl
  | m+1, hm, code => by
    change (Nat.beq (R (Nat.land code 15)) (row (lanes C n c) m) ?&
      rows R (lanes C n c) m (Nat.shiftRight code 4)) = _
    rw [rows_eq R hn m (by omega), lanes_eq (by omega) hn, and_eq, low, high]
    have ev : ∀ {f g : ℕ → Bool} m, (∀ i < m, f i = g i) → Enum.every m f = Enum.every m g := by
      intro f g m
      induction m with
      | zero => intro _; rfl
      | succ m ih => intro h; unfold Enum.every; rw [h m (by omega), ih fun i hi => h i (by omega)]
    conv_rhs => unfold Enum.every
    congr 1
    · simp [digit]
    · exact ev m fun i hi => by simp [digit, hi.ne]

def same (n C : ℕ) (R : ℕ → ℕ) (code : ℕ) : Bool :=
  Nat.ble n 16 ?& (Nat.beq (image (Nat.pred (Nat.pow 2 n)) (powers n code) n)
    (Nat.pred (Nat.pow 2 n)) ?& rows R (lanes C n code) n code)

theorem same_sound (n C : ℕ) (R : ℕ → ℕ) (code : ℕ) (h : same n C R code = true) :
    Enum.same n C R code = true := by
  unfold same at h
  rw [and_eq, and_eq, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [rows_eq R (Nat.le_of_ble_eq_true h1) n le_rfl] at h3
  rw [image_eq] at h2
  unfold Enum.same
  rw [Bool.and_eq_true]; exact ⟨h2, h3⟩

def size (r m : ℕ) : ℕ :=
  @Nat.rec (fun _ => ℕ) 0 (fun i ih => Nat.add (Nat.land (Nat.shiftRight r i) 1) ih) m

theorem size_eq (r : ℕ) : ∀ m, size r m = Enum.size r m
  | 0 => rfl
  | m+1 => by
    change Nat.land (Nat.shiftRight r m) 1 + size r m = _
    rw [size_eq r m, Enum.size, ← tb_eq, tb]
    have : Nat.land (Nat.shiftRight r m) 1 = r >>> m % 2 := by
      change r >>> m &&& 1 = _; rw [Nat.and_one_is_mod]
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one (r >>> m) with h | h <;> rw [h] <;> rfl

def cuts (n : ℕ) (R : ℕ → ℕ) (Y t : ℕ) : ℕ → ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → ℕ → Bool) (fun _ rest => Nat.beq rest 0) (fun _ ih code rest =>
    every n (fun v => Nat.beq (Nat.land (Nat.shiftRight (Nat.land code 65535) v) 1) 0 ?|
      Nat.beq (Nat.lor (Nat.land (R v) Y) (Nat.land code 65535)) (Nat.land code 65535)) ?&
    ((Nat.beq (Nat.land code 65535) (Nat.pow 2 (Nat.land (Nat.shiftRight code 16) 15)) ?|
      (Nat.blt (Nat.land (Nat.shiftRight code 16) 15) n ?&
        ((Nat.beq (Nat.land (Nat.shiftRight Y (Nat.land (Nat.shiftRight code 16) 15)) 1) 0) ?&
        Nat.beq (Nat.land (R (Nat.land (Nat.shiftRight code 16) 15)) (Nat.land code 65535)) 0))) ?&
    ih (Nat.shiftRight code 20)
      (Nat.land rest (Nat.xor (Nat.pred (Nat.pow 2 n)) (Nat.land code 65535))))) t

theorem not_tb (r j : ℕ) : Nat.beq (Nat.land (Nat.shiftRight r j) 1) 0 = !Nat.testBit r j := by
  rw [← tb_eq, tb]
  have : Nat.land (Nat.shiftRight r j) 1 = r >>> j % 2 := by
    change r >>> j &&& 1 = _; rw [Nat.and_one_is_mod]
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one (r >>> j) with h | h <;> rw [h] <;> rfl

theorem cuts_eq (R : ℕ → ℕ) (Y : ℕ) : ∀ t code rest,
    cuts n R Y t code rest = Enum.cuts n R Y t code rest
  | 0, _, _ => rfl
  | t+1, code, rest => by
    have h16 : Nat.shiftRight code 16 = code / 65536 := Nat.shiftRight_eq_div_pow code 16
    have h20 : Nat.shiftRight code 20 = code / 1048576 := Nat.shiftRight_eq_div_pow code 20
    have h65 : Nat.land code 65535 = code % 65536 := Nat.and_two_pow_sub_one_eq_mod code 16
    change (_ ?& (_ ?& cuts n R Y t _ _)) = _
    rw [cuts_eq R Y t]
    simp only [and_eq, or_eq, low, h16, h20, h65, every_eq, not_tb]
    rfl

def start (n : ℕ) (R : ℕ → ℕ) (last : ℕ → Bool) (s code : ℕ) : Bool :=
  Nat.blt (Nat.land code 15) (Nat.land (Nat.shiftRight code 4) 15) ?&
  (Nat.blt (Nat.land (Nat.shiftRight code 4) 15) (Nat.land (Nat.shiftRight code 8) 15) ?&
  (Nat.blt (Nat.land (Nat.shiftRight code 8) 15) n ?&
    grow n R last s (Nat.shiftRight code 12)
      (Nat.lor (Nat.lor (Nat.pow 2 (Nat.land code 15))
        (Nat.pow 2 (Nat.land (Nat.shiftRight code 4) 15)))
        (Nat.pow 2 (Nat.land (Nat.shiftRight code 8) 15)))))

theorem start_eq (R : ℕ → ℕ) (last : ℕ → Bool) (s code : ℕ) :
    start n R last s code = Enum.start n R last s code := by
  have h12 : Nat.shiftRight code 12 = code / 4096 := Nat.shiftRight_eq_div_pow code 12
  unfold start
  rw [grow_eq]
  simp only [and_eq, low, high, high8, h12]
  rfl

def refute (d n : ℕ) (R : ℕ → ℕ) (code : ℕ) : Bool :=
  @Nat.rec (fun _ => Bool) (start n R (fun _ => true) d (Nat.shiftRight code 4))
    (fun t _ => start n R (fun Y => cuts n R Y t
      (Nat.shiftRight code (Nat.add 8 (Nat.shiftLeft d 3))) Y) (Nat.pred d)
        (Nat.shiftRight code 4)) (Nat.land code 15)

theorem refute_eq (d n : ℕ) (R : ℕ → ℕ) (code : ℕ) :
    refute d n R code = Enum.refute d n R code := by
  have hs : Nat.shiftRight code (Nat.add 8 (Nat.shiftLeft d 3)) =
      code / 16 / 16 ^ (2 * d + 1) := by
    have : Nat.add 8 (Nat.shiftLeft d 3) = 4 * (2 * d + 2) := by
      change 8 + d <<< 3 = _; rw [Nat.shiftLeft_eq]; ring
    rw [this]
    refine (Nat.shiftRight_eq_div_pow code _).trans ?_
    rw [Nat.div_div_eq_div_mul, pow_mul]; congr 1; norm_num; ring
  unfold refute Enum.refute
  rw [low]
  cases code % 16 with
  | zero => simp only [start_eq, high]; rfl
  | succ t => simp only [start_eq, high, cuts_eq, hs]; rfl

def triple (n : ℕ) (R : ℕ → ℕ) (code : ℕ) : Bool :=
  Nat.blt (Nat.land code 15) (Nat.land (Nat.shiftRight code 4) 15) ?&
  (Nat.blt (Nat.land (Nat.shiftRight code 4) 15) (Nat.land (Nat.shiftRight code 8) 15) ?&
  (Nat.blt (Nat.land (Nat.shiftRight code 8) 15) n ?&
  (Nat.blt (Nat.land (Nat.shiftRight code 12) 15) (Nat.land (Nat.shiftRight code 16) 15) ?&
  (Nat.blt (Nat.land (Nat.shiftRight code 16) 15) (Nat.land (Nat.shiftRight code 20) 15) ?&
  (Nat.blt (Nat.land (Nat.shiftRight code 20) 15) n ?&
  every 3 fun i => every 3 fun j => Nat.beq (Nat.land (Nat.shiftRight
    (R (Nat.land (Nat.shiftRight code (Nat.add 12 (Nat.shiftLeft i 2))) 15))
    (Nat.land (Nat.shiftRight code (Nat.shiftLeft j 2)) 15)) 1) 0)))))

theorem triple_eq (n : ℕ) (R : ℕ → ℕ) (code : ℕ) :
    triple n R code = Enum.triple n R code := by
  have h12 : Nat.shiftRight code 12 = code / 4096 := Nat.shiftRight_eq_div_pow code 12
  have h16 : Nat.shiftRight code 16 = code / 65536 := Nat.shiftRight_eq_div_pow code 16
  have h20 : Nat.shiftRight code 20 = code / 1048576 := Nat.shiftRight_eq_div_pow code 20
  have hj : ∀ j, Nat.shiftRight code (Nat.shiftLeft j 2) = code / 16 ^ j := by
    intro j
    have : Nat.shiftLeft j 2 = 4 * j := (Nat.shiftLeft_eq j 2).trans (by ring)
    rw [this]; refine (Nat.shiftRight_eq_div_pow code _).trans ?_; rw [pow_mul]; rfl
  have hi : ∀ i, Nat.shiftRight code (Nat.add 12 (Nat.shiftLeft i 2)) = code / 16 ^ (3 + i) := by
    intro i
    have : Nat.add 12 (Nat.shiftLeft i 2) = 4 * (3 + i) := by
      change 12 + i <<< 2 = _; rw [Nat.shiftLeft_eq]; ring
    rw [this]; refine (Nat.shiftRight_eq_div_pow code _).trans ?_; rw [pow_mul]; rfl
  unfold triple
  simp only [and_eq, low, high, high8, h12, h16, h20, every_eq, not_tb, hj, hi]
  rfl

/-- The three rows miss the three labels. This is tested first. -/
def quick (R : ℕ → ℕ) (code : ℕ) : Bool :=
  (fun Y => Nat.beq (Nat.land (R (Nat.land (Nat.shiftRight code 12) 15)) Y) 0 ?&
    (Nat.beq (Nat.land (R (Nat.land (Nat.shiftRight code 16) 15)) Y) 0 ?&
      Nat.beq (Nat.land (R (Nat.land (Nat.shiftRight code 20) 15)) Y) 0))
    (Nat.lor (Nat.lor (Nat.pow 2 (Nat.land code 15))
      (Nat.pow 2 (Nat.land (Nat.shiftRight code 4) 15)))
      (Nat.pow 2 (Nat.land (Nat.shiftRight code 8) 15)))

def refute3 (n : ℕ) (R : ℕ → ℕ) (code : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (refute 3 n R code) (quick R (Nat.shiftRight code 4) ?& triple n R (Nat.shiftRight code 4))
    (Nat.beq (Nat.land code 15) 15)

theorem refute3_eq (n : ℕ) (R : ℕ → ℕ) (code : ℕ) (h : refute3 n R code = true) :
    Enum.refute3 n R code = true := by
  unfold refute3 at h
  unfold Enum.refute3
  rw [refute_eq, triple_eq, low, high, and_eq] at h
  cases e : Nat.beq (code % 16) 15 with
  | false => rw [e] at h; exact h
  | true => rw [e] at h; exact (Bool.and_eq_true _ _ ▸ h : _ ∧ _).2

theorem refute_imp (d n : ℕ) (R : ℕ → ℕ) (code : ℕ) (h : refute d n R code = true) :
    Enum.refute d n R code = true := refute_eq d n R code ▸ h

def each (f : ℕ → Bool) (l : List ℕ) : ℕ → ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → ℕ → Bool)
    (fun r S => @Nat.rec (fun _ => Bool) (f S) (fun _ _ => true) r)
    (fun b _ ih r S => @Nat.rec (fun _ => Bool) (f S)
      (fun r _ => ih r (Nat.lor S (Nat.pow 2 b)) ?& ih (Nat.succ r) S) r) l

theorem each_eq (f : ℕ → Bool) : ∀ l r S, each f l r S = Enum.each f l r S
  | [], 0, _ => rfl
  | [], _+1, _ => rfl
  | _ :: _, 0, _ => rfl
  | b :: l, r+1, S => by
    change (each f l r _ ?& each f l (r+1) S) = _
    rw [each_eq f l, each_eq f l, and_eq]; rfl

def free (n G r : ℕ) : List ℕ :=
  @Nat.rec (fun _ => List ℕ → List ℕ) (fun l => l) (fun v ih l =>
    ih (@Bool.rec (fun _ => List ℕ) l (v :: l) (Nat.ble (size (row G v) n) r))) n []

theorem free_eq (n G r : ℕ) : free n G r = Enum.free n G r := by
  have h : ∀ m l, @Nat.rec (fun _ => List ℕ → List ℕ) (fun l => l) (fun v ih l =>
      ih (@Bool.rec (fun _ => List ℕ) l (v :: l) (Nat.ble (size (row G v) n) r))) m l =
      ((List.range m).filter fun v => Nat.ble (Enum.size (Enum.row G v) n) r) ++ l := by
    intro m
    induction m with
    | zero => intro l; rfl
    | succ m ih =>
      intro l
      refine (ih _).trans ?_
      rw [size_eq, row_eq, List.range_succ, List.filter_append, List.append_assoc]
      congr 1
      cases h : Nat.ble (Enum.size (Enum.row G m) n) r <;> simp [h]
  refine (h n []).trans (by rw [List.append_nil]; rfl)

/-- Entry `i` of a list. -/
def nth {α : Type} (z : α) (l : List α) : ℕ → α :=
  @List.rec α (fun _ => ℕ → α) (fun _ => z) (fun a _ ih i => @Nat.rec (fun _ => α) a
    (fun i _ => ih i) i) l

theorem nth_mem {α : Type} (z : α) : ∀ (l : List α) (i : ℕ), nth z l i = z ∨ nth z l i ∈ l
  | [], _ => Or.inl rfl
  | a :: l, 0 => Or.inr List.mem_cons_self
  | a :: l, i+1 => (nth_mem z l i).imp id (List.mem_cons_of_mem a)

/-- The list `M` comes in pieces of sixteen, and `t.2.1` is the position of the graph. The
found attachments are checked first; the others need a certificate. -/
def found (n G : ℕ) (M : List (List ℕ)) (l : List (ℕ × ℕ × ℕ)) (S : ℕ) : Bool :=
  @List.rec (ℕ × ℕ × ℕ) (fun _ => Bool) false (fun t _ ih =>
    @Bool.rec (fun _ => Bool) ih
      ((fun C => Nat.blt 0 C ?& same (Nat.succ n) C (attach n G S) t.2.2)
        (nth 0 (nth [] M (Nat.shiftRight t.2.1 4)) (Nat.land t.2.1 15)))
      (Nat.beq t.1 S)) l

theorem found_sound {n G : ℕ} {M : List (List ℕ)} {l : List (ℕ × ℕ × ℕ)} {S : ℕ}
    (h : found n G M l S = true) :
    ∃ C ∈ M.flatten, ∃ code, Enum.same (n+1) C (Enum.attach n G S) code = true := by
  have ha : attach n G S = Enum.attach n G S := funext fun v => attach_eq n G S v
  induction l with
  | nil => exact Bool.noConfusion h
  | cons t l ih =>
    change @Bool.rec (fun _ => Bool) (found n G M l S)
      (Nat.blt 0 (nth 0 (nth [] M (Nat.shiftRight t.2.1 4)) (Nat.land t.2.1 15)) ?&
        same (n+1) (nth 0 (nth [] M (Nat.shiftRight t.2.1 4)) (Nat.land t.2.1 15))
        (attach n G S) t.2.2) (Nat.beq t.1 S) = true at h
    cases e : Nat.beq t.1 S with
    | false =>
      rw [e] at h; exact ih h
    | true =>
      rw [e] at h
      replace h : (_ ?& _) = true := h
      rw [and_eq, Bool.and_eq_true] at h
      refine ⟨_, ?_, _, ha ▸ same_sound _ _ _ _ h.2⟩
      rcases nth_mem 0 (nth [] M (Nat.shiftRight t.2.1 4)) (Nat.land t.2.1 15) with h' | h'
      · rw [h'] at h; exact absurd h.1 (by decide)
      · rcases nth_mem [] M (Nat.shiftRight t.2.1 4) with h2 | h2
        · rw [h2] at h'; exact absurd h' List.not_mem_nil
        · exact List.mem_flatten.2 ⟨_, h2, h'⟩

def ok (refuted : (ℕ → ℕ) → ℕ → Bool) (n r : ℕ) (M : List (List ℕ)) (e : Entry) : Bool :=
  every n (fun v => Nat.blt (row e.graph v) (Nat.pow 2 n)) ?&
  each (fun S => found n e.graph M e.found S ?|
    any e.dead (fun code => refuted (attach n e.graph S) code)) (free n e.graph r) r 0

def all (refuted : (ℕ → ℕ) → ℕ → Bool) (n r : ℕ) (M : List (List ℕ)) (l : List Entry) : Bool :=
  @List.rec Entry (fun _ => Bool) true (fun e _ ih => ok refuted n r M e ?& ih) l

theorem ok_sound {f : (ℕ → ℕ) → ℕ → Bool} {d n r : ℕ}
    (hf : ∀ R c, f R c = true → Dead d (n+1) R) {M : List (List ℕ)}
    {e : Entry} (h : ok f n r M e = true) : e.Ok d n r M.flatten := by
  unfold ok at h
  rw [and_eq, Bool.and_eq_true, every_eq, each_eq, free_eq] at h
  refine ⟨fun v hv => ?_, fun l hl hr => ?_⟩
  · have := every_sound h.1 v hv
    rw [row_eq] at this; exact Nat.le_of_ble_eq_true this
  · have hS := each_sound hl 0 (by rw [hr]; exact h.2)
    generalize l.foldl (fun a b => a ||| 2 ^ b) 0 = S at hS ⊢
    rw [or_eq, Bool.or_eq_true, any_eq] at hS
    rcases hS with hS | hS
    · exact Or.inr (found_sound hS)
    · left
      obtain ⟨c, -, h⟩ := List.any_eq_true.1 hS
      have := hf _ _ h
      rwa [show attach n e.graph S = Enum.attach n e.graph S from
        funext fun v => attach_eq n e.graph S v] at this

theorem all_sound {f : (ℕ → ℕ) → ℕ → Bool} {d n r : ℕ}
    (hf : ∀ R c, f R c = true → Dead d (n+1) R) {M : List (List ℕ)} :
    ∀ {l : List Entry}, all f n r M l = true → ∀ e ∈ l, e.Ok d n r M.flatten
  | [], _ => by simp
  | e :: l, h => by
    replace h : (ok f n r M e ?& all f n r M l) = true := h
    rw [and_eq, Bool.and_eq_true] at h
    intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact ok_sound hf h.1
    · exact all_sound hf h.2 u hu

theorem refute3_sound (n : ℕ) (R : ℕ → ℕ) (code : ℕ) (h : refute3 n R code = true) :
    Dead 3 n R := Enum.refute3_sound (refute3_eq n R code h)

theorem refute_sound {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (R : ℕ → ℕ) (code : ℕ)
    (h : refute d n R code = true) : Dead d n R := Enum.refute_sound hd (refute_imp d n R code h)

def names (l : List Entry) : List ℕ → Bool :=
  @List.rec Entry (fun _ => List ℕ → Bool)
    (fun m => @List.rec ℕ (fun _ => Bool) true (fun _ _ _ => false) m)
    (fun e _ ih m => @List.rec ℕ (fun _ => Bool) false (fun a m _ => Nat.beq e.graph a ?& ih m) m) l

theorem names_sound : ∀ {l : List Entry} {m : List ℕ}, names l m = true → l.map Entry.graph = m
  | [], [], _ => rfl
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h
  | e :: l, a :: m, h => by
    replace h : (Nat.beq e.graph a ?& names l m) = true := h
    rw [and_eq, Bool.and_eq_true] at h
    rw [List.map_cons, names_sound h.2, Nat.eq_of_beq_eq_true h.1]

/-- Evaluate `b` as the argument of a recursor. -/
theorem of_rec {b : Bool} (h : @Bool.rec (fun _ => Prop) False True b) : b = true := by
  cases b
  · exact h.elim
  · rfl

open Lean Elab Command in
/-- `checked t : b` adds the theorem `t : b = true` with the proof `Eq.refl true`, which is
left to the kernel. -/
elab "checked " t:ident " : " b:ident : command => do
  let c ← liftCoreM <| realizeGlobalConstNoOverload b
  let name := (← getCurrNamespace) ++ t.getId
  liftCoreM <| addDecl <| .thmDecl {
    name, levelParams := []
    type := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) (mkConst c) (mkConst ``true)
    value := mkApp2 (mkConst ``of_rec) (mkConst c) (mkConst ``True.intro) }

end ContactProofs.Enum.Fast
