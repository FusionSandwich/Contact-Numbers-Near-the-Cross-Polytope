/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Chart4

/-! # Certificates from weight rules in dimension four

A state records, for each pair, which of the cases "below one", "one", "above one" are excluded.
Each step of a certificate applies one rule. The digits of a step are read from the low end:
the number of the rule, then the labels. -/

open Finset
namespace ContactProofs.Enum
open Next

variable {n : ℕ}

/-! ## The checker -/

/-- Digit `i` of `t`. -/
def dig (t i : ℕ) : ℕ := Nat.land (Nat.shiftRight t (Nat.mul 4 i)) 15

/-- The labels `a`, `b` touch. -/
def con (n : ℕ) (R : ℕ → ℕ) (a b : ℕ) : Bool :=
  Nat.blt a n && (Nat.blt b n && (!(Nat.beq a b) && !(Fast.tb (R a) b)))

/-- The place of a pair in the state. -/
def place (a b : ℕ) : ℕ := Nat.mul 4 (Nat.add a (Nat.mul 16 b))

/-- Case `k` is excluded for `a`, `b`. -/
def bar (S a b k : ℕ) : Bool := Fast.tb S (Nat.add (place a b) k)

def off (n : ℕ) (R : ℕ → ℕ) (S a b k : ℕ) : Bool := con n R a b || bar S a b k

/-- Exclude the cases in `m`. -/
def mark (S a b m : ℕ) : ℕ :=
  Nat.lor S (Nat.lor (Nat.shiftLeft m (place a b)) (Nat.shiftLeft m (place b a)))

def neq (a b : ℕ) : Bool := !(Nat.beq a b)

def noHeavy (n : ℕ) (R : ℕ → ℕ) (S x y z t : ℕ) : Bool := off n R S x y 2 || off n R S z t 2

def noUnit (n : ℕ) (R : ℕ → ℕ) (S x y z t : ℕ) : Bool :=
  off n R S x y 1 || off n R S z t 1 || !(con n R x z) || !(con n R x t) || !(con n R y z) ||
    !(con n R y t)

/-- Three labels with four common contacts. -/
def isBlock (n : ℕ) (R : ℕ → ℕ) (u v w x y z t : ℕ) : Bool :=
  neq u v && neq u w && neq v w && neq x y && neq x z && neq x t && neq y z && neq y t && neq z t &&
  con n R u x && con n R u y && con n R u z && con n R u t &&
  con n R v x && con n R v y && con n R v z && con n R v t &&
  con n R w x && con n R w y && con n R w z && con n R w t

/-- Two touching labels with four common contacts. -/
def isTrace (n : ℕ) (R : ℕ → ℕ) (o u a b c d : ℕ) : Bool :=
  con n R o u && neq a b && neq a c && neq a d && neq b c && neq b d && neq c d &&
  con n R o a && con n R o b && con n R o c && con n R o d &&
  con n R u a && con n R u b && con n R u c && con n R u d

def among (a b c d x : ℕ) : Bool := Nat.beq x a || Nat.beq x b || Nat.beq x c || Nat.beq x d

/-- The labels `x,y,z` show that the four labels have no signs. -/
def witness (n : ℕ) (R : ℕ → ℕ) (S x y z : ℕ) : Bool :=
  neq x y && neq y z &&
  cond (Nat.beq x z) (!(con n R x y) && bar S x y 1)
    (con n R x z && ((!(con n R x y) && !(con n R y z)) || (con n R x y && con n R y z)))

def markFar (n : ℕ) (R : ℕ → ℕ) (S a b : ℕ) : ℕ := cond (con n R a b) S (mark S a b 5)

def isClique (n : ℕ) (R : ℕ → ℕ) (a b c d e : ℕ) : Bool :=
  con n R a b && con n R a c && con n R a d && con n R a e && con n R b c && con n R b d &&
  con n R b e && con n R c d && con n R c e && con n R d e

def new (a b c d e x : ℕ) : Bool := neq x a && neq x b && neq x c && neq x d && neq x e

def isPattern (n : ℕ) (R : ℕ → ℕ) (q a b c d e x y z u : ℕ) : Bool :=
  isClique n R a b c d e && new a b c d e x && new a b c d e y && new a b c d e z &&
  con n R x a && con n R x b && con n R x c && con n R x d &&
  cond (Nat.beq q 0) (new a b c d e u && con n R y a && con n R y b && con n R y c &&
      con n R z a && con n R z d && con n R z e && con n R u a && con n R u e &&
      con n R x y && con n R y u && con n R z u)
  (cond (Nat.beq q 1) (new a b c d e u && con n R y a && con n R y b && con n R y e &&
      con n R z a && con n R z b && con n R u a && con n R u c &&
      con n R x z && con n R x u && con n R y z && con n R y u && con n R z u)
  (cond (Nat.beq q 2) (con n R y a && con n R y b && con n R y c && con n R y e &&
      con n R z a && con n R z b && con n R z c && con n R x z && con n R y z)
    (new a b c d e u && con n R y a && con n R y b && con n R y c &&
      con n R z a && con n R z b && con n R z e && con n R u a && con n R u d && con n R u e &&
      con n R x y && con n R y z && con n R z u)))

/-! The eight rules. -/

def ruleLight (n : ℕ) (R : ℕ → ℕ) (f : ℕ → Bool) (S a b : ℕ) : Bool :=
  (Nat.blt a n && Nat.blt b n &&
      Nat.blt 4 (misses n R (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b))) &&
      f (mark S a b 4))

def ruleDiag (n : ℕ) (R : ℕ → ℕ) (f : ℕ → Bool) (S a b c d : ℕ) : Bool :=
  (con n R a c && con n R a d && con n R b c &&
      con n R b d && bar S a b 0 &&
      f (mark S c d (cond (bar S a b 1) 6 4)))

def ruleHeavy (n : ℕ) (R : ℕ → ℕ) (f : ℕ → Bool) (S a b c d e g i : ℕ) : Bool :=
  (isBlock n R a b c d e g i &&
      noUnit n R S d e g i &&
      noHeavy n R S d g e i && noUnit n R S d g e i &&
      noHeavy n R S d i e g && noUnit n R S d i e g &&
      f (mark (mark S d e 3) g i 3))

def ruleUnit (n : ℕ) (R : ℕ → ℕ) (f : ℕ → Bool) (S a b c d e g i : ℕ) : Bool :=
  (isBlock n R a b c d e g i &&
      noHeavy n R S d e g i &&
      noHeavy n R S d g e i && noUnit n R S d g e i &&
      noHeavy n R S d i e g && noUnit n R S d i e g &&
      f (mark (mark S d e 5) g i 5))

def ruleTr (n : ℕ) (R : ℕ → ℕ) (f : ℕ → Bool) (S a b c d e g i j k : ℕ) : Bool :=
  (isTrace n R a b c d e g &&
      off n R S c e 2 && off n R S c g 2 && off n R S d e 2 &&
      off n R S d g 2 && off n R S e g 2 &&
      among c d e g i &&
      among c d e g j &&
      among c d e g k &&
      witness n R S i j k && f (mark S c d 3))

def ruleDead (n : ℕ) (R : ℕ → ℕ) (a b c d e g i j : ℕ) : Bool :=
  (isBlock n R a b c d e g i &&
      con n R j d && con n R j e && con n R j g &&
      !(con n R j i))

def ruleOnes (n : ℕ) (R : ℕ → ℕ) (f : ℕ → Bool) (S a b c d e g : ℕ) : Bool :=
  (isTrace n R a b c d e g &&
      off n R S c d 2 &&
      off n R S c e 2 && off n R S c g 2 && off n R S d e 2 &&
      off n R S d g 2 && off n R S e g 2 &&
      f (markFar n R (markFar n R (markFar n R (markFar n R (markFar n R (markFar n R S
        c d) c e) c g) d e)
        d g) e g))

def ruleNone (n : ℕ) (R : ℕ → ℕ) (S a b : ℕ) : Bool :=
  (Nat.blt a n && Nat.blt b n && bar S a b 0 &&
      off n R S a b 1 && off n R S a b 2)

/-- One step. -/
def act (n : ℕ) (R : ℕ → ℕ) (f : ℕ → Bool) (S t : ℕ) : Bool :=
  cond (Nat.beq (dig t 0) 1) (ruleLight n R f S (dig t 1) (dig t 2)) <|
  cond (Nat.beq (dig t 0) 2) (ruleDiag n R f S (dig t 1) (dig t 2) (dig t 3) (dig t 4)) <|
  cond (Nat.beq (dig t 0) 3) (ruleHeavy n R f S (dig t 1) (dig t 2) (dig t 3) (dig t 4) (dig t 5) (dig t 6) (dig t 7)) <|
  cond (Nat.beq (dig t 0) 4) (ruleUnit n R f S (dig t 1) (dig t 2) (dig t 3) (dig t 4) (dig t 5) (dig t 6) (dig t 7)) <|
  cond (Nat.beq (dig t 0) 5) (ruleTr n R f S (dig t 1) (dig t 2) (dig t 3) (dig t 4) (dig t 5) (dig t 6) (dig t 7) (dig t 8) (dig t 9)) <|
  cond (Nat.beq (dig t 0) 6) (ruleDead n R (dig t 1) (dig t 2) (dig t 3) (dig t 4) (dig t 5) (dig t 6) (dig t 7) (dig t 8)) <|
  cond (Nat.beq (dig t 0) 7) (ruleOnes n R f S (dig t 1) (dig t 2) (dig t 3) (dig t 4) (dig t 5) (dig t 6)) <|
  cond (Nat.beq (dig t 0) 8) (ruleNone n R S (dig t 1) (dig t 2)) <|
    isPattern n R (dig t 1) (dig t 2) (dig t 3) (dig t 4) (dig t 5) (dig t 6) (dig t 7) (dig t 8) (dig t 9) (dig t 10)

/-- All steps. An empty list proves nothing. -/
def run (n : ℕ) (R : ℕ → ℕ) (l : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun _ => false) (fun t _ ih S => act n R ih S t) l

/-! ## Soundness -/

section
variable {R : ℕ → ℕ} {p : Fin n → E 4}

/-- The state holds for `p`. -/
def Inv (p : Fin n → E 4) (S : ℕ) : Prop := ∀ a b : Fin n,
  (bar S a b 0 = true → 1 ≤ wt p a b) ∧ (bar S a b 1 = true → wt p a b ≠ 1) ∧
    (bar S a b 2 = true → wt p a b ≤ 1)

theorem lt_of_con {a b : ℕ} (h : con n R a b = true) : a < n ∧ b < n := by
  unfold con at h
  simp only [Bool.and_eq_true] at h
  exact ⟨Nat.le_of_ble_eq_true h.1, Nat.le_of_ble_eq_true h.2.1⟩

theorem ne_of_neq {a b : ℕ} (h : neq a b = true) : a ≠ b := by
  rintro rfl; simp [neq] at h

theorem con_iff (hl : Layout p) (hs : Shows R p) (a b : Fin n) : con n R a b = true ↔ wt p a b = 0 := by
  have ha : Nat.blt a n = true := Nat.ble_eq_true_of_le a.2
  have hb : Nat.blt b n = true := Nat.ble_eq_true_of_le b.2
  unfold con
  rw [ha, hb, Bool.true_and, Bool.true_and, Fast.tb_eq, Bool.and_eq_true, Bool.not_eq_true',
    Bool.not_eq_true']
  constructor
  · rintro ⟨-, h⟩
    unfold wt; rw [touch_of hl hs h]; norm_num
  · intro h
    have hne := ne_of_wt h
    refine ⟨?_, ?_⟩
    · rw [← Bool.not_eq_true]; exact fun e => hne (Fin.ext (Nat.eq_of_beq_eq_true e))
    · rw [← Bool.not_eq_true, hs a b]
      rintro (e | e)
      · exact hne e
      · unfold wt at h; nlinarith

theorem not_con (hl : Layout p) (hs : Shows R p) {a b : Fin n} (h : (!(con n R a b)) = true) :
    wt p a b ≠ 0 := fun e => by
  rw [(con_iff hl hs a b).2 e] at h; exact Bool.noConfusion h

theorem off_one (hl : Layout p) (hs : Shows R p) {S : ℕ} (hS : Inv p S) {a b : Fin n}
    (h : off n R S a b 1 = true) : wt p a b ≠ 1 := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [(con_iff hl hs a b).1 h]; norm_num
  · exact (hS a b).2.1 h

theorem off_two (hl : Layout p) (hs : Shows R p) {S : ℕ} (hS : Inv p S) {a b : Fin n}
    (h : off n R S a b 2 = true) : wt p a b ≤ 1 := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [(con_iff hl hs a b).1 h]; norm_num
  · exact (hS a b).2.2 h

theorem mark_bit {S m k : ℕ} {a b i j : Fin n} (hn : n ≤ 16) (hm : m < 8) (hk : k < 3)
    (h : bar (mark S a b m) i j k = true) :
    bar S i j k = true ∨ (m.testBit k = true ∧ ((i = a ∧ j = b) ∨ (i = b ∧ j = a))) := by
  unfold bar at h ⊢
  unfold Enum.mark at h
  rw [Fast.tb_eq] at h ⊢
  change (S ||| (m <<< place a b ||| m <<< place b a)).testBit (place i j + k) = true at h
  rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft] at h
  have pl : ∀ a b : ℕ, place a b = 4 * (a + 16 * b) := fun _ _ => rfl
  have big : ∀ u, m.testBit u = true → u < 3 := by
    intro u hu; by_contra hc
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hm (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hc) : 2^3 ≤ 2^u))] at hu
    exact Bool.noConfusion hu
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  have := i.2; have := j.2; have := a.2; have := b.2
  rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl h
  · have h3 := big _ h2
    rw [pl, pl] at h1 h2 h3
    have e : i.val = a.val ∧ j.val = b.val := by omega
    rw [e.1, e.2, Nat.add_sub_cancel_left] at h2
    exact Or.inr ⟨h2, Or.inl ⟨Fin.ext e.1, Fin.ext e.2⟩⟩
  · have h3 := big _ h2
    rw [pl, pl] at h1 h2 h3
    have e : i.val = b.val ∧ j.val = a.val := by omega
    rw [e.1, e.2, Nat.add_sub_cancel_left] at h2
    exact Or.inr ⟨h2, Or.inr ⟨Fin.ext e.1, Fin.ext e.2⟩⟩

theorem Inv.put {S m : ℕ} (hS : Inv p S) (hn : n ≤ 16) (hm : m < 8) (a b : Fin n)
    (h0 : m.testBit 0 = true → 1 ≤ wt p a b) (h1 : m.testBit 1 = true → wt p a b ≠ 1)
    (h2 : m.testBit 2 = true → wt p a b ≤ 1) : Inv p (Enum.mark S a b m) := by
  intro i j
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rcases mark_bit hn hm (by norm_num) h with h | ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hS i j).1 h
    · exact h0 g
    · rw [wt_comm]; exact h0 g
  · rcases mark_bit hn hm (by norm_num) h with h | ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hS i j).2.1 h
    · exact h1 g
    · rw [wt_comm]; exact h1 g
  · rcases mark_bit hn hm (by norm_num) h with h | ⟨g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (hS i j).2.2 h
    · exact h2 g
    · rw [wt_comm]; exact h2 g

theorem Inv.light {S : ℕ} (hS : Inv p S) (hn : n ≤ 16) (a b : Fin n) (h : wt p a b ≤ 1) :
    Inv p (Enum.mark S a b 4) :=
  hS.put hn (by norm_num) a b (fun h => by simp [Nat.testBit] at h) (fun h => by simp [Nat.testBit] at h) fun _ => h
theorem Inv.below {S : ℕ} (hS : Inv p S) (hn : n ≤ 16) (a b : Fin n) (h : wt p a b < 1) :
    Inv p (Enum.mark S a b 6) :=
  hS.put hn (by norm_num) a b (fun h => by simp [Nat.testBit] at h) (fun _ => h.ne) fun _ => h.le
theorem Inv.heavy {S : ℕ} (hS : Inv p S) (hn : n ≤ 16) (a b : Fin n) (h : 1 < wt p a b) :
    Inv p (Enum.mark S a b 3) :=
  hS.put hn (by norm_num) a b (fun _ => h.le) (fun _ => h.ne') fun h => by simp [Nat.testBit] at h
theorem Inv.unit {S : ℕ} (hS : Inv p S) (hn : n ≤ 16) (a b : Fin n) (h : wt p a b = 1) :
    Inv p (Enum.mark S a b 5) :=
  hS.put hn (by norm_num) a b (fun _ => h.ge) (fun h => by simp [Nat.testBit] at h) fun _ => h.le

theorem noHeavy_sound (hl : Layout p) (hs : Shows R p) {S : ℕ} (hS : Inv p S) {x y z t : Fin n}
    (h : noHeavy n R S x y z t = true) : ¬ (1 < wt p x y ∧ 1 < wt p z t) := by
  rintro ⟨h1, h2⟩
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact absurd (off_two hl hs hS h) (not_le.2 h1)
  · exact absurd (off_two hl hs hS h) (not_le.2 h2)

theorem noUnit_sound (hl : Layout p) (hs : Shows R p) {S : ℕ} (hS : Inv p S) {x y z t : Fin n}
    (h : noUnit n R S x y z t = true) : ¬ (wt p x y = 1 ∧ wt p z t = 1 ∧ wt p x z = 0 ∧ wt p x t = 0 ∧
      wt p y z = 0 ∧ wt p y t = 0) := by
  rintro ⟨h1, h2, h3, h4, h5, h6⟩
  unfold noUnit at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((((h | h) | h) | h) | h) | h
  · exact off_one hl hs hS h h1
  · exact off_one hl hs hS h h2
  · exact not_con hl hs h h3
  · exact not_con hl hs h h4
  · exact not_con hl hs h h5
  · exact not_con hl hs h h6

/-- The hypotheses of `block`. -/
def Block (p : Fin n → E 4) (t0 t1 t2 a b c d : Fin n) : Prop :=
  (t0 ≠ t1 ∧ t0 ≠ t2 ∧ t1 ≠ t2) ∧
  (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
  (wt p t0 a = 0 ∧ wt p t0 b = 0 ∧ wt p t0 c = 0 ∧ wt p t0 d = 0) ∧
  (wt p t1 a = 0 ∧ wt p t1 b = 0 ∧ wt p t1 c = 0 ∧ wt p t1 d = 0) ∧
  (wt p t2 a = 0 ∧ wt p t2 b = 0 ∧ wt p t2 c = 0 ∧ wt p t2 d = 0)

theorem fne {a b : Fin n} (h : neq a b = true) : a ≠ b := fun e => ne_of_neq h (congrArg Fin.val e)

theorem isBlock_sound (hl : Layout p) (hs : Shows R p) {u v w x y z t : ℕ}
    (h : isBlock n R u v w x y z t = true) :
    ∃ (hu : u < n) (hv : v < n) (hw : w < n) (hx : x < n) (hy : y < n) (hz : z < n) (ht : t < n),
      Block p ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩ ⟨x,hx⟩ ⟨y,hy⟩ ⟨z,hz⟩ ⟨t,ht⟩ := by
  unfold isBlock at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨n1, n2⟩, n3⟩, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩,
    c8⟩, c9⟩, c10⟩, c11⟩, c12⟩ := h
  refine ⟨(lt_of_con c1).1, (lt_of_con c5).1, (lt_of_con c9).1, (lt_of_con c1).2, (lt_of_con c2).2,
    (lt_of_con c3).2, (lt_of_con c4).2, ⟨fne n1, fne n2, fne n3⟩,
    ⟨fne n4, fne n5, fne n6, fne n7, fne n8, fne n9⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals exact (con_iff hl hs _ _).1 (by assumption)

/-- The hypotheses of `trace`. -/
def Trace (p : Fin n → E 4) (o u a b c d : Fin n) : Prop :=
  wt p o u = 0 ∧ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) ∧
  (wt p o a = 0 ∧ wt p o b = 0 ∧ wt p o c = 0 ∧ wt p o d = 0) ∧
  (wt p u a = 0 ∧ wt p u b = 0 ∧ wt p u c = 0 ∧ wt p u d = 0)

theorem isTrace_sound (hl : Layout p) (hs : Shows R p) {o u a b c d : ℕ}
    (h : isTrace n R o u a b c d = true) :
    ∃ (ho : o < n) (hu : u < n) (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n),
      Trace p ⟨o,ho⟩ ⟨u,hu⟩ ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ := by
  unfold isTrace at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨c0, n4⟩, n5⟩, n6⟩, n7⟩, n8⟩, n9⟩, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩ := h
  refine ⟨(lt_of_con c1).1, (lt_of_con c5).1, (lt_of_con c1).2, (lt_of_con c2).2,
    (lt_of_con c3).2, (lt_of_con c4).2, ?_,
    ⟨fne n4, fne n5, fne n6, fne n7, fne n8, fne n9⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  all_goals exact (con_iff hl hs _ _).1 (by assumption)

theorem among_sound {a b c d : Fin n} {x : ℕ} (h : among a b c d x = true) :
    ∃ hx : x < n, (⟨x,hx⟩ : Fin n) ∈ ({a, b, c, d} : Finset (Fin n)) := by
  unfold among at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h <;> obtain rfl := Nat.eq_of_beq_eq_true h
  · exact ⟨a.2, by simp⟩
  · exact ⟨b.2, by simp⟩
  · exact ⟨c.2, by simp⟩
  · exact ⟨d.2, by simp⟩

theorem markFar_sound (hl : Layout p) (hs : Shows R p) (hn : n ≤ 16) {S : ℕ} (hS : Inv p S) (a b : Fin n)
    (h : wt p a b ≠ 0 → wt p a b = 1) : Inv p (markFar n R S a b) := by
  unfold markFar
  cases hc : con n R a b with
  | true => exact hS
  | false => exact hS.unit hn a b (h (not_con hl hs (by rw [hc]; rfl)))

theorem new_sound {a b c d e x : Fin n} (h : new a b c d e x = true) :
    x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧ x ≠ e := by
  unfold new at h
  simp only [Bool.and_eq_true] at h
  exact ⟨fne h.1.1.1.1, fne h.1.1.1.2, fne h.1.1.2, fne h.1.2, fne h.2⟩

theorem isPattern_sound (hl : Layout p) (hs : Shows R p) {q a b c d e x y z u : ℕ}
    (h : isPattern n R q a b c d e x y z u = true) : False := by
  unfold isPattern at h
  rw [Bool.and_eq_true] at h
  obtain ⟨h, g⟩ := h
  simp only [Bool.and_eq_true, isClique] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩, k10⟩, nx⟩, ny⟩, nz⟩, x1⟩, x2⟩, x3⟩, x4⟩ := h
  have C : ∀ {i j : ℕ}, con n R i j = true → ∀ (hi : i < n) (hj : j < n), wt p ⟨i,hi⟩ ⟨j,hj⟩ = 0 :=
    fun h hi hj => (con_iff hl hs ⟨_,hi⟩ ⟨_,hj⟩).1 h
  have ha := (lt_of_con k1).1; have hb := (lt_of_con k1).2; have hc := (lt_of_con k2).2
  have hd := (lt_of_con k3).2; have he := (lt_of_con k4).2; have hx := (lt_of_con x1).1
  have K : Clique p ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ ⟨d,hd⟩ ⟨e,he⟩ :=
    ⟨C k1 _ _, C k2 _ _, C k3 _ _, C k4 _ _, C k5 _ _, C k6 _ _, C k7 _ _, C k8 _ _, C k9 _ _, C k10 _ _⟩
  have X := And.intro (C x1 hx ha) (And.intro (C x2 hx hb) (And.intro (C x3 hx hc) (C x4 hx hd)))
  have N : ∀ {i : ℕ} (hi : i < n), new a b c d e i = true →
      (⟨i,hi⟩ : Fin n) ≠ ⟨a,ha⟩ ∧ (⟨i,hi⟩ : Fin n) ≠ ⟨b,hb⟩ ∧ (⟨i,hi⟩ : Fin n) ≠ ⟨c,hc⟩ ∧
        (⟨i,hi⟩ : Fin n) ≠ ⟨d,hd⟩ ∧ (⟨i,hi⟩ : Fin n) ≠ ⟨e,he⟩ := fun hi h =>
    new_sound (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) (c := ⟨c,hc⟩) (d := ⟨d,hd⟩) (e := ⟨e,he⟩) (x := ⟨_,hi⟩) h
  cases q0 : Nat.beq q 0 with
  | true =>
    rw [q0] at g; simp only [Bool.cond_true, Bool.and_eq_true] at g
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nu, y1⟩, y2⟩, y3⟩, z1⟩, z2⟩, z3⟩, u1⟩, u2⟩, e1⟩, e2⟩, e3⟩ := g
    have hy := (lt_of_con y1).1; have hz := (lt_of_con z1).1; have hu := (lt_of_con u1).1
    exact pattern0 hl K (N hx nx) (N hy ny) (N hz nz) (N hu nu) X ⟨C y1 _ _, C y2 _ _, C y3 _ _⟩
      ⟨C z1 _ _, C z2 _ _, C z3 _ _⟩ ⟨C u1 _ _, C u2 _ _⟩ (C e1 _ _) (C e2 _ _) (C e3 _ _)
  | false =>
  cases q1 : Nat.beq q 1 with
  | true =>
    rw [q0, q1] at g; simp only [Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at g
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nu, y1⟩, y2⟩, y3⟩, z1⟩, z2⟩, u1⟩, u2⟩, e1⟩, e2⟩, e3⟩, e4⟩, e5⟩ := g
    have hy := (lt_of_con y1).1; have hz := (lt_of_con z1).1; have hu := (lt_of_con u1).1
    exact pattern1 hl K (N hx nx) (N hy ny) (N hz nz) (N hu nu) X ⟨C y1 _ _, C y2 _ _, C y3 _ _⟩
      ⟨C z1 _ _, C z2 _ _⟩ ⟨C u1 _ _, C u2 _ _⟩ (C e1 _ _) (C e2 _ _) (C e3 _ _) (C e4 _ _) (C e5 _ _)
  | false =>
  cases q2 : Nat.beq q 2 with
  | true =>
    rw [q0, q1, q2] at g; simp only [Bool.cond_true, Bool.cond_false, Bool.and_eq_true] at g
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, z1⟩, z2⟩, z3⟩, e1⟩, e2⟩ := g
    have hy := (lt_of_con y1).1; have hz := (lt_of_con z1).1
    exact pattern2 hl K (N hx nx) (N hy ny) (N hz nz) X ⟨C y1 _ _, C y2 _ _, C y3 _ _, C y4 _ _⟩
      ⟨C z1 _ _, C z2 _ _, C z3 _ _⟩ (C e1 _ _) (C e2 _ _)
  | false =>
    rw [q0, q1, q2] at g; simp only [Bool.cond_false, Bool.and_eq_true] at g
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨nu, y1⟩, y2⟩, y3⟩, z1⟩, z2⟩, z3⟩, u1⟩, u2⟩, u3⟩, e1⟩, e2⟩, e3⟩ := g
    have hy := (lt_of_con y1).1; have hz := (lt_of_con z1).1; have hu := (lt_of_con u1).1
    exact pattern3 hl K (N hx nx) (N hy ny) (N hz nz) (N hu nu) X ⟨C y1 _ _, C y2 _ _, C y3 _ _⟩
      ⟨C z1 _ _, C z2 _ _, C z3 _ _⟩ ⟨C u1 _ _, C u2 _ _, C u3 _ _⟩ (C e1 _ _) (C e2 _ _) (C e3 _ _)

theorem ruleLight_sound (hl : Layout p) (hs : Shows R p) (hn : n ≤ 16) {f : ℕ → Bool} {S : ℕ} {a b : ℕ} (hS : Inv p S)
    (h : ruleLight n R f S a b = true) : ∃ S', Inv p S' ∧ f S' = true := by
  unfold ruleLight at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨ha, hb⟩, hm⟩, hf⟩ := h
  have ha : a < n := Nat.le_of_ble_eq_true ha
  have hb : b < n := Nat.le_of_ble_eq_true hb
  refine ⟨_, hS.light hn ⟨a,ha⟩ ⟨b,hb⟩ ?_, hf⟩
  have := no_heavy hl hs (i := ⟨a,ha⟩) (j := ⟨b,hb⟩) (A := Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) (by
    intro u
    change (2 ^ a ||| 2 ^ b).testBit u = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, decide_eq_true_eq]
    exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩) (Nat.le_of_ble_eq_true hm)
  by_contra hc
  exact this ((painted_three p _ _).2 (by unfold wt at hc; linarith))

theorem ruleDiag_sound (hl : Layout p) (hs : Shows R p) (hn : n ≤ 16) {f : ℕ → Bool} {S : ℕ} {a b c d : ℕ} (hS : Inv p S)
    (h : ruleDiag n R f S a b c d = true) : ∃ S', Inv p S' ∧ f S' = true := by
  unfold ruleDiag at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hf⟩ := h
  have ha := (lt_of_con h1).1; have hc := (lt_of_con h1).2
  have hb := (lt_of_con h4).1; have hd := (lt_of_con h4).2
  have key := quad ((con_iff hl hs ⟨a,ha⟩ ⟨c,hc⟩).1 h1) ((con_iff hl hs ⟨a,ha⟩ ⟨d,hd⟩).1 h2)
    ((con_iff hl hs ⟨b,hb⟩ ⟨c,hc⟩).1 h3) ((con_iff hl hs ⟨b,hb⟩ ⟨d,hd⟩).1 h4)
  have h5 := (hS ⟨a,ha⟩ ⟨b,hb⟩).1 h5
  cases h6 : bar S a b 1 with
  | true =>
    rw [h6] at hf
    have h6 := (hS ⟨a,ha⟩ ⟨b,hb⟩).2.1 h6
    exact ⟨_, hS.below hn ⟨c,hc⟩ ⟨d,hd⟩ (by linarith [lt_of_le_of_ne h5 h6.symm]), hf⟩
  | false =>
    rw [h6] at hf
    exact ⟨_, hS.light hn ⟨c,hc⟩ ⟨d,hd⟩ (by linarith), hf⟩

theorem ruleHeavy_sound (hl : Layout p) (hs : Shows R p) (hn : n ≤ 16) {f : ℕ → Bool} {S : ℕ} {a b c d e g i : ℕ} (hS : Inv p S)
    (h : ruleHeavy n R f S a b c d e g i = true) : ∃ S', Inv p S' ∧ f S' = true := by
  unfold ruleHeavy at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hf⟩ := h
  obtain ⟨_, _, _, hd, he, hg, hi, b1, b2, b3, b4, b5⟩ := isBlock_sound hl hs hb
  have key := (block hl b1 b2 b3 b4 b5).2
  have k1 := noUnit_sound hl hs hS (x := ⟨d,hd⟩) (y := ⟨e,he⟩) (z := ⟨g,hg⟩) (t := ⟨i,hi⟩) h1
  have k2 := noHeavy_sound hl hs hS (x := ⟨d,hd⟩) (y := ⟨g,hg⟩) (z := ⟨e,he⟩) (t := ⟨i,hi⟩) h2
  have k3 := noUnit_sound hl hs hS (x := ⟨d,hd⟩) (y := ⟨g,hg⟩) (z := ⟨e,he⟩) (t := ⟨i,hi⟩) h3
  have k4 := noHeavy_sound hl hs hS (x := ⟨d,hd⟩) (y := ⟨i,hi⟩) (z := ⟨e,he⟩) (t := ⟨g,hg⟩) h4
  have k5 := noUnit_sound hl hs hS (x := ⟨d,hd⟩) (y := ⟨i,hi⟩) (z := ⟨e,he⟩) (t := ⟨g,hg⟩) h5
  rw [wt_comm (⟨g,hg⟩ : Fin n) ⟨e,he⟩] at k3
  rw [wt_comm (⟨i,hi⟩ : Fin n) ⟨e,he⟩, wt_comm (⟨i,hi⟩ : Fin n) ⟨g,hg⟩] at k5
  have : 1 < wt p ⟨d,hd⟩ ⟨e,he⟩ ∧ 1 < wt p ⟨g,hg⟩ ⟨i,hi⟩ := by
    rcases key with (h | h) | (h | h) | (h | h)
    exacts [h, (k1 h).elim, (k2 h).elim, (k3 h).elim, (k4 h).elim, (k5 h).elim]
  exact ⟨_, (hS.heavy hn _ _ this.1).heavy hn _ _ this.2, hf⟩

theorem ruleUnit_sound (hl : Layout p) (hs : Shows R p) (hn : n ≤ 16) {f : ℕ → Bool} {S : ℕ} {a b c d e g i : ℕ} (hS : Inv p S)
    (h : ruleUnit n R f S a b c d e g i = true) : ∃ S', Inv p S' ∧ f S' = true := by
  unfold ruleUnit at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hb, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hf⟩ := h
  obtain ⟨_, _, _, hd, he, hg, hi, b1, b2, b3, b4, b5⟩ := isBlock_sound hl hs hb
  have key := (block hl b1 b2 b3 b4 b5).2
  have k1 := noHeavy_sound hl hs hS (x := ⟨d,hd⟩) (y := ⟨e,he⟩) (z := ⟨g,hg⟩) (t := ⟨i,hi⟩) h1
  have k2 := noHeavy_sound hl hs hS (x := ⟨d,hd⟩) (y := ⟨g,hg⟩) (z := ⟨e,he⟩) (t := ⟨i,hi⟩) h2
  have k3 := noUnit_sound hl hs hS (x := ⟨d,hd⟩) (y := ⟨g,hg⟩) (z := ⟨e,he⟩) (t := ⟨i,hi⟩) h3
  have k4 := noHeavy_sound hl hs hS (x := ⟨d,hd⟩) (y := ⟨i,hi⟩) (z := ⟨e,he⟩) (t := ⟨g,hg⟩) h4
  have k5 := noUnit_sound hl hs hS (x := ⟨d,hd⟩) (y := ⟨i,hi⟩) (z := ⟨e,he⟩) (t := ⟨g,hg⟩) h5
  rw [wt_comm (⟨g,hg⟩ : Fin n) ⟨e,he⟩] at k3
  rw [wt_comm (⟨i,hi⟩ : Fin n) ⟨e,he⟩, wt_comm (⟨i,hi⟩ : Fin n) ⟨g,hg⟩] at k5
  have : wt p ⟨d,hd⟩ ⟨e,he⟩ = 1 ∧ wt p ⟨g,hg⟩ ⟨i,hi⟩ = 1 := by
    rcases key with (h | h) | (h | h) | (h | h)
    exacts [(k1 h).elim, ⟨h.1, h.2.1⟩, (k2 h).elim, (k3 h).elim, (k4 h).elim, (k5 h).elim]
  exact ⟨_, (hS.unit hn _ _ this.1).unit hn _ _ this.2, hf⟩

theorem ruleTr_sound (hl : Layout p) (hs : Shows R p) (hn : n ≤ 16) {f : ℕ → Bool} {S : ℕ} {a b c d e g i j k : ℕ} (hS : Inv p S)
    (h : ruleTr n R f S a b c d e g i j k = true) : ∃ S', Inv p S' ∧ f S' = true := by
  unfold ruleTr at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ht, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, w1⟩, w2⟩, w3⟩, hw⟩, hf⟩ := h
  obtain ⟨_, _, hc, hd, he, hg, t1, t2, t3, t4⟩ := isTrace_sound hl hs ht
  have h1 := off_two hl hs hS (a := ⟨c,hc⟩) (b := ⟨e,he⟩) h1
  have h2 := off_two hl hs hS (a := ⟨c,hc⟩) (b := ⟨g,hg⟩) h2
  have h3 := off_two hl hs hS (a := ⟨d,hd⟩) (b := ⟨e,he⟩) h3
  have h4 := off_two hl hs hS (a := ⟨d,hd⟩) (b := ⟨g,hg⟩) h4
  have h5 := off_two hl hs hS (a := ⟨e,he⟩) (b := ⟨g,hg⟩) h5
  refine ⟨_, hS.heavy hn ⟨c,hc⟩ ⟨d,hd⟩ (not_le.1 fun h0 => ?_), hf⟩
  obtain ⟨s, key⟩ := trace hl t1 t2 t3 t4 ⟨h0, h1, h2, h3, h4, h5⟩
  obtain ⟨hi, w1⟩ := among_sound (a := ⟨c,hc⟩) (b := ⟨d,hd⟩) (c := ⟨e,he⟩) (d := ⟨g,hg⟩) w1
  obtain ⟨hj, w2⟩ := among_sound (a := ⟨c,hc⟩) (b := ⟨d,hd⟩) (c := ⟨e,he⟩) (d := ⟨g,hg⟩) w2
  obtain ⟨hk, w3⟩ := among_sound (a := ⟨c,hc⟩) (b := ⟨d,hd⟩) (c := ⟨e,he⟩) (d := ⟨g,hg⟩) w3
  have K := con_iff hl hs (R := R)
  unfold witness at hw
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨n1, n2⟩, hw⟩ := hw
  have n1 := fne (a := ⟨i,hi⟩) (b := ⟨j,hj⟩) n1
  have n2 := fne (a := ⟨j,hj⟩) (b := ⟨k,hk⟩) n2
  obtain ⟨zi, ki⟩ := key _ w1
  obtain ⟨zj, kj⟩ := key _ w2
  have kij := ki _ w2 n1
  have kjk := kj _ w3 n2
  cases hik : Nat.beq i k with
  | true =>
    rw [hik] at hw; simp only [Bool.cond_true, Bool.and_eq_true] at hw
    have g1 := not_con hl hs (a := ⟨i,hi⟩) (b := ⟨j,hj⟩) hw.1
    have g2 := (hS ⟨i,hi⟩ ⟨j,hj⟩).2.1 hw.2
    rcases kij with h | h
    · exact g2 h.2
    · exact g1 h.2
  | false =>
    rw [hik] at hw; simp only [Bool.cond_false, Bool.and_eq_true, Bool.or_eq_true] at hw
    have n3 : (⟨i,hi⟩ : Fin n) ≠ ⟨k,hk⟩ := fun e => by
      have e : i = k := congrArg Fin.val e
      rw [e] at hik; simp at hik
    have kik := ki _ w3 n3
    have g1 := (K ⟨i,hi⟩ ⟨k,hk⟩).1 hw.1
    rcases hw.2 with ⟨g2, g3⟩ | ⟨g2, g3⟩
    · have g2 := not_con hl hs (a := ⟨i,hi⟩) (b := ⟨j,hj⟩) g2
      have g3 := not_con hl hs (a := ⟨j,hj⟩) (b := ⟨k,hk⟩) g3
      have e1 := kij.resolve_right fun h => g2 h.2
      have e2 := kjk.resolve_right fun h => g3 h.2
      have e3 := kik.resolve_left fun h => by rw [g1] at h; norm_num at h
      exact zi (by linarith [e3.1, e1.1, e2.1])
    · have g2 := (K ⟨i,hi⟩ ⟨j,hj⟩).1 g2
      have g3 := (K ⟨j,hj⟩ ⟨k,hk⟩).1 g3
      have e1 := kij.resolve_left fun h => by rw [g2] at h; norm_num at h
      have e2 := kjk.resolve_left fun h => by rw [g3] at h; norm_num at h
      have e3 := kik.resolve_left fun h => by rw [g1] at h; norm_num at h
      exact zi (by linarith [e3.1, e1.1, e2.1])

theorem ruleDead_sound (hl : Layout p) (hs : Shows R p) {a b c d e g i j : ℕ}
    (h : ruleDead n R a b c d e g i j = true) : False := by
  unfold ruleDead at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨hb, h1⟩, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨_, _, _, hd, he, hg, hi, b1, b2, b3, b4, b5⟩ := isBlock_sound hl hs hb
  have hj := (lt_of_con h1).1
  exact absurd ((block hl b1 b2 b3 b4 b5).1 ⟨j,hj⟩ ((con_iff hl hs ⟨j,hj⟩ ⟨d,hd⟩).1 h1)
    ((con_iff hl hs ⟨j,hj⟩ ⟨e,he⟩).1 h2) ((con_iff hl hs ⟨j,hj⟩ ⟨g,hg⟩).1 h3))
    (not_con hl hs (a := ⟨j,hj⟩) (b := ⟨i,hi⟩) h4)

theorem ruleOnes_sound (hl : Layout p) (hs : Shows R p) (hn : n ≤ 16) {f : ℕ → Bool} {S : ℕ} {a b c d e g : ℕ} (hS : Inv p S)
    (h : ruleOnes n R f S a b c d e g = true) : ∃ S', Inv p S' ∧ f S' = true := by
  unfold ruleOnes at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨ht, h0⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, hf⟩ := h
  obtain ⟨_, _, hc, hd, he, hg, t1, t2, t3, t4⟩ := isTrace_sound hl hs ht
  have h0 := off_two hl hs hS (a := ⟨c,hc⟩) (b := ⟨d,hd⟩) h0
  have h1 := off_two hl hs hS (a := ⟨c,hc⟩) (b := ⟨e,he⟩) h1
  have h2 := off_two hl hs hS (a := ⟨c,hc⟩) (b := ⟨g,hg⟩) h2
  have h3 := off_two hl hs hS (a := ⟨d,hd⟩) (b := ⟨e,he⟩) h3
  have h4 := off_two hl hs hS (a := ⟨d,hd⟩) (b := ⟨g,hg⟩) h4
  have h5 := off_two hl hs hS (a := ⟨e,he⟩) (b := ⟨g,hg⟩) h5
  obtain ⟨s, key⟩ := trace hl t1 t2 t3 t4 ⟨h0, h1, h2, h3, h4, h5⟩
  have one : ∀ x ∈ ({⟨c,hc⟩, ⟨d,hd⟩, ⟨e,he⟩, ⟨g,hg⟩} : Finset (Fin n)),
      ∀ y ∈ ({⟨c,hc⟩, ⟨d,hd⟩, ⟨e,he⟩, ⟨g,hg⟩} : Finset (Fin n)), x ≠ y →
      wt p x y ≠ 0 → wt p x y = 1 := fun x hx y hy hxy hw =>
    (((key x hx).2 y hy hxy).resolve_right fun h => hw h.2).2
  have mc : (⟨c,hc⟩ : Fin n) ∈ ({⟨c,hc⟩, ⟨d,hd⟩, ⟨e,he⟩, ⟨g,hg⟩} : Finset (Fin n)) := by simp
  have md : (⟨d,hd⟩ : Fin n) ∈ ({⟨c,hc⟩, ⟨d,hd⟩, ⟨e,he⟩, ⟨g,hg⟩} : Finset (Fin n)) := by simp
  have me : (⟨e,he⟩ : Fin n) ∈ ({⟨c,hc⟩, ⟨d,hd⟩, ⟨e,he⟩, ⟨g,hg⟩} : Finset (Fin n)) := by simp
  have mg : (⟨g,hg⟩ : Fin n) ∈ ({⟨c,hc⟩, ⟨d,hd⟩, ⟨e,he⟩, ⟨g,hg⟩} : Finset (Fin n)) := by simp
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := t2
  have M := fun {S : ℕ} (hS : Inv p S) => markFar_sound hl hs hn hS (R := R)
  exact ⟨_, M (M (M (M (M (M hS _ _ (one _ mc _ md s1)) _ _ (one _ mc _ me s2)) _ _ (one _ mc _ mg s3))
    _ _ (one _ md _ me s4)) _ _ (one _ md _ mg s5)) _ _ (one _ me _ mg s6), hf⟩

theorem ruleNone_sound (hl : Layout p) (hs : Shows R p) {S : ℕ} {a b : ℕ} (hS : Inv p S)
    (h : ruleNone n R S a b = true) : False := by
  unfold ruleNone at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, h0⟩, h1⟩, h2⟩ := h
  have ha : a < n := Nat.le_of_ble_eq_true ha
  have hb : b < n := Nat.le_of_ble_eq_true hb
  exact absurd (le_antisymm (off_two hl hs hS (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) h2) ((hS ⟨a,ha⟩ ⟨b,hb⟩).1 h0))
    (off_one hl hs hS (a := ⟨a,ha⟩) (b := ⟨b,hb⟩) h1)

theorem act_sound (hl : Layout p) (hs : Shows R p) (hn : n ≤ 16) {f : ℕ → Bool} {S t : ℕ}
    (hS : Inv p S) (h : act n R f S t = true) : ∃ S', Inv p S' ∧ f S' = true := by
  unfold act at h
  repeat' rw [Bool.cond_eq_ite] at h
  split_ifs at h
  · exact ruleLight_sound hl hs hn hS h
  · exact ruleDiag_sound hl hs hn hS h
  · exact ruleHeavy_sound hl hs hn hS h
  · exact ruleUnit_sound hl hs hn hS h
  · exact ruleTr_sound hl hs hn hS h
  · exact (ruleDead_sound hl hs h).elim
  · exact ruleOnes_sound hl hs hn hS h
  · exact (ruleNone_sound hl hs hS h).elim
  · exact (isPattern_sound hl hs h).elim

theorem run_sound (hl : Layout p) (hs : Shows R p) (hn : n ≤ 16) :
    ∀ {l : List ℕ} {S : ℕ}, Inv p S → run n R l S = true → False
  | [], _, _, h => Bool.noConfusion h
  | _ :: _, _, hS, h =>
    have ⟨_, hS', h'⟩ := act_sound hl hs hn hS h
    run_sound hl hs hn hS' h'

theorem dead_run (hn : n ≤ 16) {l : List ℕ} (h : run n R l 0 = true) : Dead 4 n R := by
  intro p hl hs
  refine run_sound hl hs hn (l := l) (S := 0) (fun a b => ?_) h
  have z : ∀ k, bar 0 a b k = false := fun k => by unfold bar; rw [Fast.tb_eq, Nat.zero_testBit]
  exact ⟨fun h => by rw [z] at h; exact Bool.noConfusion h,
    fun h => by rw [z] at h; exact Bool.noConfusion h, fun h => by rw [z] at h; exact Bool.noConfusion h⟩

end

/-- A graph with one of the two kinds of certificates. -/
structure Kill4 where
  kill : Kill
  steps : List ℕ

def Kill4.check (n : ℕ) (k : Kill4) : Bool :=
  @List.rec ℕ (fun _ => Bool) (Kill.check 4 n k.kill)
    (fun _ _ _ => run n (Fast.row k.kill.graph) k.steps 0) k.steps

def kills4 (n : ℕ) (l : List Kill4) : Bool :=
  @List.rec Kill4 (fun _ => Bool) true (fun k _ ih => Kill4.check n k && ih) l

theorem kills4_sound (hn : n ≤ 16) {l : List Kill4} (h : kills4 n l = true) :
    ∀ G ∈ (l.map Kill4.kill).map Kill.graph, Dead 4 n (row G) := by
  induction l with
  | nil => simp
  | cons k l ih =>
    change (Kill4.check n k && kills4 n l) = true at h
    rw [Bool.and_eq_true] at h
    intro G hG
    rcases List.mem_cons.1 hG with rfl | hG
    · have h := h.1
      obtain ⟨k, s⟩ := k
      cases s with
      | nil =>
        have h' : Fast.both (kills 4 n [k]) true = true := by
          change (Kill.check 4 n k) = true at h
          change @Bool.rec (fun _ => Bool) false true (kills 4 n [k]) = true
          have : kills 4 n [k] = true := by
            change @Bool.rec (fun _ => Bool) false true (Kill.check 4 n k) = true
            rw [h]
          rw [this]
        refine kills_sound (l := [k]) ?_ k.graph (by simp)
        rw [Fast.both, Fast.and_eq, Bool.and_eq_true] at h'; exact h'.1
      | cons t s =>
        change run n (Fast.row k.graph) (t :: s) 0 = true at h
        have e : Fast.row k.graph = row k.graph := funext fun i => Fast.row_eq _ i
        rw [e] at h
        exact dead_run hn h
    · exact ih h.2 G hG

/-- Each entry of `M` is the next entry of `L` or the next graph with a certificate. -/
def parts4 (M : List ℕ) : List ℕ → List Kill4 → Bool :=
  @List.rec ℕ (fun _ => List ℕ → List Kill4 → Bool) (fun _ _ => true) (fun G _ ih L K =>
    @Bool.rec (fun _ => Bool)
      (@List.rec Kill4 (fun _ => Bool) false (fun k K _ => cond (Nat.beq G k.kill.graph) (ih L K) false) K)
      (ih L.tail K) (cond (Nat.beq G (L.headD 0)) (Bool.not (Nat.beq G 0)) false)) M

theorem parts4_eq : ∀ (M L : List ℕ) (K : List Kill4), parts4 M L K = parts M L (K.map Kill4.kill)
  | [], _, _ => rfl
  | G :: M, L, K => by
    have c : ∀ a b : Bool, cond a b false = @Bool.rec (fun _ => Bool) false b a := by decide
    change @Bool.rec (fun _ => Bool)
      (@List.rec Kill4 (fun _ => Bool) false (fun k K _ => cond (Nat.beq G k.kill.graph) (parts4 M L K) false) K)
      (parts4 M L.tail K) (cond (Nat.beq G (L.headD 0)) (Bool.not (Nat.beq G 0)) false) =
      @Bool.rec (fun _ => Bool)
      (@List.rec Kill (fun _ => Bool) false (fun k K _ => @Bool.rec (fun _ => Bool) false (parts M L K) (Nat.beq G k.graph)) (K.map Kill4.kill))
      (parts M L.tail (K.map Kill4.kill)) (@Bool.rec (fun _ => Bool) false (Bool.not (Nat.beq G 0)) (Nat.beq G (L.headD 0)))
    rw [parts4_eq M L.tail K, c]
    cases K with
    | nil => rfl
    | cons k K =>
      change @Bool.rec (fun _ => Bool) (cond (Nat.beq G k.kill.graph) (parts4 M L K) false) _ _ = _
      rw [parts4_eq M L K, c]; rfl

/-- Remove the graphs with certificates from a list. -/
theorem Listed.kill4 (hn : n ≤ 16) {k c : ℕ} {M L : List ℕ} (h : Listed 4 n k c M) {l : List Kill4}
    (hk : (kills4 n l && parts4 M L l) = true) : Listed 4 n k c L := by
  rw [Bool.and_eq_true, parts4_eq] at hk
  exact h.shrink fun G hG => (parts_sound M L _ hk.2 G hG).imp id (kills4_sound hn hk.1 G)

end ContactProofs.Enum
