/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.Fast
import ContactProofs.Enum.Seven

/-! # Certificates in dimension three -/

namespace ContactProofs.Enum
open Next

variable {n : ℕ}

local notation:36 a " ?& " b:35 => @Bool.rec (fun _ => Bool) false b a

/-- Digit `i` of `code`. -/
def dg (code i : ℕ) : ℕ := Nat.land (Nat.shiftRight code (Nat.shiftLeft i 2)) 15

/-- The rows of the labels `c,e,o,a,b,p,q` of the seven-point lemma. -/
def seven (n : ℕ) (R : ℕ → ℕ) (code : ℕ) : Bool :=
  Nat.beq (Nat.land (R (dg code 0)) (Nat.lor (Nat.pow 2 (dg code 1)) (Nat.lor (Nat.pow 2 (dg code 2))
    (Nat.lor (Nat.pow 2 (dg code 3)) (Nat.pow 2 (dg code 4)))))) 0 ?&
  (Nat.beq (Nat.land (R (dg code 1)) (Nat.lor (Nat.pow 2 (dg code 2))
    (Nat.lor (Nat.pow 2 (dg code 3)) (Nat.pow 2 (dg code 4))))) 0 ?&
  (Nat.beq (Nat.land (R (dg code 5)) (Nat.lor (Nat.pow 2 (dg code 2))
    (Nat.lor (Nat.pow 2 (dg code 3)) (Nat.pow 2 (dg code 6))))) 0 ?&
  (Nat.beq (Nat.land (R (dg code 6)) (Nat.lor (Nat.pow 2 (dg code 2)) (Nat.pow 2 (dg code 4)))) 0 ?&
  (Fast.every 7 (fun i => Nat.blt (dg code i) n) ?&
  Fast.every 7 (fun i => Fast.every i fun j => Bool.not (Nat.beq (dg code i) (dg code j)))))))

theorem miss_bits {r Y u : ℕ} (h : Nat.beq (Nat.land r Y) 0 = true) (hu : Y.testBit u = true) :
    r.testBit u = false := by
  have := congrArg (fun x => Nat.testBit x u) (Nat.eq_of_beq_eq_true h)
  change (r &&& Y).testBit u = Nat.testBit 0 u at this
  rw [Nat.testBit_and, hu, Bool.and_true, Nat.zero_testBit] at this
  exact this

theorem touch_of {d : ℕ} {R : ℕ → ℕ} {p : Fin n → E d} (hl : Layout p) (hs : Shows R p)
    {i j : Fin n} (h : (R i).testBit j = false) : dist (p i) (p j) = 1 := by
  have := (hs i j).not.1 (by rw [h]; simp)
  push Not at this
  exact le_antisymm this.2 (hl.sep _ _ this.1)

theorem dead_seven {R : ℕ → ℕ} {code : ℕ} (h : seven n R code = true) : Dead 3 n R := by
  intro p hl hs
  unfold seven at h
  simp only [Fast.and_eq, Fast.every_eq, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have lt : ∀ i < 7, dg code i < n := fun i hi => Nat.le_of_ble_eq_true (every_sound h5 i hi)
  have ne : ∀ i < 7, ∀ j < i, dg code i ≠ dg code j := by
    intro i hi j hj e
    have := every_sound (every_sound h6 i hi) j hj
    rw [e] at this; simp at this
  let f : Fin 7 → Fin n := fun i => ⟨dg code i, lt i i.2⟩
  have hf : ∀ i j : Fin 7, i ≠ j → 1 ≤ dist (p (f i)) (p (f j)) := by
    intro i j hij
    refine hl.sep _ _ fun e => ?_
    have e := congrArg Fin.val e
    rcases lt_or_gt_of_ne hij with h | h
    · exact ne j j.2 i h e.symm
    · exact ne i i.2 j h e
  have t : ∀ {i j : Fin 7} {Y : ℕ}, Nat.beq (Nat.land (R (dg code i)) Y) 0 = true →
      Y.testBit (dg code j) = true → dist (p (f i)) (p (f j)) = 1 :=
    fun h hu => touch_of hl hs (miss_bits h hu)
  have s : ∀ {i j : Fin 7}, dist (p (f i)) (p (f j)) = 1 → dist (p (f j)) (p (f i)) = 1 :=
    fun h => by rw [dist_comm]; exact h
  have b : ∀ {A B : ℕ} (u : ℕ), (Nat.lor A B).testBit u = (A.testBit u || B.testBit u) :=
    fun u => Nat.testBit_or ..
  have w : ∀ u, (Nat.pow 2 u).testBit u = true := fun u => Nat.testBit_two_pow_self ..
  have ce := t (i := 0) (j := 1) h1 (by simp [b, w])
  have co := t (i := 0) (j := 2) h1 (by simp [b, w])
  have ca := t (i := 0) (j := 3) h1 (by simp [b, w])
  have cb := t (i := 0) (j := 4) h1 (by simp [b, w])
  have eo := t (i := 1) (j := 2) h2 (by simp [b, w])
  have ea := t (i := 1) (j := 3) h2 (by simp [b, w])
  have eb := t (i := 1) (j := 4) h2 (by simp [b, w])
  have po := t (i := 5) (j := 2) h3 (by simp [b, w])
  have pa := t (i := 5) (j := 3) h3 (by simp [b, w])
  have pq := t (i := 5) (j := 6) h3 (by simp [b, w])
  have qo := t (i := 6) (j := 2) h4 (by simp [b, w])
  have qb := t (i := 6) (j := 4) h4 (by simp [b, w])
  exact seven_points co eo ce (s ca) (s ea) (s cb) (s eb) (hf 3 2 (by decide)) (hf 4 2 (by decide))
    (fun e => by have := hf 3 4 (by decide); rw [e, dist_self] at this; norm_num at this)
    po pa (hf 5 0 (by decide)) (hf 5 1 (by decide)) qo qb (hf 6 0 (by decide)) (hf 6 1 (by decide))
    pq (hf 5 4 (by decide)) (hf 6 3 (by decide))

/-- Certificates of dimension three: the last digit is `14` for the seven-point lemma. -/
def refute7 (n : ℕ) (R : ℕ → ℕ) (code : ℕ) : Bool :=
  @Bool.rec (fun _ => Bool) (Fast.refute3 n R code) (seven n R (Nat.shiftRight code 4))
    (Nat.beq (Nat.land code 15) 14)

theorem refute7_sound (n : ℕ) (R : ℕ → ℕ) (code : ℕ) (h : refute7 n R code = true) :
    Dead 3 n R := by
  unfold refute7 at h
  cases e : Nat.beq (Nat.land code 15) 14 with
  | false => rw [e] at h; exact Fast.refute3_sound n R code h
  | true => rw [e] at h; exact dead_seven h

end ContactProofs.Enum
