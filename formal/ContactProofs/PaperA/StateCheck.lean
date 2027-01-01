/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.StateTable

/-! # The checker for the table of states and its correctness -/

namespace ContactProofs.PaperA.Table

/-- `a ?& b` is `a && b`, written with the recursor. -/
local notation:36 a " ?& " b:35 => @Bool.rec (fun _ => Bool) false b a
/-- `a ?| b` is `a || b`. -/
local notation:31 a " ?| " b:30 => @Bool.rec (fun _ => Bool) b true a

theorem and_iff (a b : Bool) : (a ?& b) = true ↔ a = true ∧ b = true := by cases a <;> simp
theorem or_iff (a b : Bool) : (a ?| b) = true ↔ a = true ∨ b = true := by cases a <;> simp

/-- `f i` for all `i < m`. -/
def all (m : ℕ) (f : ℕ → Bool) : Bool :=
  @Nat.rec (fun _ => Bool) true (fun i ih => f i ?& ih) m

theorem all_iff (f : ℕ → Bool) : ∀ m, all m f = true ↔ ∀ i < m, f i = true
  | 0 => by simp [all]
  | m+1 => by
    change (f m ?& all m f) = true ↔ _
    rw [and_iff,all_iff f m]
    constructor
    · rintro ⟨h1,h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact h2 i h
      · exact h1
    · exact fun h => ⟨h m (Nat.lt_succ_self _),fun i hi => h i (by omega)⟩

/-- A table at one level. `W M c n` bounds the number of vertices of maximum degree, `N m c` the
number of vertices, and `P`, `B`, `S` are the parameters of the spectral test. -/
structure Tab where
  W : ℕ → ℕ → ℕ → ℕ
  N : ℕ → ℕ → ℕ
  P : ℕ → ℕ
  B : ℕ → ℕ → ℕ
  S : ℕ → ℕ → ℕ

def Cx (r : ℕ) : ℕ := Nat.max (4*r-7) (r+28)

/-- What the table claims. -/
def Inv (r : ℕ) (t : Tab) : Prop := ∀ n c M H, State r n c M H → n ≤ r+27 → c ≤ Cx r →
  (∀ c', c ≤ c' → c' ≤ Cx r → ∀ m, min M 9 ≤ m → m ≤ 9 → t.N m c' ≤ n) ∧
  (M ≤ 8 → ∀ c' n', c ≤ c' → c' ≤ Cx r → n ≤ n' → n' ≤ r+27 → H+2*(n'-n)+1 ≤ t.W M c' n')

def heavyB (M p n c H : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ) ((M-4)*H*(M-p)+(2*c-n-H*(M-3))*(M-1-p)) ((2*c-n)+(3-p)*n) (Nat.ble p 3)
theorem heavyB_eq (M p n c H : ℕ) : heavyB M p n c H = heavy M p n c H := by
  unfold heavyB heavy
  by_cases h : p ≤ 3
  · rw [if_pos h,Nat.ble_eq.mpr h]
  · rw [if_neg h]
    cases hb : Nat.ble p 3
    · rfl
    · exact absurd (Nat.ble_eq.mp hb) h

/-- The bound for the number of vertices of maximum degree, from the value `f` of the recursion. -/
def bound (M c n f : ℕ) : ℕ :=
  @Bool.rec (fun _ => ℕ)
    (Nat.min (Nat.min n ((2*c-n)/(M-3)))
      (M+@Bool.rec (fun _ => ℕ) 0 1 (Nat.beq (2*(n+c)) (M*n))+(f-1)))
    (Nat.min n (f+3)) (Nat.beq M 3)

/-- The check of one entry with maximum degree `M ≤ 8`. -/
def cell (r : ℕ) (t : Tab) (f M c n : ℕ) : Bool :=
  Nat.beq f 0 ?| Nat.ble n M ?| Nat.blt (2*c) n ?| Nat.blt ((M-2)*n) (2*c) ?|
  (Nat.beq M 3 ?& Nat.blt n (2*c)) ?| Nat.beq (bound M c n f) 0 ?| Nat.blt (bound M c n f+(M-3)*n) (2*c) ?|
  (Nat.ble 4 M ?& Nat.ble 1 (t.S M n) ?& Nat.ble (heavyB M (t.P M) n c (bound M c n f)) (t.B M n)) ?|
  (Nat.ble (t.N M c) n ?& Nat.blt (bound M c n f) (t.W M c n))

/-- The check of one entry with maximum degree at least nine. -/
def cell9 (t : Tab) (g : Bool) (c n : ℕ) : Bool :=
  Nat.ble n 9 ?| Nat.blt (2*c) (n+6) ?| Nat.ble (t.N 9 c) n ?| @Bool.rec (fun _ => Bool) true false g

def mono (r : ℕ) (t : Tab) (M c n : ℕ) : Bool :=
  Nat.ble (t.W M (c-1) n) (t.W M c n) ?&
  (Nat.ble n (r+1) ?| Nat.beq (t.W M c (n-1)) 0 ?| Nat.ble (t.W M c (n-1)+2) (t.W M c n))

def monoN (t : Tab) (M c : ℕ) : Bool :=
  Nat.ble (t.N M c) (t.N M (c-1)) ?& (Nat.beq M 3 ?| Nat.ble (t.N M c) (t.N (M-1) c))

/-- The spectral test for the parameters in the table. -/
def specB (r M n p B t : ℕ) : Bool :=
  (Nat.beq p M ?& Nat.ble (M*(M-1)+2) r ?& Nat.ble (r+2) n ?& Nat.ble n (2*r+2)) ?|
  (Nat.ble 1 p ?& Nat.blt p M ?& Nat.ble ((M-2)*(p+1)+3) r ?& Nat.ble (r+2) n ?&
    Nat.ble n (2*r+2) ?& Nat.ble 1 t ?&
    Nat.ble ((n-r-1)*B*1024) (@Bool.rec (fun _ => ℕ) ((M-4)*p) p (Nat.ble p 3)*
      ((n-r)*t^2+2*n*t*32+(2*r+2-n)*n*1024)) ?&
    Nat.blt (8*(M-p)*(n-r-1)*t*32768+16*(M-p)*(n-r-1)*t^2*1024+10*(M-p)*(n-r-1)*t^3*32+
        2*(M-p)*(n-r-1)*t^4)
      (((M-1)+2*(M-p))*(2*r+2-n)*n*1048576 +
        (((M-1)+2*(M-p))*2*n+(M-p)*((2*r+2-n)*n))*t*32768 +
        Nat.min (((M-1)+2*(M-p))*(n-r)+2*(M-p)*n) (16*(M-p)*(n-r-1))*t^2*1024+
        (M-p)*(n-r)*t^3*32))

theorem specB_sound {r M n p B t : ℕ} (h : specB r M n p B t = true) : specOK r M n p B t := by
  have e : @Bool.rec (fun _ => ℕ) ((M-4)*p) p (Nat.ble p 3) = scale M p := by
    unfold scale
    by_cases h : p ≤ 3
    · rw [if_pos h,Nat.ble_eq.mpr h]
    · rw [if_neg h]
      cases hb : Nat.ble p 3
      · rfl
      · exact absurd (Nat.ble_eq.mp hb) h
  simp only [specB,or_iff,and_iff,e,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq] at h
  exact h

def spec (r : ℕ) (t : Tab) : Bool := all 5 fun a => all 27 fun k =>
  Nat.beq (t.S (a+4) (r+1+k)) 0 ?|
    specB r (a+4) (r+1+k) (t.P (a+4)) (t.B (a+4) (r+1+k)) (t.S (a+4) (r+1+k))

/-- All checks for one maximum degree. -/
def rows (r : ℕ) (t : Tab) (f : ℕ → ℕ → ℕ → ℕ) (M : ℕ) : Bool :=
  all (Cx r-4) fun j => monoN t M (j+5) ?& all 27 fun k =>
    mono r t M (j+5) (r+1+k) ?& cell r t (f M (j+5) (r+1+k)) M (j+5) (r+1+k)
def rows9 (r : ℕ) (t : Tab) (g : ℕ → ℕ → Bool) : Bool :=
  all (Cx r-4) fun j => monoN t 9 (j+5) ?& all 27 fun k => cell9 t (g (j+5) (r+1+k)) (j+5) (r+1+k)

/-- The recursion from the table at the previous level. -/
def prev (p : Tab) (M c n : ℕ) : ℕ :=
  Nat.max (p.W M (c+1-M) (n-1)) (@Bool.rec (fun _ => ℕ) 0 (2*(n-1-p.N (M-1) (c+1-M))+1)
    (Nat.ble 4 M ?& Nat.ble (p.N (M-1) (c+1-M)) (n-1)))
def prev9 (p : Tab) (c n : ℕ) : Bool := Nat.ble (p.N 9 (c-8)) (n-1)

theorem cell_sound {r : ℕ} {t : Tab} (hs : spec r t = true) {f M c n H : ℕ} (hM : M ≤ 8)
    (hn : n ≤ r+27) (h : State r n c M H) (hf : 0 < f)
    (hH : H + 1 ≤ M + (if 2*(n+c) = M*n then 1 else 0) + f) (hc : cell r t f M c n = true) :
    t.N M c ≤ n ∧ H+1 ≤ t.W M c n := by
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩ := h.basic
  have hK : H ≤ bound M c n f ∧ bound M c n f*(M-3) ≤ 2*c-n := by
    unfold bound
    by_cases h3 : M = 3
    · subst M
      change H ≤ Nat.min n (f+3) ∧ Nat.min n (f+3)*0 ≤ _
      refine ⟨le_min b4 ?_,by simp⟩
      split at hH <;> omega
    · have : Nat.beq M 3 = false := by
        cases hb : Nat.beq M 3
        · rfl
        · exact absurd (Nat.beq_eq.mp hb) h3
      rw [this]
      change H ≤ Nat.min (Nat.min n ((2*c-n)/(M-3))) _ ∧ Nat.min (Nat.min n ((2*c-n)/(M-3))) _*(M-3) ≤ _
      have hd : H ≤ (2*c-n)/(M-3) := by
        rw [Nat.le_div_iff_mul_le (by omega),mul_comm]; omega
      refine ⟨le_min (le_min b4 hd) ?_,?_⟩
      · by_cases he : 2*(n+c) = M*n
        · rw [Nat.beq_eq.mpr he]; rw [if_pos he] at hH; change H ≤ M+1+(f-1); omega
        · have : Nat.beq (2*(n+c)) (M*n) = false := by
            cases hb : Nat.beq (2*(n+c)) (M*n)
            · rfl
            · exact absurd (Nat.beq_eq.mp hb) he
          rw [this]; rw [if_neg he] at hH; change H ≤ M+0+(f-1); omega
      · exact (Nat.mul_le_mul_right _ ((min_le_left _ _).trans (min_le_right _ _))).trans
          (Nat.div_mul_le_self _ _)
  simp only [cell,or_iff,and_iff,Nat.ble_eq,Nat.blt_eq,Nat.beq_eq,heavyB_eq] at hc
  rcases hc with h1 | h1 | h1 | h1 | ⟨h1,h2⟩ | h1 | h1 | ⟨h1,h2,h3⟩ | ⟨h1,h2⟩
  · omega
  · omega
  · omega
  · omega
  · have := b8 h1; subst M
    simp only [Nat.sub_self] at *
    omega
  · omega
  · have : (M-2)*n = (M-3)*n+n := by
      rw [show M-2 = M-3+1 by omega]; ring
    omega
  · exfalso
    have a1 := (all_iff _ _).mp hs (M-4) (by omega)
    have a2 := (all_iff _ _).mp a1 (n-r-1) (by omega)
    rw [show M-4+4 = M by omega,show r+1+(n-r-1) = n by omega,or_iff,Nat.beq_eq] at a2
    rcases a2 with a2 | a2
    · omega
    · exact spec_sound h h1 hK.1 hK.2 h3 (specB_sound a2)
  · exact ⟨h1,by omega⟩

theorem mono_c {r : ℕ} {t : Tab} {f : ℕ → ℕ → ℕ → ℕ} {M : ℕ} (h : rows r t f M = true)
    {c n : ℕ} (hc : 5 ≤ c) (hn : r+1 ≤ n) (hn' : n ≤ r+27) {c' : ℕ} (hcc : c ≤ c') (hc' : c' ≤ Cx r) :
    t.W M c n ≤ t.W M c' n := by
  induction c', hcc using Nat.le_induction with
  | base => exact le_rfl
  | succ c' hcc ih =>
    have a1 := (and_iff _ _).mp ((all_iff _ _).mp h (c'+1-5) (by omega))
    have a2 := (and_iff _ _).mp ((all_iff _ _).mp a1.2 (n-r-1) (by omega))
    have a3 := ((and_iff _ _).mp a2.1).1
    rw [show c'+1-5+5 = c'+1 by omega,show r+1+(n-r-1) = n by omega,Nat.ble_eq] at a3
    exact (ih (by omega)).trans a3

theorem mono_n {r : ℕ} {t : Tab} {f : ℕ → ℕ → ℕ → ℕ} {M : ℕ} (h : rows r t f M = true)
    {c n : ℕ} (hc : 5 ≤ c) (hc' : c ≤ Cx r) (hn : r+1 ≤ n) (h0 : 0 < t.W M c n) {n' : ℕ}
    (hnn : n ≤ n') (hn' : n' ≤ r+27) : t.W M c n + 2*(n'-n) ≤ t.W M c n' := by
  induction n', hnn using Nat.le_induction with
  | base => simp
  | succ n' hnn ih =>
    have ih := ih (by omega)
    have a1 := (and_iff _ _).mp ((all_iff _ _).mp h (c-5) (by omega))
    have a2 := (and_iff _ _).mp ((all_iff _ _).mp a1.2 (n'-r) (by omega))
    have a3 := ((and_iff _ _).mp a2.1).2
    rw [show c-5+5 = c by omega,show r+1+(n'-r) = n'+1 by omega,or_iff,or_iff,Nat.ble_eq,
      Nat.beq_eq,Nat.ble_eq,Nat.add_sub_cancel] at a3
    omega

theorem monoN_c {r : ℕ} {t : Tab} {m : ℕ}
    (h : ∀ j < Cx r-4, monoN t m (j+5) = true) {c : ℕ} (hc : 5 ≤ c) {c' : ℕ} (hcc : c ≤ c')
    (hc' : c' ≤ Cx r) : t.N m c' ≤ t.N m c := by
  induction c', hcc using Nat.le_induction with
  | base => exact le_rfl
  | succ c' hcc ih =>
    have a1 := ((and_iff _ _).mp (h (c'+1-5) (by omega))).1
    rw [show c'+1-5+5 = c'+1 by omega,Nat.ble_eq] at a1
    exact a1.trans (ih (by omega))

theorem monoN_m {r : ℕ} {t : Tab}
    (h : ∀ m, 3 ≤ m → m ≤ 9 → ∀ j < Cx r-4, monoN t m (j+5) = true) {c : ℕ} (hc : 5 ≤ c)
    (hc' : c ≤ Cx r) {m : ℕ} (hm : 3 ≤ m) {m' : ℕ} (hmm : m ≤ m') (hm' : m' ≤ 9) :
    t.N m' c ≤ t.N m c := by
  induction m', hmm using Nat.le_induction with
  | base => exact le_rfl
  | succ m' hmm ih =>
    have a1 := ((and_iff _ _).mp (h (m'+1) (by omega) hm' (c-5) (by omega))).2
    rw [show c-5+5 = c by omega,or_iff,Nat.beq_eq,Nat.ble_eq,Nat.add_sub_cancel] at a1
    rcases a1 with a1 | a1
    · omega
    · exact a1.trans (ih (by omega))

/-- The checks imply the claims of the table. -/
theorem sound {r : ℕ} (hr : 5 ≤ r) {t : Tab} {f : ℕ → ℕ → ℕ → ℕ} {g : ℕ → ℕ → Bool}
    (hs : spec r t = true) (h : ∀ M, 3 ≤ M → M ≤ 8 → rows r t f M = true)
    (h9 : rows9 r t g = true)
    (hf : ∀ n c M H, State r n c M H → n ≤ r+27 → c ≤ Cx r → M ≤ 8 → 0 < f M c n ∧
      H + 1 ≤ M + (if 2*(n+c) = M*n then 1 else 0) + f M c n)
    (hg : ∀ n c M H, State r n c M H → n ≤ r+27 → c ≤ Cx r → 9 ≤ M → g c n = true) :
    Inv r t := by
  have hN : ∀ m, 3 ≤ m → m ≤ 9 → ∀ j < Cx r-4, monoN t m (j+5) = true := by
    intro m hm hm' j hj
    by_cases h8 : m ≤ 8
    · exact ((and_iff _ _).mp ((all_iff _ _).mp (h m hm h8) j hj)).1
    · rw [show m = 9 by omega]
      exact ((and_iff _ _).mp ((all_iff _ _).mp h9 j hj)).1
  intro n c M H hst hn hc
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩ := hst.basic
  have hc5 := hst.five hr
  have key : t.N (min M 9) c ≤ n ∧ (M ≤ 8 → H+1 ≤ t.W M c n) := by
    by_cases h8 : M ≤ 8
    · have a1 := ((and_iff _ _).mp ((all_iff _ _).mp (h M b3 h8) (c-5) (by omega))).2
      have a2 := ((and_iff _ _).mp ((all_iff _ _).mp a1 (n-r-1) (by omega))).2
      rw [show c-5+5 = c by omega,show r+1+(n-r-1) = n by omega] at a2
      obtain ⟨f1,f2⟩ := hf n c M H hst hn hc h8
      have := cell_sound hs h8 hn hst f1 f2 a2
      rw [min_eq_left (by omega)]
      exact ⟨this.1,fun _ => this.2⟩
    · have a1 := ((and_iff _ _).mp ((all_iff _ _).mp h9 (c-5) (by omega))).2
      have a2 := (all_iff _ _).mp a1 (n-r-1) (by omega)
      rw [show c-5+5 = c by omega,show r+1+(n-r-1) = n by omega,
        hg n c M H hst hn hc (by omega)] at a2
      simp only [cell9,or_iff,Nat.ble_eq,Nat.blt_eq] at a2
      have : 6*1 ≤ (M-3)*H := Nat.mul_le_mul (by omega) b5
      rw [min_eq_right (by omega)]
      refine ⟨?_,fun h => absurd h h8⟩
      rcases a2 with a2 | a2 | a2 | a2
      · omega
      · omega
      · exact a2
      · exact absurd a2 (by simp)
  refine ⟨fun c' h1 h2 m h3 h4 => ?_,fun h8 c' n' h1 h2 h3 h4 => ?_⟩
  · exact (monoN_c (hN m (by omega) h4) hc5 h1 h2).trans
      ((monoN_m hN hc5 hc (by omega) h3 h4).trans key.1)
  · have a1 := key.2 h8
    have a2 := mono_n (h M b3 h8) hc5 hc b1 (by omega) h3 h4
    have a3 := mono_c (h M b3 h8) hc5 (by omega : r+1 ≤ n') h4 h1 h2
    omega

theorem Cx_step {r c M n : ℕ} (hr : 6 ≤ r) (hc : c ≤ Cx r) (hM : 3 ≤ M) (h : 2*c ≤ (M-2)*n)
    (hn : n ≤ r+27) : c+1-M ≤ Cx (r-1) := by
  have a1 := Nat.le_max_right (4*(r-1)-7) (r-1+28)
  have a2 := Nat.le_max_left (4*(r-1)-7) (r-1+28)
  change r-1+28 ≤ Cx (r-1) at a1
  change 4*(r-1)-7 ≤ Cx (r-1) at a2
  have a3 : c ≤ 4*r-7 ∨ c ≤ r+28 := le_max_iff.mp hc
  by_cases h5 : 5 ≤ M
  · omega
  have : M = 3 ∨ M = 4 := by omega
  rcases this with rfl | rfl <;> omega

/-- One level from the previous one. -/
theorem step {r : ℕ} (hr : 6 ≤ r) {p t : Tab} (hp : Inv (r-1) p)
    (hs : spec r t = true) (h : ∀ M, 3 ≤ M → M ≤ 8 → rows r t (prev p) M = true)
    (h9 : rows9 r t (prev9 p) = true) : Inv r t := by
  refine sound (by omega) hs h h9 (fun n c M H hst hn hc h8 => ?_) fun n c M H hst hn hc hM => ?_
  · obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩ := hst.basic
    obtain ⟨m,c',M',H',ht,h1,h2,h3,h4⟩ := hst.step hr
    have hx := Cx_step hr hc b3 (by omega) hn
    obtain ⟨i1,i2⟩ := hp m c' M' H' ht (by omega) (by omega)
    by_cases he : M' = M
    · subst M'
      have a1 := i2 h8 (c+1-M) (n-1) (by omega) hx (by omega) (by omega)
      have a2 : p.W M (c+1-M) (n-1) ≤ prev p M c n := Nat.le_max_left _ _
      rw [if_pos rfl] at h4
      exact ⟨by omega,by omega⟩
    · have ht3 := ht.basic.2.2.1
      have a1 := i1 (c+1-M) (by omega) hx (M-1) (by omega) (by omega)
      have a2 : 2*(n-1-p.N (M-1) (c+1-M))+1 ≤ prev p M c n := by
        unfold prev
        rw [(and_iff _ _).mpr ⟨Nat.ble_eq.mpr (show 4 ≤ M by omega),
          Nat.ble_eq.mpr (show p.N (M-1) (c+1-M) ≤ n-1 by omega)⟩]
        exact Nat.le_max_right _ _
      rw [if_neg he] at h4
      exact ⟨by omega,by omega⟩
  · obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8⟩ := hst.basic
    obtain ⟨m,c',M',H',ht,h1,h2,h3,h4⟩ := hst.step hr
    have hx := Cx_step hr hc b3 (by omega) hn
    have hx' : c-8 ≤ Cx (r-1) := by
      have a1 := Nat.le_max_right (4*(r-1)-7) (r-1+28)
      have a2 := Nat.le_max_left (4*(r-1)-7) (r-1+28)
      change r-1+28 ≤ Cx (r-1) at a1
      change 4*(r-1)-7 ≤ Cx (r-1) at a2
      have a3 : c ≤ 4*r-7 ∨ c ≤ r+28 := le_max_iff.mp hc
      omega
    have ht5 := ht.five (by omega)
    have := (hp m c' M' H' ht (by omega) (by omega)).1 (c-8) (by omega) hx' 9 (min_le_right _ _) le_rfl
    exact Nat.ble_eq.mpr (by omega)

/-- The first level. -/
theorem base {t : Tab} (hs : spec 5 t = true)
    (h : ∀ M, 3 ≤ M → M ≤ 8 → rows 5 t (fun _ _ _ => 40) M = true)
    (h9 : rows9 5 t (fun _ _ => true) = true) : Inv 5 t := by
  refine sound le_rfl hs h h9 (fun n c M H hst hn hc h8 => ?_) fun _ _ _ _ _ _ _ _ => rfl
  have := hst.basic
  exact ⟨by norm_num,by omega⟩

/-- No entry with at most `2r` vertices and at most `e` edges. -/
def final (r e : ℕ) (t : Tab) : Bool :=
  all (Cx r-4) fun j => Nat.blt (2*r) (t.N 9 (j+5)) ?| Nat.blt e (t.N 9 (j+5)+(j+5))

open Classical in
/-- The conclusion for a reduced matrix at level `r` with `2r` vertices. -/
theorem no_level {r e : ℕ} (hr : 5 ≤ r) (hr' : r ≤ 27) (he : e ≤ 5*r-7) {t : Tab} (h : Inv r t)
    (hf : final r e t = true) {ι : Type} [Fintype ι] {T : Matrix ι ι ℝ} (hT : Level r T)
    (hn : Fintype.card ι = 2*r) (hd : ∑ i, deg T i ≤ 2*e) : False := by
  obtain ⟨C,hcl,h2,h3⟩ := hT.component
  obtain ⟨M,hM3,hM⟩ : ∃ M, 3 ≤ M ∧ ∀ i, deg (sub T C) i ≤ M :=
    ⟨max 3 (Finset.univ.sup (deg (sub T C))),le_max_left _ _,fun i =>
      (Finset.le_sup (f := deg (sub T C)) (Finset.mem_univ i)).trans (le_max_right _ _)⟩
  obtain ⟨m,c,M',H,ht,hm,hx,_,_⟩ := tighten_state hr hM3 _ _ _ _ le_rfl h2 h3 hM
  have hsz := ht.basic.1
  have h5 := ht.five hr
  have hc1 : Fintype.card C ≤ 2*r := by rw [Fintype.card_coe,← hn]; exact Finset.card_le_univ C
  rw [exc_eq] at hx
  have hsum : (∑ i, deg (sub T C) i) + 2*(2*r - Fintype.card C) ≤ 2*e ∨
      (∑ i, deg (sub T C) i) ≤ 2*e := by
    right
    refine le_trans ?_ hd
    refine (Finset.sum_le_sum fun i _ => deg_sub_le C i).trans ?_
    rw [Finset.sum_coe_sort C (fun i => deg T i)]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have hs2 : ∑ i, deg (sub T C) i ≤ 2*e := by omega
  have hs3 : ((∑ i, deg (sub T C) i : ℕ) : ℤ) ≤ 2*e := by exact_mod_cast hs2
  have hmc : m + c ≤ e := by
    have : (m:ℤ) ≤ Fintype.card C := by exact_mod_cast hm
    have h6 : (2*(c:ℤ)) ≤ 2*e - 2*Fintype.card C := by linarith
    omega
  have hcx : c ≤ Cx r := by
    have := Nat.le_max_left (4*r-7) (r+28)
    change 4*r-7 ≤ Cx r at this
    omega
  have a1 := (h m c M' H ht (by omega) hcx).1 c le_rfl hcx 9 (min_le_right _ _) le_rfl
  have a2 := (all_iff _ _).mp hf (c-5) (by omega)
  rw [show c-5+5 = c by omega,or_iff,Nat.blt_eq,Nat.blt_eq] at a2
  omega

#print axioms step
#print axioms no_level
end ContactProofs.PaperA.Table
