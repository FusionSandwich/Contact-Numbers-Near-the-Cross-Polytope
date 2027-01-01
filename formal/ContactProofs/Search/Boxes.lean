/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import Mathlib

/-! # Boxes for the coordinates of points around a simplex

A list of rows of real numbers is confined to a list of rows of intervals with integer ends.
A tree of cuts shows that no rows satisfy the relations of contact. -/

namespace ContactProofs.Search.Boxes

/-- An interval with integer ends. -/
abbrev I := ℤ × ℤ

def In (a : I) (x : ℝ) : Prop := (a.1 : ℝ) ≤ x ∧ x ≤ a.2
def Row (a : List I) (x : List ℝ) : Prop := List.Forall₂ In a x
def Rows (a : List (List I)) (x : List (List ℝ)) : Prop := List.Forall₂ Row a x

/-! ### Cutting -/

def upper (c : ℤ) : List I → ℕ → List I
  | [], _ => []
  | a :: r, 0 => (a.1,c) :: r
  | a :: r, k+1 => a :: upper c r k
def lower (c : ℤ) : List I → ℕ → List I
  | [], _ => []
  | a :: r, 0 => (c,a.2) :: r
  | a :: r, k+1 => a :: lower c r k

theorem Row.cut (c : ℤ) : ∀ {a : List I} {x : List ℝ} (k : ℕ), Row a x →
    Row (upper c a k) x ∨ Row (lower c a k) x
  | _, _, _, .nil => Or.inl .nil
  | _, _, 0, .cons h t => by
    rename_i a x r y
    rcases le_total x c with h1 | h1
    · exact Or.inl (.cons ⟨h.1,h1⟩ t)
    · exact Or.inr (.cons ⟨h1,h.2⟩ t)
  | _, _, k+1, .cons h t => (Row.cut c k t).imp (fun h' => .cons h h') fun h' => .cons h h'

def at' (f : List I → List I) : List (List I) → ℕ → List (List I)
  | [], _ => []
  | a :: r, 0 => f a :: r
  | a :: r, k+1 => a :: at' f r k

theorem Rows.cut (c : ℤ) (k : ℕ) : ∀ {a : List (List I)} {x : List (List ℝ)} (i : ℕ), Rows a x →
    Rows (at' (fun r => upper c r k) a i) x ∨ Rows (at' (fun r => lower c r k) a i) x
  | _, _, _, .nil => Or.inl .nil
  | _, _, 0, .cons h t => (h.cut c k).imp (fun h' => .cons h' t) fun h' => .cons h' t
  | _, _, i+1, .cons h t => (Rows.cut c k i t).imp (fun h' => .cons h h') fun h' => .cons h h'

/-! ### Products of rows -/

def dot : List ℝ → List ℝ → ℝ
  | x :: r, y :: s => x*y + dot r s
  | _, _ => 0

def least (a b : I) : ℤ := min (min (a.1*b.1) (a.1*b.2)) (min (a.2*b.1) (a.2*b.2))
def most (a b : I) : ℤ := max (max (a.1*b.1) (a.1*b.2)) (max (a.2*b.1) (a.2*b.2))

def dotLeast : List I → List I → ℤ
  | a :: r, b :: s => least a b + dotLeast r s
  | _, _ => 0
def dotMost : List I → List I → ℤ
  | a :: r, b :: s => most a b + dotMost r s
  | _, _ => 0

theorem mul_bounds {a b c d x y : ℝ} (h1 : a ≤ x) (h2 : x ≤ b) (h3 : c ≤ y) (h4 : y ≤ d) :
    min (min (a*c) (a*d)) (min (b*c) (b*d)) ≤ x*y ∧
      x*y ≤ max (max (a*c) (a*d)) (max (b*c) (b*d)) := by
  constructor
  · rcases le_total 0 y with hy | hy
    · have h : a*y ≤ x*y := mul_le_mul_of_nonneg_right h1 hy
      rcases le_total 0 a with ha | ha
      · exact (((min_le_left _ _).trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left h3 ha)).trans h
      · exact (((min_le_left _ _).trans (min_le_right _ _)).trans (mul_le_mul_of_nonpos_left h4 ha)).trans h
    · have h : b*y ≤ x*y := mul_le_mul_of_nonpos_right h2 hy
      rcases le_total 0 b with ha | ha
      · exact (((min_le_right _ _).trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left h3 ha)).trans h
      · exact (((min_le_right _ _).trans (min_le_right _ _)).trans (mul_le_mul_of_nonpos_left h4 ha)).trans h
  · rcases le_total 0 y with hy | hy
    · have h : x*y ≤ b*y := mul_le_mul_of_nonneg_right h2 hy
      rcases le_total 0 b with ha | ha
      · exact h.trans ((mul_le_mul_of_nonneg_left h4 ha).trans ((le_max_right _ _).trans (le_max_right _ _)))
      · exact h.trans ((mul_le_mul_of_nonpos_left h3 ha).trans ((le_max_left _ _).trans (le_max_right _ _)))
    · have h : x*y ≤ a*y := mul_le_mul_of_nonpos_right h1 hy
      rcases le_total 0 a with ha | ha
      · exact h.trans ((mul_le_mul_of_nonneg_left h4 ha).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · exact h.trans ((mul_le_mul_of_nonpos_left h3 ha).trans ((le_max_left _ _).trans (le_max_left _ _)))

theorem dot_bounds : ∀ {a b : List I} {x y : List ℝ}, Row a x → Row b y →
    (dotLeast a b : ℝ) ≤ dot x y ∧ dot x y ≤ dotMost a b
  | _, _, _, _, .nil, _ => by simp [dotLeast,dotMost,dot]
  | _, _, _, _, .cons _ _, .nil => by simp [dotLeast,dotMost,dot]
  | _, _, _, _, .cons h t, .cons h' t' => by
    obtain ⟨h1,h2⟩ := dot_bounds t t'
    obtain ⟨h3,h4⟩ := mul_bounds h.1 h.2 h'.1 h'.2
    simp only [dotLeast,dotMost,dot,least,most]
    push_cast
    exact ⟨add_le_add h3 h1,add_le_add h4 h2⟩

/-! ### The norm relation -/

def sumLo : List I → ℤ
  | [] => 0
  | a :: r => a.1 + sumLo r
def sumHi : List I → ℤ
  | [] => 0
  | a :: r => a.2 + sumHi r
def sqLo : List I → ℤ
  | [] => 0
  | a :: r => a.1*a.1 + sqLo r
def sqHi : List I → ℤ
  | [] => 0
  | a :: r => a.2*a.2 + sqHi r
def nonneg : List I → Bool
  | [] => true
  | a :: r => decide (0 ≤ a.1) && nonneg r
def sq (x : List ℝ) : ℝ := (x.map fun t => t*t).sum

theorem sum_bounds : ∀ {a : List I} {x : List ℝ}, Row a x →
    (sumLo a : ℝ) ≤ x.sum ∧ x.sum ≤ sumHi a
  | _, _, .nil => by simp [sumLo,sumHi]
  | _, _, .cons h t => by
    obtain ⟨h1,h2⟩ := sum_bounds t
    simp only [sumLo,sumHi,List.sum_cons]
    push_cast
    exact ⟨add_le_add h.1 h1,add_le_add h.2 h2⟩

theorem sq_bounds : ∀ {a : List I} {x : List ℝ}, Row a x → nonneg a = true →
    (sqLo a : ℝ) ≤ sq x ∧ sq x ≤ sqHi a
  | _, _, .nil, _ => by simp [sqLo,sqHi,sq]
  | _, _, .cons h t, hn => by
    simp only [nonneg,Bool.and_eq_true,decide_eq_true_eq] at hn
    obtain ⟨h1,h2⟩ := sq_bounds t hn.2
    have h0 : (0:ℝ) ≤ _ := Int.cast_nonneg hn.1
    simp only [sqLo,sqHi,sq,List.map_cons,List.sum_cons] at h1 h2 ⊢
    push_cast
    exact ⟨add_le_add (mul_self_le_mul_self h0 h.1) h1,
      add_le_add (mul_self_le_mul_self (h0.trans h.1) h.2) h2⟩

/-- Least and greatest square on an interval. -/
def low2 (a : I) : ℤ := if 0 ≤ a.1 then a.1*a.1 else if a.2 ≤ 0 then a.2*a.2 else 0
def high2 (a : I) : ℤ := max (a.1*a.1) (a.2*a.2)

theorem square_bounds {a : I} {x : ℝ} (h : In a x) : (low2 a : ℝ) ≤ x*x ∧ x*x ≤ high2 a := by
  constructor
  · unfold low2
    split_ifs with h1 h2
    · push_cast
      exact mul_self_le_mul_self (Int.cast_nonneg h1) h.1
    · push_cast
      have h3 : (a.2 : ℝ) ≤ 0 := Int.cast_nonpos.mpr h2
      nlinarith [h.2]
    · push_cast; exact mul_self_nonneg x
  · unfold high2
    push_cast
    rcases le_total 0 x with hx | hx
    · exact (mul_self_le_mul_self hx h.2).trans (le_max_right _ _)
    · refine le_trans ?_ (le_max_left _ _)
      nlinarith [h.1]

/-! ### The relations -/

/-- One point in units `1/D`: a signed coordinate first, then coordinates at the anchors. -/
def Site (b D : ℕ) : List ℝ → Prop
  | [] => True
  | t :: v => v.sum < D ∧ (b:ℝ)*((D-v.sum)*(D-v.sum) - sq v) + D*D = b*(t*t)

/-- The relations between two points. -/
def Touch (b D : ℕ) (x y : List ℝ) (c : Bool) : Prop :=
  (b:ℝ)*dot x y ≤ D*D ∧ (c = true → (b:ℝ)*dot x y = D*D)

def noSite (b D : ℕ) : List I → Bool
  | [] => false
  | t :: v => nonneg v && (decide ((D:ℤ) ≤ sumLo v) ||
      (decide ((b:ℤ)*((D-sumLo v)*(D-sumLo v) - sqLo v) + D*D < b*low2 t)) ||
      (decide (sumHi v ≤ D) && decide ((b:ℤ)*high2 t < b*((D-sumHi v)*(D-sumHi v) - sqHi v) + D*D)))

theorem noSite_sound {b D : ℕ} : ∀ {a : List I} {x : List ℝ}, Row a x → noSite b D a = true →
    ¬ Site b D x
  | _, _, .nil, h => by simp [noSite] at h
  | _, _, .cons ht hv, h => by
    rename_i t x v y
    rintro ⟨h1,h2⟩
    simp only [noSite,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
    obtain ⟨hn,h⟩ := h
    obtain ⟨h3,h4⟩ := sum_bounds hv
    obtain ⟨h5,h6⟩ := sq_bounds hv hn
    obtain ⟨h7,h8⟩ := square_bounds ht
    have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
    rcases h with (h | h) | ⟨h,h'⟩
    · have : (D:ℝ) ≤ sumLo v := by exact_mod_cast h
      linarith
    · have h9 : (b:ℝ)*((D-sumLo v)*(D-sumLo v) - sqLo v) + D*D < b*low2 t := by exact_mod_cast h
      have h10 : (D-y.sum)*(D-y.sum) ≤ ((D:ℝ)-sumLo v)*(D-sumLo v) :=
        mul_self_le_mul_self (by linarith) (by linarith)
      have h11 := mul_le_mul_of_nonneg_left (show (D-y.sum)*(D-y.sum) - sq y ≤
        ((D:ℝ)-sumLo v)*(D-sumLo v) - sqLo v by linarith) hb
      have h12 := mul_le_mul_of_nonneg_left h7 hb
      linarith
    · have h9 : (b:ℝ)*high2 t < b*((D-sumHi v)*(D-sumHi v) - sqHi v) + D*D := by exact_mod_cast h'
      have h0 : (sumHi v : ℝ) ≤ D := by exact_mod_cast h
      have h10 : ((D:ℝ)-sumHi v)*(D-sumHi v) ≤ (D-y.sum)*(D-y.sum) :=
        mul_self_le_mul_self (by linarith) (by linarith)
      have h11 := mul_le_mul_of_nonneg_left (show ((D:ℝ)-sumHi v)*(D-sumHi v) - sqHi v ≤
        (D-y.sum)*(D-y.sum) - sq y by linarith) hb
      have h12 := mul_le_mul_of_nonneg_left h8 hb
      linarith

def noPair (b D : ℕ) (x y : List I) (c : Bool) : Bool :=
  decide ((D:ℤ)*D < b*dotLeast x y) || (c && decide ((b:ℤ)*dotMost x y < D*D))

theorem noPair_sound {b D : ℕ} {a a' : List I} {x y : List ℝ} {c : Bool} (hx : Row a x)
    (hy : Row a' y) (h : noPair b D a a' c = true) : ¬ Touch b D x y c := by
  rintro ⟨h1,h2⟩
  obtain ⟨h3,h4⟩ := dot_bounds hx hy
  have hb : (0:ℝ) ≤ b := Nat.cast_nonneg b
  simp only [noPair,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | ⟨rfl,h⟩
  · have h5 : (D:ℝ)*D < b*dotLeast a a' := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h3 hb
    linarith
  · have h5 : (b:ℝ)*dotMost a a' < D*D := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h4 hb
    linarith [h2 rfl]

/-! ### Trees of cuts -/

inductive Cuts
  | site (i : ℕ)
  | pair (i j : ℕ)
  | cut (i k : ℕ) (c : ℤ) (l r : Cuts)

def nth {α : Type} (z : α) : List α → ℕ → α
  | [], _ => z
  | a :: _, 0 => a
  | _ :: r, k+1 => nth z r k

theorem Rows.nth : ∀ {a : List (List I)} {x : List (List ℝ)} (i : ℕ), Rows a x →
    Row (nth [] a i) (nth [] x i)
  | _, _, _, .nil => .nil
  | _, _, 0, .cons h _ => h
  | _, _, i+1, .cons _ t => Rows.nth i t

/-- `touch i j` says whether the points `i` and `j` are in contact; `apart` that they differ. -/
def Cuts.ok (b D : ℕ) (touch apart : ℕ → ℕ → Bool) : Cuts → List (List I) → Bool
  | .site i, B => noSite b D (nth [] B i)
  | .pair i j, B => apart i j && noPair b D (nth [] B i) (nth [] B j) (touch i j)
  | .cut i k c l r, B => l.ok b D touch apart (at' (fun a => upper c a k) B i) &&
      r.ok b D touch apart (at' (fun a => lower c a k) B i)

theorem Cuts.sound {b D : ℕ} {touch apart : ℕ → ℕ → Bool} {x : List (List ℝ)}
    (h1 : ∀ i, Site b D (Boxes.nth [] x i))
    (h2 : ∀ i j, apart i j = true → Touch b D (Boxes.nth [] x i) (Boxes.nth [] x j) (touch i j)) :
    ∀ (t : Cuts) (B : List (List I)), t.ok b D touch apart B = true → ¬ Rows B x
  | .site i, B, h, hB => noSite_sound (hB.nth i) h (h1 i)
  | .pair i j, B, h, hB => by
    simp only [Cuts.ok,Bool.and_eq_true] at h
    exact noPair_sound (hB.nth i) (hB.nth j) h.2 (h2 i j h.1)
  | .cut i k c l r, B, h, hB => by
    simp only [Cuts.ok,Bool.and_eq_true] at h
    rcases hB.cut c k i with h' | h'
    · exact Cuts.sound h1 h2 l _ h.1 h'
    · exact Cuts.sound h1 h2 r _ h.2 h'

end ContactProofs.Search.Boxes
