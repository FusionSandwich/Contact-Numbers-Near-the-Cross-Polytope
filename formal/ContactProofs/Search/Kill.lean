/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Boxes
import ContactProofs.Search.Bits
import ContactProofs.PaperA.FiveChart

/-! # Graphs that no thirteen points of dimension five have -/

open Finset
namespace ContactProofs.Search
open Boxes PaperA

/-- The list `f 0, …, f (n-1)`. -/
def listOf {α : Type} : (ℕ → α) → ℕ → List α
  | _, 0 => []
  | f, n+1 => f 0 :: listOf (fun k => f (k+1)) n

theorem nth_listOf {α : Type} (z : α) : ∀ (f : ℕ → α) (n i : ℕ),
    nth z (listOf f n) i = if i < n then f i else z
  | _, 0, _ => by simp [listOf,nth]
  | f, n+1, 0 => by simp [listOf,nth]
  | f, n+1, i+1 => by simp [listOf,nth,nth_listOf z _ n i]

theorem listOf_congr {α : Type} : ∀ {f g : ℕ → α} {n : ℕ}, (∀ i < n, f i = g i) →
    listOf f n = listOf g n
  | _, _, 0, _ => rfl
  | f, g, n+1, h => by
    rw [listOf,listOf,h 0 (by omega),listOf_congr fun i hi => h (i+1) (by omega)]

theorem sum_listOf : ∀ (f : ℕ → ℝ) (n : ℕ), (listOf f n).sum = ∑ i : Fin n, f i
  | _, 0 => by simp [listOf]
  | f, n+1 => by simp [listOf,sum_listOf _ n,Fin.sum_univ_succ]

theorem sq_listOf : ∀ (f : ℕ → ℝ) (n : ℕ), Boxes.sq (listOf f n) = ∑ i : Fin n, f i * f i
  | _, 0 => by simp [listOf,Boxes.sq]
  | f, n+1 => by
    have := sq_listOf (fun k => f (k+1)) n
    rw [Boxes.sq] at this
    simp [listOf,Boxes.sq,this,Fin.sum_univ_succ]

theorem dot_listOf : ∀ (f g : ℕ → ℝ) (n : ℕ), dot (listOf f n) (listOf g n) = ∑ i : Fin n, f i * g i
  | _, _, 0 => by simp [listOf,dot]
  | f, g, n+1 => by simp [listOf,dot,dot_listOf _ _ n,Fin.sum_univ_succ]

theorem forall_listOf {α β : Type} {R : α → β → Prop} : ∀ {f : ℕ → α} {g : ℕ → β} {n : ℕ},
    (∀ i < n, R (f i) (g i)) → List.Forall₂ R (listOf f n) (listOf g n)
  | _, _, 0, _ => .nil
  | _, _, _+1, h => .cons (h 0 (by omega)) (forall_listOf fun i hi => h (i+1) (by omega))

/-- A way to rule out one graph: the number of anchors, the order of the labels, the cuts. -/
structure Plan where
  b : ℕ
  o : List ℕ
  t : Cuts

abbrev unit : ℕ := 1000000

/-- Adjacency of the labels at two places of the order. -/
def link' (A : ℕ) (o : List ℕ) (i j : ℕ) : Bool := tb (row A (nth 0 o i)) (nth 0 o j)

/-- The first box. The extra coordinate of the first further point is nonnegative. -/
def first (A b : ℕ) (o : List ℕ) : List (List I) :=
  listOf (fun i => ((if i = 0 ∨ b = 6 then 0 else -1100000), (if b = 6 then 0 else 1100000)) ::
    listOf (fun k => (0,if link' A o (b+i) k then 1000000 else 0)) b) (13-b)

def Plan.ok (p : Plan) (A : ℕ) : Bool :=
  (Nat.beq p.b 5 || Nat.beq p.b 6) &&
  ((List.range 13).all fun i => Nat.ble (nth 0 p.o i) 12 &&
    (List.range i).all fun j => !Nat.beq (nth 0 p.o i) (nth 0 p.o j) &&
      (Nat.ble p.b i || !link' A p.o i j)) &&
  p.t.ok p.b unit (fun i j => !link' A p.o (p.b+i) (p.b+j))
    (fun i j => !Nat.beq i j && (Nat.ble (Nat.succ i) (13-p.b) && Nat.ble (Nat.succ j) (13-p.b)))
    (first A p.b p.o)

theorem Plan.sound {A : ℕ} {p : Plan} (h : p.ok A = true) {y : Fin 13 → E 5}
    (hs : ∀ i j, i ≠ j → 1 ≤ dist (y i) (y j))
    (hA : ∀ i j : Fin 13, tb (row A i) j = true ↔ i = j ∨ dist (y i) (y j) ≠ 1) : False := by
  obtain ⟨b,o,t⟩ := p
  simp only [Plan.ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff,List.all_eq_true,List.mem_range,
    ble_iff,Bool.not_eq_true'] at h
  obtain ⟨⟨hb,ho⟩,ht⟩ := h
  have hb0 : 0 < b := by omega
  have hbR : (0:ℝ) < b := by exact_mod_cast hb0
  -- the points in the order of the plan
  let z : ℕ → E 5 := fun i => y (Fin.ofNat 13 (nth 0 o i))
  have hval (i : ℕ) (hi : i < 13) : (Fin.ofNat 13 (nth 0 o i)).val = nth 0 o i :=
    Nat.mod_eq_of_lt (by have := (ho i hi).1; omega)
  have hne (i j : ℕ) (hi : i < 13) (hj : j < 13) (hij : i ≠ j) : nth 0 o i ≠ nth 0 o j := by
    rcases lt_or_gt_of_ne hij with h | h
    · have := ((ho j hj).2 i h).1
      intro he
      rw [he,Nat.beq_refl] at this
      exact absurd this (by simp)
    · have := ((ho i hi).2 j h).1
      intro he
      rw [he,Nat.beq_refl] at this
      exact absurd this (by simp)
  have hfin (i j : ℕ) (hi : i < 13) (hj : j < 13) (hij : i ≠ j) :
      Fin.ofNat 13 (nth 0 o i) ≠ Fin.ofNat 13 (nth 0 o j) := fun h => hne i j hi hj hij (by
    rw [← hval i hi,← hval j hj,h])
  have hsep (i j : ℕ) (hi : i < 13) (hj : j < 13) (hij : i ≠ j) : 1 ≤ dist (z i) (z j) :=
    hs _ _ (hfin i j hi hj hij)
  have hlink (i j : ℕ) (hi : i < 13) (hj : j < 13) (hij : i ≠ j) :
      link' A o i j = false ↔ dist (z i) (z j) = 1 := by
    have h1 := hA (Fin.ofNat 13 (nth 0 o i)) (Fin.ofNat 13 (nth 0 o j))
    rw [hval i hi,hval j hj] at h1
    change tb (row A (nth 0 o i)) (nth 0 o j) = false ↔ _
    rw [← Bool.not_eq_true,h1,or_iff_right (hfin i j hi hj hij),not_not]
  let p : Fin b → E 5 := fun k => z k
  have hp : ∀ i j : Fin b, i ≠ j → dist (p i) (p j) = 1 := by
    have key (i j : ℕ) (hi : i < b) (h : j < i) : dist (z i) (z j) = 1 := by
      refine (hlink i j (by omega) (by omega) (by omega)).mp ?_
      exact (((ho i (by omega)).2 j h).2).resolve_left (by omega)
    intro i j hij
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · rw [dist_comm]; exact key j i j.2 h
    · exact key i j i.2 h
  obtain ⟨l,hl0,hl⟩ : ∃ l : E 5 → ℝ, (b = 6 → ∀ x, l x = 0) ∧ (∀ x y, ∑ k, gap p x k * gap p y k +
      l x * l y = load p x * load p y / b + (1 - dist x y^2)) ∧ 0 ≤ l (z b) := by
    obtain ⟨l,h1,h2⟩ := exists_height hp (by norm_num) hb
    rcases le_total 0 (l (z b)) with h | h
    · exact ⟨l,h1,h2,h⟩
    · refine ⟨fun x => -l x,fun h' x => by simp [h1 h' x],fun x y => ?_,neg_nonneg.mpr h⟩
      rw [neg_mul_neg]; exact h2 x y
  obtain ⟨hl,hlp⟩ := hl
  have hgap (i : ℕ) (hi : i < 13-b) (k : Fin b) : 0 ≤ gap p (z (b+i)) k := by
    have := hsep (b+i) k (by omega) (by omega) (by omega)
    have h1 : 1 ≤ dist (z (b+i)) (z k)^2 := one_le_pow₀ this
    change 0 ≤ dist (z (b+i)) (z k)^2 - 1
    linarith
  have hload (i : ℕ) (hi : i < 13-b) : 1 ≤ load p (z (b+i)) :=
    le_add_of_nonneg_right (sum_nonneg fun k _ => hgap i hi k)
  -- the rows of coordinates
  let v : ℕ → ℕ → ℝ := fun i k => unit*((dist (z (b+i)) (z k)^2 - 1)/load p (z (b+i)))
  let s : ℕ → ℝ := fun i => unit*(l (z (b+i))/load p (z (b+i)))
  let x : List (List ℝ) := listOf (fun i => s i :: listOf (v i) b) (13-b)
  have hU : (0:ℝ) < (unit:ℕ) := by norm_num [unit]
  have hv (i : ℕ) : ∑ k : Fin b, v i k = unit*((∑ k, gap p (z (b+i)) k)/load p (z (b+i))) := by
    rw [sum_div,mul_sum]; rfl
  have hsum (i : ℕ) (hi : i < 13-b) : (unit:ℝ) - ∑ k : Fin b, v i k = unit/load p (z (b+i)) := by
    have h1 : load p (z (b+i)) ≠ 0 := by linarith [hload i hi]
    rw [hv,show ∑ k, gap p (z (b+i)) k = load p (z (b+i)) - 1 by rw [load]; ring]
    field_simp
    ring
  have hpair (i j : ℕ) : s i*s j + ∑ k : Fin b, v i k*v j k = (unit:ℝ)^2 *
      ((∑ k, gap p (z (b+i)) k * gap p (z (b+j)) k + l (z (b+i))*l (z (b+j)))/
        (load p (z (b+i))*load p (z (b+j)))) := by
    have (k : Fin b) : v i k*v j k = (unit:ℝ)^2/(load p (z (b+i))*load p (z (b+j))) *
        (gap p (z (b+i)) k * gap p (z (b+j)) k) := by
      change _*((gap p (z (b+i)) k)/_)*(_*((gap p (z (b+j)) k)/_)) = _
      ring
    rw [sum_congr rfl fun k _ => this k,← mul_sum]
    change _*(_/_)*(_*(_/_)) + _ = _
    ring
  have hself (i : ℕ) (hi : i < 13-b) : (b:ℝ)*(s i*s i + ∑ k : Fin b, v i k*v i k) =
      unit^2 + b*(unit/load p (z (b+i)))^2 := by
    have h1 : load p (z (b+i)) ≠ 0 := by linarith [hload i hi]
    rw [hpair,hl,dist_self]
    field_simp
    ring
  have hrow (i : ℕ) : nth [] x i = if i < 13-b then s i :: listOf (v i) b else [] :=
    nth_listOf _ _ _ _
  refine Cuts.sound (b := b) (D := unit) (x := x) (fun i => ?_) (fun i j hij => ?_) t _ ht ?_
  · rw [hrow]
    split_ifs with hi
    · have h1 : 0 < load p (z (b+i)) := by linarith [hload i hi]
      have h2 := hsum i hi
      refine ⟨?_,?_⟩
      · rw [sum_listOf]
        exact sub_pos.mp (h2.symm ▸ div_pos hU h1)
      · rw [sum_listOf,sq_listOf,h2]
        linear_combination -(hself i hi)
    · trivial
  · simp only [Bool.and_eq_true,Bool.not_eq_true',ble_iff] at hij
    obtain ⟨h0,hi,hj⟩ := hij
    have hij : i ≠ j := by
      rintro rfl
      rw [Nat.beq_refl] at h0
      exact absurd h0 (by simp)
    have hQ : 0 < load p (z (b+i))*load p (z (b+j)) :=
      mul_pos (by linarith [hload i hi]) (by linarith [hload j hj])
    rw [hrow,hrow,if_pos (show i < 13-b by omega),if_pos (show j < 13-b by omega)]
    have h1 : (b:ℝ)*dot (s i :: listOf (v i) b) (s j :: listOf (v j) b) = unit*unit +
        unit^2*(b*(1 - dist (z (b+i)) (z (b+j))^2)/(load p (z (b+i))*load p (z (b+j)))) := by
      rw [dot,dot_listOf,hpair,hl]
      have h3 : load p (z (b+i)) ≠ 0 := by linarith [hload i hi]
      have h4 : load p (z (b+j)) ≠ 0 := by linarith [hload j hj]
      field_simp
    have h2 := hsep (b+i) (b+j) (by omega) (by omega) (by omega)
    refine ⟨?_,fun hc => ?_⟩
    · rw [h1]
      have h3 : b*(1 - dist (z (b+i)) (z (b+j))^2)/(load p (z (b+i))*load p (z (b+j))) ≤ 0 := by
        refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hbR.le ?_) hQ.le
        have := one_le_pow₀ h2 (n := 2)
        linarith
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (unit:ℝ)) h3
      linarith
    · simp only [Bool.not_eq_true'] at hc
      rw [h1,(hlink (b+i) (b+j) (by omega) (by omega) (by omega)).mp hc]
      ring
  · refine forall_listOf fun i hi => ?_
    have h1 : 0 < load p (z (b+i)) := by linarith [hload i hi]
    refine .cons ?_ (forall_listOf fun k hk => ?_)
    · have h2 : s i^2 ≤ (1100000:ℝ)^2 := by
        have h3 := hself i hi
        have h4 : 0 ≤ ∑ k : Fin b, v i k*v i k := sum_nonneg fun k _ => mul_self_nonneg _
        have h5 : (unit/load p (z (b+i)))^2 ≤ (unit:ℝ)^2 :=
          pow_le_pow_left₀ (div_nonneg hU.le h1.le) (div_le_self hU.le (hload i hi)) 2
        have h6 : (5:ℝ) ≤ b := by exact_mod_cast (show 5 ≤ b by omega)
        have h7 : (unit:ℝ) = 1000000 := by norm_num [unit]
        have h8 : (b:ℝ)*(s i^2) ≤ b*(1100000:ℝ)^2 := by
          rw [h7] at h3 h5
          nlinarith
        exact le_of_mul_le_mul_left h8 hbR
      have h3 := abs_le_of_sq_le_sq' h2 (by norm_num)
      by_cases h6 : b = 6
      · have : s i = 0 := by change _*(l _/_) = _; rw [hl0 h6]; simp
        simp [h6,In,this]
      · rcases Nat.eq_zero_or_pos i with rfl | hi0
        · have : 0 ≤ s 0 := mul_nonneg hU.le (div_nonneg hlp h1.le)
          simp only [h6,In,true_or,if_true,if_false]
          push_cast
          exact ⟨this,h3.2⟩
        · simp only [h6,In,hi0.ne',or_self,if_false]
          push_cast
          exact h3
    · have h2 : (0:ℝ) ≤ dist (z (b+i)) (z k)^2 - 1 := hgap i hi ⟨k,hk⟩
      have h3 : dist (z (b+i)) (z k)^2 - 1 ≤ load p (z (b+i)) := by
        have := single_le_sum (f := fun k => gap p (z (b+i)) k) (fun k _ => hgap i hi k)
          (mem_univ (⟨k,hk⟩ : Fin b))
        change gap p (z (b+i)) ⟨k,hk⟩ ≤ 1 + _
        linarith
      split_ifs with hc
      · refine ⟨?_,?_⟩
        · push_cast; exact mul_nonneg hU.le (div_nonneg h2 h1.le)
        · have := mul_le_mul_of_nonneg_left ((div_le_one h1).mpr h3) hU.le
          push_cast
          exact this.trans (by norm_num [unit])
      · have h4 := (hlink (b+i) k (by omega) (by omega) (by omega)).mp (Bool.not_eq_true _ ▸ hc)
        have : v i k = 0 := by change _*((dist _ _^2 - 1)/_) = _; rw [h4]; simp
        rw [this]
        simp [In]

#print axioms Plan.sound
end ContactProofs.Search
