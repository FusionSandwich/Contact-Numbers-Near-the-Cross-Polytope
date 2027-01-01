/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourTwo
import ContactProofs.PaperA.FourCore

/-! # The four additions of a maximal configuration: contacts and coordinates -/

open Classical Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

theorem SecondRigid.congruent {X Y : Finset (E d)} (h : SecondRigid X) (g : Congruent X Y) : SecondRigid Y := by
  obtain ⟨f,rfl⟩ := g
  intro v w hv hw
  let F := f.toRealAffineIsometryEquiv
  let L := F.linearIsometryEquiv
  have hF : ∀ x y, f x - f y = L (x - y) := by
    intro x y
    have := F.map_vsub x y
    simpa [F,L] using this.symm
  obtain ⟨b,W,hW,he⟩ := h (fun x => L.symm (v (f x))) (fun x => L.symm (w (f x))) (by
    intro x hx y hy hxy
    have := hv _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) (by rw [f.isometry.dist_eq]; exact hxy)
    rw [hF] at this
    rw [← map_sub, ← L.inner_map_map, L.apply_symm_apply]
    exact this) (by
    intro x hx y hy hxy
    have := hw _ (mem_image_of_mem f hx) _ (mem_image_of_mem f hy) (by rw [f.isometry.dist_eq]; exact hxy)
    rw [hF] at this
    rw [← map_sub, ← map_sub, ← L.inner_map_map, L.apply_symm_apply, L.symm.norm_map]
    exact this)
  refine ⟨L b - L (W (L.symm (f 0))),
    L.toLinearEquiv.toLinearMap ∘ₗ W ∘ₗ L.symm.toLinearEquiv.toLinearMap,?_,?_⟩
  · intro x
    have := hW (L.symm x)
    rw [← L.inner_map_map, L.apply_symm_apply] at this
    simpa using this
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    have h1 := congrArg L (he x hx)
    rw [L.apply_symm_apply, map_add] at h1
    have h2 : L.symm (f x) = x + L.symm (f 0) := by
      have := hF x 0
      rw [sub_zero] at this
      rw [← sub_eq_iff_eq_add, ← map_sub, this, L.symm_apply_apply]
    rw [h1]
    simp [h2, map_add]

/-- The four additions in order of the number of their free positions. -/
theorem four_label (hn : X.card = 2*d+4) (hc : cross d ⊆ X) :
    ∃ p : Fin 4 → E d, Function.Injective p ∧ (∀ i, p i ∉ cross d) ∧
      (∀ x, x ∈ X ↔ x ∈ cross d ∨ ∃ i, x = p i) ∧ Monotone fun i => d - degree (cross d) (p i) := by
  have hA : (X \ cross d).card = 4 := by rw [card_sdiff_of_subset hc, hn, cross_card]; omega
  let e := (X \ cross d).equivFinOfCardEq hA
  let m : Fin 4 → ℕ := fun i => d - degree (cross d) (e.symm i : E d)
  let σ := Tuple.sort m
  refine ⟨fun i => (e.symm (σ i) : E d),?_,?_,?_,?_⟩
  · intro i j h
    exact σ.injective (e.symm.injective (Subtype.ext h))
  · exact fun i => (mem_sdiff.mp (e.symm (σ i)).2).2
  · intro x
    constructor
    · intro hx
      by_cases hx' : x ∈ cross d
      · exact Or.inl hx'
      · refine Or.inr ⟨σ.symm (e ⟨x,mem_sdiff.mpr ⟨hx,hx'⟩⟩),?_⟩
        simp
    · rintro (hx | ⟨i,rfl⟩)
      · exact hc hx
      · exact (mem_sdiff.mp (e.symm (σ i)).2).1
  · exact Tuple.monotone_sort m

/-- The contacts of four additions. -/
theorem four_count {p : Fin 4 → E d} (hp : Function.Injective p) (hx : ∀ i, p i ∉ cross d)
    (hX : ∀ x, x ∈ X ↔ x ∈ cross d ∨ ∃ i, x = p i) :
    let t := fun i j => if dist (p i) (p j) = 1 then 1 else 0
    contacts X = 2*d*(d-1) + (degree (cross d) (p 0) + degree (cross d) (p 1) + degree (cross d) (p 2) +
      degree (cross d) (p 3)) + (t 1 0 + t 2 0 + t 2 1 + t 3 0 + t 3 1 + t 3 2) := by
  intro t
  have h : X = insert (p 3) (insert (p 2) (insert (p 1) (insert (p 0) (cross d)))) := by
    ext x
    rw [hX]
    have h4 : (∃ i, x = p i) ↔ x = p 0 ∨ x = p 1 ∨ x = p 2 ∨ x = p 3 := by
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp
      · rintro (h | h | h | h) <;> exact ⟨_,h⟩
    rw [h4]
    simp only [mem_insert]
    tauto
  have n : ∀ i j : Fin 4, i ≠ j → p i ≠ p j := fun i j h h' => h (hp h')
  have h0 := hx 0
  have h1 : p 1 ∉ insert (p 0) (cross d) := by simp [hx, n 1 0 (by decide)]
  have h2 : p 2 ∉ insert (p 1) (insert (p 0) (cross d)) := by simp [hx, n 2 0 (by decide), n 2 1 (by decide)]
  have h3 : p 3 ∉ insert (p 2) (insert (p 1) (insert (p 0) (cross d))) := by
    simp [hx, n 3 0 (by decide), n 3 1 (by decide), n 3 2 (by decide)]
  rw [h, contacts_insert h3, contacts_insert h2, contacts_insert h1, contacts_insert h0, cross_contacts,
    degree_insert h2, degree_insert h1, degree_insert h1, degree_insert h0, degree_insert h0, degree_insert h0]
  simp only [t]
  ring

/-- All possibilities for the free positions and contacts of the four additions. -/
theorem four_table (hd : 8 ≤ d) (hX : Separated X) (hf : contacts X = fourValue d) (hc : cross d ⊆ X)
    {p : Fin 4 → E d} (hp : Function.Injective p) (hx : ∀ i, p i ∉ cross d)
    (hm : ∀ x, x ∈ X ↔ x ∈ cross d ∨ ∃ i, x = p i) (hmono : Monotone fun i => d - degree (cross d) (p i)) :
    let m := fun i => d - degree (cross d) (p i)
    let T := fun i j => dist (p i) (p j) = 1
    (∀ i, m i = 0) ∨ ¬ Values.OddSquare d ∧
      ((∀ i, m i = 1) ∧ (∀ i j, i ≠ j → T i j) ∨
        m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 0 ∧ m 3 = 1 ∧ T 3 0 ∨
        m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1 ∧ m 3 = 1 ∧ T 2 0 ∧ T 3 0 ∨
        m 0 = 0 ∧ m 1 = 0 ∧ m 2 = 1 ∧ m 3 = 2 ∧ T 2 0 ∧ T 3 0 ∧ T 3 2) := by
  intro m T
  have hsep : ∀ i, ∀ z ∈ cross d, 1 ≤ dist (p i) z := fun i z hz =>
    hX ((hm _).mpr (Or.inr ⟨i,rfl⟩)) (hc hz) fun h => hx i (h ▸ hz)
  have hdeg : ∀ i, degree (cross d) (p i) + m i = d := fun i => by
    have := (cross_bound (by omega) (hsep i)).1
    simp only [m]; omega
  have hcount := four_count hp hx hm
  rw [hf] at hcount
  have hv : 2*d*(d-1) + 2*d = 2*d^2 := by
    obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ d by omega)
    rw [Nat.add_sub_cancel_left]; ring
  have d0 := hdeg 0
  have d1 := hdeg 1
  have d2 := hdeg 2
  have d3 := hdeg 3
  have o1 : m 0 ≤ m 1 := hmono (by decide)
  have o2 : m 1 ≤ m 2 := hmono (by decide)
  have o3 : m 2 ≤ m 3 := hmono (by decide)
  have tb : ∀ i j, (if T i j then 1 else 0) ≤ 1 := fun i j => by split <;> omega
  have ht : ∀ i j, (if T i j then 1 else 0) = 1 → T i j := fun i j h => by
    by_contra h'; rw [if_neg h'] at h; omega
  have ht0 : ∀ i j, ¬ T i j → (if T i j then 1 else 0) = 0 := fun i j h => if_neg h
  change _ = _ + _ + ((if T 1 0 then 1 else 0) + (if T 2 0 then 1 else 0) + (if T 2 1 then 1 else 0) +
    (if T 3 0 then 1 else 0) + (if T 3 1 then 1 else 0) + (if T 3 2 then 1 else 0)) at hcount
  have b10 := tb 1 0
  have b20 := tb 2 0
  have b21 := tb 2 1
  have b30 := tb 3 0
  have b31 := tb 3 1
  have b32 := tb 3 2
  by_cases ho : Values.OddSquare d
  · left
    rw [fourValue, if_pos ho] at hcount
    have : m 3 = 0 := by omega
    intro i
    have := hmono (Fin.le_last i)
    change m i ≤ m 3 at this
    omega
  right
  refine ⟨ho,?_⟩
  rw [fourValue, if_neg ho] at hcount
  have hcap : ∀ i, m i = 0 → ∃ s, p i = cap s := fun i h =>
    (cross_bound (by omega) (hsep i)).2.mp (by have := hdeg i; omega)
  have hcc : ∀ i j, m i = 0 → m j = 0 → (if T i j then 1 else 0) = 0 := by
    intro i j hi hj
    obtain ⟨s,hs⟩ := hcap i hi
    obtain ⟨t,ht'⟩ := hcap j hj
    refine ht0 i j fun h => no_cap_contact (by omega) ho s t ?_
    rw [← hs, ← ht']; exact h
  have htri : ∀ i j k, m i = 1 → m j = 1 → m k = 0 →
      (if T i j then 1 else 0) + (if T i k then 1 else 0) + (if T j k then 1 else 0) ≤ 2 := by
    intro i j k hi hj hk
    by_contra! h
    have h1 := tb i j
    have h2 := tb i k
    have h3 := tb j k
    obtain ⟨s,hs⟩ := hcap k hk
    have miss : ∀ i, m i = 1 → OneMiss (p i) := fun i h => ⟨hsep i,by have := hdeg i; omega⟩
    exact many_triangle d hd ho s _ _ (miss i hi) (miss j hj) (hs ▸ ht i k (by omega)) (hs ▸ ht j k (by omega))
      (ht i j (by omega))
  have sy : ∀ i j, T i j → T j i := fun i j h => by simp only [T] at h ⊢; rw [dist_comm]; exact h
  rcases Nat.eq_zero_or_pos (m 0) with z0 | z0
  · rcases Nat.eq_zero_or_pos (m 1) with z1 | z1
    · have c10 := hcc 1 0 z1 z0
      rcases Nat.eq_zero_or_pos (m 2) with z2 | z2
      · have c20 := hcc 2 0 z2 z0
        have c21 := hcc 2 1 z2 z1
        rcases Nat.eq_zero_or_pos (m 3) with z3 | z3
        · have := hcc 3 0 z3 z0
          have := hcc 3 1 z3 z1
          have := hcc 3 2 z3 z2
          omega
        · right; left
          exact ⟨z0,z1,z2,by omega,ht _ _ (by omega)⟩
      · by_cases h3 : m 3 = 1
        · have h2 : m 2 = 1 := by omega
          have t0 := htri 3 2 0 h3 h2 z0
          have t1 := htri 3 2 1 h3 h2 z1
          right; right; left
          exact ⟨z0,z1,h2,h3,ht _ _ (by omega),ht _ _ (by omega)⟩
        · right; right; right
          exact ⟨z0,z1,by omega,by omega,ht _ _ (by omega),ht _ _ (by omega),ht _ _ (by omega)⟩
    · exfalso
      by_cases h3 : m 3 = 1
      · have t0 := htri 2 1 0 (by omega) (by omega) z0
        have t1 := htri 3 1 0 (by omega) (by omega) z0
        have t2 := htri 3 2 0 (by omega) (by omega) z0
        omega
      · have t0 := htri 2 1 0 (by omega) (by omega) z0
        omega
  · left
    have a10 := ht 1 0 (by omega)
    have a20 := ht 2 0 (by omega)
    have a21 := ht 2 1 (by omega)
    have a30 := ht 3 0 (by omega)
    have a31 := ht 3 1 (by omega)
    have a32 := ht 3 2 (by omega)
    constructor
    · intro i
      fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | assumption | (apply sy; assumption)

/-- The coordinates of the additions along a motion that fixes the core. -/
theorem four_jets (hd : 1 ≤ d) (hX : Separated X) (hc : cross d ⊆ X) {p : Fin 4 → E d}
    (hx : ∀ i, p i ∉ cross d) (hm : ∀ i, p i ∈ X) (u w : E d → E d) (hu : Motion X u) (hu0 : ∀ z ∈ cross d, u z = 0) :
    ∃ J : Fin 4 → Jet d, (∀ i, (J i).free.card = d - degree (cross d) (p i)) ∧ (∀ i, (J i).Still) ∧
      (∀ i j, dist (p i) (p j) = 1 → (J i).Meets (J j) ∧ (J i).Meets1 (J j)) ∧
      (∀ i, (J i).a = 0 → u (p i) = 0) ∧
      (Bent X u w → (∀ z ∈ cross d, w z = 0) → (∀ i, (J i).Still2) ∧
        ∀ i j, dist (p i) (p j) = 1 → (J i).Meets2 (J j)) := by
  have hsep : ∀ i, ∀ z ∈ cross d, 1 ≤ dist (p i) z := fun i z hz =>
    hX (hm i) (hc hz) fun h => hx i (h ▸ hz)
  have hv : ∀ i k, |up (p i) k| ≤ height (up (p i)) := fun i =>
    (site_separated_iff _).mp (by rw [site_up]; exact hsep i)
  have hp : ∀ i, 0 < height (up (p i)) := fun i => height_pos hd (hv i)
  let J : Fin 4 → Jet d := fun i => jet (up (p i)) (up (u (p i))) (up ((2:ℝ) • w (p i))) (hp i) (hv i)
  have hfree : ∀ i k, k ∉ (J i).free ↔ |up (p i) k| = height (up (p i)) := by
    intro i k
    rw [Jet.mem_free, not_not]
    simp only [J, jet, Pi.smul_apply, smul_eq_mul]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (hp i)), inv_mul_eq_iff_eq_mul₀ (hp i).ne', mul_one]
  have hpole : ∀ i, ∀ z ∈ cross d, dist (p i) z = 1 → ⟪p i - z, u (p i)⟫ = 0 := by
    intro i z hz h
    have := hu _ (hm i) _ (hc hz) h
    rwa [hu0 z hz, sub_zero] at this
  refine ⟨J,?_,?_,?_,?_,?_⟩
  · intro i
    have h1 := degree_site hd (hv i)
    rw [site_up] at h1
    have h2 : (J i).free = univ \ univ.filter fun k => |up (p i) k| = height (up (p i)) := by
      ext k
      have := hfree i k
      simp only [mem_sdiff, mem_univ, true_and, mem_filter]
      tauto
    rw [h2, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, h1]
  · intro i k hk
    obtain ⟨σ,hσ,h1,h2,_⟩ := pole_equations (w := 0) ((hfree i k).mp hk) (hp i) (hpole i)
    exact (jet_pole (hp i) (hv i) h1 (by rcases hσ with h | h <;> rw [h] <;> norm_num) h2).2.1
  · intro i j hij
    obtain ⟨h1,h2,_⟩ := up_contact (x := p i) (y := p j) (u := u (p i)) (u' := u (p j)) (w := 0) (w' := 0)
    obtain ⟨h3,h4⟩ := jet_contact (U := up (u (p i))) (W := up ((2:ℝ) • w (p i))) (U' := up (u (p j)))
      (W' := up ((2:ℝ) • w (p j))) (hp i) (hv i) (hp j) (hv j) (h1 hij)
    exact ⟨h3,(h4 (h2 (hu _ (hm i) _ (hm j) hij))).1⟩
  · intro i h
    exact up_eq_zero (jet_zero (hp i) (hv i) h)
  · intro hb hw0
    constructor
    · intro i k hk
      obtain ⟨σ,hσ,h1,h2,h3⟩ := pole_equations (w := w (p i)) ((hfree i k).mp hk) (hp i) (hpole i)
      refine (jet_pole (hp i) (hv i) h1 (by rcases hσ with h | h <;> rw [h] <;> norm_num) h2).2.2 (h3 ?_)
      intro z hz h
      have := hb _ (hm i) _ (hc hz) h
      rwa [hu0 z hz, hw0 z hz, sub_zero, sub_zero] at this
    · intro i j hij
      obtain ⟨h1,h2,h5⟩ := up_contact (x := p i) (y := p j) (u := u (p i)) (u' := u (p j)) (w := w (p i)) (w' := w (p j))
      obtain ⟨_,h4⟩ := jet_contact (U := up (u (p i))) (W := up ((2:ℝ) • w (p i))) (U' := up (u (p j)))
        (W' := up ((2:ℝ) • w (p j))) (hp i) (hv i) (hp j) (hv j) (h1 hij)
      exact (h4 (h2 (hu _ (hm i) _ (hm j) hij))).2 (h5 (hb _ (hm i) _ (hm j) hij))

#print axioms four_table
#print axioms four_jets

end ContactProofs.PaperA
