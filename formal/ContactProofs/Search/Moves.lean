/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Attach

/-! # Reversed eliminations

A graph from which `G` arises by eliminating a vertex of degree at most three has a new label
joined to a clique of `G` with at most three labels. Some edges of the clique may be absent. -/

open Classical Finset
namespace ContactProofs.Search
noncomputable local instance (priority := 5000) eqFin4 (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {n r : ℕ}

/-- Both potentials of a vertex of degree `d` in one number. -/
def both (d : ℕ) : ℕ := (d + 2*(3-d)) + 4096*(d + 2*(4-d))

def table : ℕ := 0x1f01f01e01e01d01d01c01c01b01b01a01a01901901801801701701601601501501401401301301201201101101001000f00f00e00e00d00d00c00c00b00b00a00a009009008008007007006006005005004004005003006004007005008006

def pt (d : ℕ) : ℕ := Nat.land (Nat.shiftRight table (Nat.mul 24 d)) 16777215

theorem pt_eq : ∀ d < 32, pt d = both d := by decide +kernel

theorem both_sum (g : SimpleGraph (Fin n)) : ∑ i, both (dg g i) = pot 3 g + 4096*pot 4 g := by
  unfold both pot
  rw [sum_add_distrib,← mul_sum]

/-- `f` holds at every bit of the mask. -/
def loop (f : ℕ → Bool) (k : ℕ) : ℕ → Bool :=
  @Nat.rec (fun _ => ℕ → Bool) (fun m => Nat.beq m 0) (fun _ ih m =>
    pick (Nat.beq m 0) true (force (Nat.log2 m) fun x => f x ?& ih (Nat.xor m (Nat.pow 2 x)))) k

theorem loop_sound {f : ℕ → Bool} : ∀ k m, loop f k m = true → ∀ x, m.testBit x = true → f x = true
  | 0, m, h, x, hx => absurd hx (zero_bit h x)
  | k+1, m, h, x, hx => by
    change pick (Nat.beq m 0) true (force (Nat.log2 m) fun x =>
      f x ?& loop f k (Nat.xor m (Nat.pow 2 x))) = true at h
    cases hm : Nat.beq m 0
    · rw [hm,pick_false,force_eq,and_iff] at h
      by_cases e : x = Nat.log2 m
      · rw [e]; exact h.1
      · refine loop_sound k _ h.2 x ?_
        rw [xor_bit,pow_bit]
        simp [hx,e]
    · exact absurd hx (zero_bit hm x)

/-- A reversed elimination that leads to entry `k` of the next table. -/
structure Move where
  id : ℕ
  k : ℕ
  code : ℕ

noncomputable def Move.ok (n N id A : ℕ) (t : Tree) (m : Move) : Bool :=
  @Move.rec (fun _ => Bool) (fun id' k code =>
    Nat.beq id id' ?& (Nat.ble (Nat.succ k) N ?& force A fun A => same n (t.get k) A code)) m

/-- The new graph has too large a potential, or it is in the next table. -/
noncomputable def attempt (n b B N : ℕ) (t : Tree) (ms : List Move) (x id A : ℕ) : Bool :=
  force x fun x => pick (Nat.ble (Nat.land x 4095) b ?& Nat.ble (Nat.shiftRight x 12) B)
    (any ms fun m => m.ok (Nat.succ n) N id A t) true

def edge (a b : ℕ) : ℕ :=
  Nat.lor (Nat.pow 2 (Nat.add (Nat.shiftLeft a 5) b)) (Nat.pow 2 (Nat.add (Nat.shiftLeft b 5) a))

/-- Remove the edge if `u` holds. -/
def cut (u : Bool) (x e : ℕ) : ℕ := @Bool.rec (fun _ => ℕ) x (Nat.xor (Nat.lor x e) e) u

/-- The degree `d+1`, less the number of removed edges. -/
def less (d : ℕ) (u v : Bool) : ℕ :=
  @Bool.rec (fun _ => ℕ) (@Bool.rec (fun _ => ℕ) (Nat.succ d) d v)
    (@Bool.rec (fun _ => ℕ) d (Nat.pred d) v) u

def flag (u : Bool) (x y : ℕ) : ℕ := @Bool.rec (fun _ => ℕ) x (Nat.add x y) u

noncomputable def three (n b B N : ℕ) (t : Tree) (ms : List Move) (P G id da db dc eab eac ebc : ℕ)
    (u v w : Bool) : Bool :=
  attempt n b B N t ms (Nat.add (Nat.add (Nat.add P (pt (less da u v))) (pt (less db u w)))
      (Nat.add (pt (less dc v w)) (pt 3)))
    (flag u (flag v (flag w id 131072) 65536) 32768) (cut u (cut v (cut w G ebc) eac) eab)

noncomputable def two (n b B N : ℕ) (t : Tree) (ms : List Move) (P G id da db eab : ℕ)
    (u : Bool) : Bool :=
  attempt n b B N t ms (Nat.add (Nat.add (Nat.add P (pt (less da u false))) (pt (less db u false)))
      (pt 2)) (flag u id 32768) (cut u G eab)

noncomputable def moves (n b B N : ℕ) (t : Tree) (G dv : ℕ) (ms : List Move) : Bool :=
  force (total (fun i => pt (dig dv i)) n) fun P =>
  force (Nat.lor G (Nat.pow 2 (Nat.mul 33 n))) fun G₁ =>
    attempt n b B N t ms (Nat.add P (pt 0)) 0 G₁ ?&
    every n fun a => force (dig dv a) fun da => force (Nat.sub P (pt da)) fun Pa =>
      force (Nat.lor G₁ (link n a)) fun Ga =>
      attempt n b B N t ms (Nat.add (Nat.add Pa (pt (Nat.succ da))) (pt 1)) (Nat.succ a) Ga ?&
      force (Nat.land (row G a) (Nat.pred (Nat.pow 2 a))) fun ma =>
      loop (fun b' => force (dig dv b') fun db => force (Nat.sub Pa (pt db)) fun Pab =>
        force (Nat.lor Ga (link n b')) fun Gab => force (edge a b') fun eab =>
        force (Nat.add (Nat.succ a) (Nat.shiftLeft (Nat.succ b') 5)) fun id =>
        two n b B N t ms Pab Gab id da db eab false ?&
        (two n b B N t ms Pab Gab id da db eab true ?&
        loop (fun c => force (dig dv c) fun dc => force (Nat.sub Pab (pt dc)) fun Pc =>
          force (Nat.lor Gab (link n c)) fun Gc => force (edge a c) fun eac =>
          force (edge b' c) fun ebc =>
          force (Nat.add id (Nat.shiftLeft (Nat.succ c) 10)) fun id =>
          three n b B N t ms Pc Gc id da db dc eab eac ebc false false false ?&
          (three n b B N t ms Pc Gc id da db dc eab eac ebc false false true ?&
          (three n b B N t ms Pc Gc id da db dc eab eac ebc false true false ?&
          (three n b B N t ms Pc Gc id da db dc eab eac ebc false true true ?&
          (three n b B N t ms Pc Gc id da db dc eab eac ebc true false false ?&
          (three n b B N t ms Pc Gc id da db dc eab eac ebc true false true ?&
          (three n b B N t ms Pc Gc id da db dc eab eac ebc true true false ?&
          three n b B N t ms Pc Gc id da db dc eab eac ebc true true true)))))))
          n (Nat.land ma (Nat.land (row G b') (Nat.pred (Nat.pow 2 b')))))) n ma

/-! ### Soundness -/

theorem attempt_sound {b B N x id A : ℕ} {t : Tree} {ms : List Move} (hn : n+1 ≤ 32)
    (h : attempt n b B N t ms x id A = true) {g : SimpleGraph (Fin (n+1))} (hA : Draws (n+1) A g)
    (hb : b < 4096) {y z : ℕ} (hy : y ≤ b) (hz : z ≤ B) (hx : x = y + 4096*z) : Found N t g := by
  unfold attempt at h
  rw [force_eq] at h
  have h1 : Nat.land x 4095 = x % 4096 := Nat.and_two_pow_sub_one_eq_mod x 12
  have h2 : Nat.shiftRight x 12 = x / 4096 := Nat.shiftRight_eq_div_pow x 12
  have h3 : (Nat.ble (Nat.land x 4095) b ?& Nat.ble (Nat.shiftRight x 12) B) = true := by
    rw [and_iff,ble_iff,ble_iff,h1,h2]
    omega
  rw [h3,pick_true] at h
  obtain ⟨⟨id',k,code⟩,-,hk⟩ := any_sound h
  obtain ⟨-,hk⟩ := (and_iff _ _).mp hk
  obtain ⟨h5,h6⟩ := (and_iff _ _).mp hk
  rw [force_eq] at h6
  obtain ⟨e,he⟩ := same_sound hn h6 hA
  exact ⟨k,(ble_iff _ _).mp h5,e,he⟩

theorem edge_bit (a b q : ℕ) : (edge a b).testBit q = true ↔ q = 32*a+b ∨ q = 32*b+a := by
  unfold edge
  rw [lor_bit,pow_bit,pow_bit,shift5,shift5]
  rfl

theorem cut_bit (u : Bool) (x a b q : ℕ) : (cut u x (edge a b)).testBit q = true ↔
    x.testBit q = true ∧ ¬ (u = true ∧ (q = 32*a+b ∨ q = 32*b+a)) := by
  cases u
  · simp [cut]
  · change (Nat.xor (Nat.lor x (edge a b)) (edge a b)).testBit q = true ↔ _
    rw [xor_bit,lor_bit,edge_bit]
    tauto

section
variable (g : SimpleGraph (Fin (n+1)))

/-- Neighbors of the last vertex. -/
noncomputable def ends : Finset (Fin n) := univ.filter fun i => g.Adj (Fin.last n) i.castSucc

theorem mem_ends {i : Fin n} : i ∈ ends g ↔ g.Adj (Fin.last n) i.castSucc := by simp [ends]

theorem elim_last (i j : Fin n) : (elim g (Fin.last n)).Adj i j ↔
    i ≠ j ∧ (g.Adj i.castSucc j.castSucc ∨ (i ∈ ends g ∧ j ∈ ends g)) := by
  change (i ≠ j ∧ (g.Adj _ _ ∨ (g.Adj _ _ ∧ g.Adj _ _))) ↔ _
  rw [Fin.succAbove_last,mem_ends,mem_ends,g.adj_comm (Fin.last n),g.adj_comm (Fin.last n)]

theorem ends_card : (ends g).card = dg g (Fin.last n) := by
  rw [← dg_sum,ends,card_filter]
  simp only [Fin.succAbove_last]

/-- The edge between two neighbors is absent. -/
noncomputable def gone (i j : Fin n) : Bool := decide (¬ g.Adj i.castSucc j.castSucc)

theorem gone_iff {i j : Fin n} : gone g i j = true ↔ ¬ g.Adj i.castSucc j.castSucc := by simp [gone]

theorem gone_comm (i j : Fin n) : gone g i j = gone g j i := by simp [gone,g.adj_comm]

theorem dg_out {i : Fin n} (h : i ∉ ends g) : dg g i.castSucc = dg (elim g (Fin.last n)) i := by
  have h1 := dg_elim g (Fin.last n) i
  rw [Fin.succAbove_last] at h1
  rw [mem_ends] at h
  simp only [h,if_false,add_zero] at h1
  omega

theorem dg_in {i : Fin n} (h : i ∈ ends g) : dg g i.castSucc +
    ∑ j ∈ (ends g).erase i, (if gone g i j = true then 1 else 0) = dg (elim g (Fin.last n)) i + 1 := by
  have h1 := dg_del g (Fin.last n) i
  rw [Fin.succAbove_last] at h1
  simp only [(mem_ends g).mp h,if_true] at h1
  have h2 : nbr (elim g (Fin.last n)) i = nbr (del g (Fin.last n)) i ∪
      ((ends g).erase i).filter fun j => gone g i j = true := by
    ext j
    rw [mem_union,mem_nbr,mem_nbr,elim_last,del_last,mem_filter,mem_erase,gone_iff]
    constructor
    · rintro ⟨h3,h4⟩
      by_cases h5 : g.Adj i.castSucc j.castSucc
      · exact Or.inl h5
      · exact Or.inr ⟨⟨h3.symm,(h4.resolve_left h5).2⟩,h5⟩
    · rintro (h3 | ⟨⟨h3,h4⟩,-⟩)
      · exact ⟨fun e => h3.ne (e ▸ rfl),Or.inl h3⟩
      · exact ⟨h3.symm,Or.inr ⟨h,h4⟩⟩
  have h3 : Disjoint (nbr (del g (Fin.last n)) i)
      (((ends g).erase i).filter fun j => gone g i j = true) := by
    rw [disjoint_left]
    intro j hj hj'
    rw [mem_nbr,del_last] at hj
    exact (gone_iff g).mp (mem_filter.mp hj').2 hj
  have h4 := congrArg card h2
  rw [card_union_of_disjoint h3,card_filter] at h4
  unfold dg at *
  omega

theorem both_ends : ∑ i ∈ ends g, both (dg (elim g (Fin.last n)) i) ≤
      ∑ i, both (dg (elim g (Fin.last n)) i) ∧
    (∑ i, both (dg (elim g (Fin.last n)) i) - ∑ i ∈ ends g, both (dg (elim g (Fin.last n)) i)) +
      ∑ i ∈ ends g, both (dg g i.castSucc) + both (dg g (Fin.last n)) =
      pot 3 g + 4096*pot 4 g := by
  have h1 := sum_add_sum_compl (ends g) fun i => both (dg (elim g (Fin.last n)) i)
  have h2 := sum_add_sum_compl (ends g) fun i : Fin n => both (dg g i.castSucc)
  have h3 : ∑ i ∈ (ends g)ᶜ, both (dg g i.castSucc) =
      ∑ i ∈ (ends g)ᶜ, both (dg (elim g (Fin.last n)) i) :=
    sum_congr rfl fun i hi => by rw [dg_out g (mem_compl.mp hi)]
  rw [← both_sum,Fin.sum_univ_castSucc]
  omega

/-- The graph with the clique complete. -/
def fill : SimpleGraph (Fin (n+1)) where
  Adj x y := x ≠ y ∧ (g.Adj x y ∨ (g.Adj (Fin.last n) x ∧ g.Adj (Fin.last n) y))
  symm := ⟨fun x y h => ⟨h.1.symm,h.2.imp (fun h => h.symm) fun h => ⟨h.2,h.1⟩⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem draws_move {G dv J A : ℕ} (hn : n+1 ≤ 32) (hc : clean n G dv = true)
    (hG : Draws n G (elim g (Fin.last n)))
    (hJ : Joined n (Nat.lor G (Nat.pow 2 (Nat.mul 33 n))) ((ends g).map Fin.valEmbedding) J)
    (hA : ∀ q, A.testBit q = true ↔ J.testBit q = true ∧
      ¬ ∃ i ∈ ends g, ∃ j ∈ ends g, i ≠ j ∧ gone g i j = true ∧ q = 32*i.val+j.val) :
    Draws (n+1) A g := by
  have h1 : Draws (n+1) J (fill g) := by
    refine draws_new hn hc (g := fill g) ?_ (S := (ends g).map Fin.valEmbedding) ?_ hJ
    · intro i j
      rw [hG i j,elim_last,del_last]
      change _ ↔ i = j ∨ (i.castSucc ≠ j.castSucc ∧ _)
      rw [(Fin.castSucc_injective n).ne_iff,mem_ends,mem_ends]
    · intro b
      simp only [mem_map,Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i,hi,rfl⟩
        exact ⟨i.2,(Fin.castSucc_lt_last i).ne',Or.inl ((mem_ends g).mp hi)⟩
      · rintro ⟨h2,h3,h4⟩
        refine ⟨⟨b,h2⟩,(mem_ends g).mpr ?_,rfl⟩
        rcases h4 with h4 | h4
        · exact h4
        · exact absurd h4.1 (SimpleGraph.irrefl g)
  intro x y
  rw [hA,h1 x y]
  change (x = y ∨ (x ≠ y ∧ _)) ∧ _ ↔ _
  constructor
  · rintro ⟨h2 | ⟨h2,h3⟩,h4⟩
    · exact Or.inl h2
    · right
      rcases h3 with h3 | ⟨h5,h6⟩
      · exact h3
      · by_contra h7
        refine h4 ?_
        revert h2 h5 h6 h7
        refine Fin.lastCases ?_ (fun i => ?_) x <;> refine Fin.lastCases ?_ (fun j => ?_) y
        · intro _ h; exact absurd h (SimpleGraph.irrefl g)
        · intro _ h; exact absurd h (SimpleGraph.irrefl g)
        · intro _ _ h; exact absurd h (SimpleGraph.irrefl g)
        · intro h2 h5 h6 h7
          exact ⟨i,(mem_ends g).mpr h5,j,(mem_ends g).mpr h6,fun e => h2 (e ▸ rfl),
            (gone_iff g).mpr h7,rfl⟩
  · rintro (h2 | h2)
    · refine ⟨Or.inl h2,?_⟩
      rintro ⟨i,-,j,-,hij,-,h3⟩
      have := x.2; have := y.2; have := i.2; have := j.2
      have : i.val = j.val := by have := congrArg Fin.val h2; omega
      exact hij (Fin.ext this)
    · refine ⟨Or.inr ⟨h2.ne,Or.inl h2⟩,?_⟩
      rintro ⟨i,-,j,-,hij,h4,h3⟩
      have := x.2; have := y.2; have := i.2; have := j.2
      have hx : x = i.castSucc := Fin.ext (by simp; omega)
      have hy : y = j.castSucc := Fin.ext (by simp; omega)
      rw [hx,hy] at h2
      exact (gone_iff g).mp h4 h2

end

theorem less_eq {d d' : ℕ} (u v : Bool)
    (h : d' + ((if u = true then 1 else 0) + (if v = true then 1 else 0)) = d + 1) :
    less d u v = d' := by
  cases u <;> cases v <;> simp [less] at h ⊢ <;> omega

theorem moves_sound {b B N G dv : ℕ} {t : Tree} {ms : List Move} (hn : n+1 ≤ 32)
    (hc : clean n G dv = true) (h : moves n b B N t G dv ms = true) (hb : b < 4096)
    {g : SimpleGraph (Fin (n+1))} (hG : Draws n G (elim g (Fin.last n)))
    (h3 : dg g (Fin.last n) ≤ 3) (hpb : pot 3 g ≤ b) (hpB : pot 4 g ≤ B) : Found N t g := by
  unfold moves at h
  rw [force_eq,force_eq,and_iff] at h
  obtain ⟨h0,h⟩ := h
  set H := elim g (Fin.last n) with hH
  have hdig (i : Fin n) : dig dv i = dg H i := (clean_dg hc (by omega) hG i).symm
  have hlt (i : Fin n) : dg H i + 1 < 32 := by
    have : dg H i < n := by
      have h1 : nbr H i ⊆ univ.erase i := fun j hj => mem_erase.mpr ⟨(mem_nbr.mp hj).ne.symm,mem_univ _⟩
      have h2 := card_le_card h1
      rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at h2
      have := i.2
      unfold dg
      omega
    omega
  have hP : total (fun i => pt (dig dv i)) n = ∑ i, both (dg H i) := by
    rw [total_eq]
    exact sum_congr rfl fun i _ => by rw [hdig,pt_eq _ (by have := hlt i; omega)]
  rw [hP] at h0 h
  set P := ∑ i, both (dg H i) with hPdef
  obtain ⟨hle,hsum⟩ := both_ends g
  rw [← hH,← hPdef] at hle hsum
  have hcard := ends_card g
  have hrow (a i : Fin n) (ha : a ∈ ends g) (hi : i ∈ ends g) (hlt : i < a) :
      (Nat.land (row G a) (Nat.pred (Nat.pow 2 a))).testBit i = true := by
    rw [land_bit,full_bit,hG.row (by omega)]
    exact ⟨Or.inr ((elim_last g _ _).mpr ⟨hlt.ne',Or.inr ⟨ha,hi⟩⟩),hlt⟩
  have hc4 : (ends g).card = 0 ∨ (ends g).card = 1 ∨ (ends g).card = 2 ∨ (ends g).card = 3 := by omega
  rcases hc4 with hk | hk | hk | hk
  · rw [card_eq_zero] at hk
    refine attempt_sound hn h0 (draws_move g hn hc hG (J := Nat.lor G (Nat.pow 2 (Nat.mul 33 n)))
      (fun q => by simp [hk]) (fun q => by simp [hk])) hb hpb hpB ?_
    rw [← hsum,hk,← hcard,hk,pt_eq 0 (by norm_num)]
    simp
  · obtain ⟨a,ha⟩ := card_eq_one.mp hk
    have h1 := every_sound h a a.2
    rw [force_eq,force_eq,force_eq,and_iff,hdig] at h1
    have hda := dg_in g (i := a) (by simp [ha])
    rw [ha] at hda
    simp only [erase_singleton,sum_empty,add_zero] at hda
    refine attempt_sound hn h1.1 (draws_move g hn hc hG
      (J := Nat.lor (Nat.lor G (Nat.pow 2 (Nat.mul 33 n))) (link n a))
      (fun q => by rw [ha,lor_bit]; simp) (fun q => by
        rw [ha,iff_self_and]
        rintro - ⟨i,hi,j,hj,hij,-⟩
        exact hij ((mem_singleton.mp hi).trans (mem_singleton.mp hj).symm))) hb hpb hpB ?_
    rw [← hsum,← hcard,hk,ha,sum_singleton,sum_singleton,hda,pt_eq _ (by have := hlt a; omega),
      pt_eq _ (hlt a),pt_eq 1 (by norm_num)]
    rfl
  · obtain ⟨a,b',hba,ha⟩ : ∃ a b' : Fin n, b' < a ∧ ends g = {a,b'} := by
      obtain ⟨x,y,hxy,h1⟩ := card_eq_two.mp hk
      rcases lt_or_gt_of_ne hxy with h2 | h2
      · exact ⟨y,x,h2,by rw [h1,pair_comm]⟩
      · exact ⟨x,y,h2,h1⟩
    have hne := hba.ne'
    have ma : a ∈ ends g := by simp [ha]
    have mb : b' ∈ ends g := by simp [ha]
    have h1 := every_sound h a a.2
    rw [force_eq,force_eq,force_eq,and_iff,force_eq] at h1
    have h2 := loop_sound _ _ h1.2 b' (hrow a b' ma mb hba)
    simp only [force_eq,and_iff] at h2
    obtain ⟨h4,h5,-⟩ := h2
    have h6 : ∀ u, two n b B N t ms (Nat.sub (Nat.sub P (pt (dig dv a))) (pt (dig dv b')))
        (Nat.lor (Nat.lor (Nat.lor G (Nat.pow 2 (Nat.mul 33 n))) (link n a)) (link n b'))
        (Nat.add (Nat.succ a) (Nat.shiftLeft (Nat.succ b') 5)) (dig dv a) (dig dv b')
        (edge a b') u = true := by
      intro u; cases u
      · exact h4
      · exact h5
    replace h6 := h6 (gone g a b')
    have hda := dg_in g ma
    have hdb := dg_in g mb
    have e1 : ({a,b'} : Finset (Fin n)).erase a = {b'} := by
      ext i; simp only [mem_erase,mem_insert,mem_singleton]; constructor
      · rintro ⟨h1,h2⟩; exact h2.resolve_left h1
      · rintro rfl; exact ⟨hne.symm,Or.inr rfl⟩
    have e2 : ({a,b'} : Finset (Fin n)).erase b' = {a} := by
      ext i; simp only [mem_erase,mem_insert,mem_singleton]; constructor
      · rintro ⟨h1,h2⟩; exact h2.resolve_right h1
      · rintro rfl; exact ⟨hne,Or.inl rfl⟩
    rw [← hH,ha,e1,sum_singleton] at hda
    rw [← hH,ha,e2,sum_singleton,gone_comm] at hdb
    unfold two at h6
    rw [hdig,hdig,less_eq _ _ (by simpa using hda),less_eq _ _ (by simpa using hdb)] at h6
    refine attempt_sound hn h6 (draws_move g hn hc hG
      (J := Nat.lor (Nat.lor (Nat.lor G (Nat.pow 2 (Nat.mul 33 n))) (link n a)) (link n b'))
      (fun q => by rw [ha,lor_bit,lor_bit]; simp [or_assoc]) (fun q => ?_)) hb hpb hpB ?_
    · rw [cut_bit]
      refine and_congr_right fun _ => not_congr ?_
      rw [ha]
      constructor
      · rintro ⟨hu,hq | hq⟩
        · exact ⟨a,by simp,b',by simp,hne,hu,hq⟩
        · exact ⟨b',by simp,a,by simp,hne.symm,by rwa [gone_comm],hq⟩
      · rintro ⟨i,hi,j,hj,hij,hu,hq⟩
        simp only [mem_insert,mem_singleton] at hi hj
        rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
        · exact absurd rfl hij
        · exact ⟨hu,Or.inl hq⟩
        · exact ⟨by rwa [gone_comm],Or.inr hq⟩
        · exact absurd rfl hij
    · have hla := hlt a
      have hlb := hlt b'
      rw [ha,sum_pair hne] at hle hsum
      rw [← hsum,← hcard,hk,sum_pair hne,pt_eq _ (by omega : dg H a < 32),
        pt_eq _ (by omega : dg H b' < 32),pt_eq (dg g a.castSucc) (by omega),
        pt_eq (dg g b'.castSucc) (by omega),pt_eq 2 (by norm_num)]
      change P - _ - _ + _ + _ + _ = _
      omega
  · obtain ⟨a,b',c,hba,hcb,ha⟩ : ∃ a b' c : Fin n, b' < a ∧ c < b' ∧ ends g = {a,b',c} := by
      obtain ⟨a,ha,hmax⟩ := exists_max_image (ends g) id (card_pos.mp (by omega))
      obtain ⟨x,y,hxy,h1⟩ := card_eq_two.mp (show ((ends g).erase a).card = 2 by
        rw [card_erase_of_mem ha,hk])
      have h2 : ends g = insert a {x,y} := by rw [← h1,insert_erase ha]
      have hx : x ∈ (ends g).erase a := by simp [h1]
      have hy : y ∈ (ends g).erase a := by simp [h1]
      have hxa := lt_of_le_of_ne (hmax x (mem_of_mem_erase hx)) (ne_of_mem_erase hx)
      have hya := lt_of_le_of_ne (hmax y (mem_of_mem_erase hy)) (ne_of_mem_erase hy)
      rcases lt_or_gt_of_ne hxy with h3 | h3
      · exact ⟨a,y,x,hya,h3,by rw [h2,pair_comm]⟩
      · exact ⟨a,x,y,hxa,h3,h2⟩
    have hab := hba.ne'
    have hbc := hcb.ne'
    have hac := (hcb.trans hba).ne'
    have ma : a ∈ ends g := by simp [ha]
    have mb : b' ∈ ends g := by simp [ha]
    have mc : c ∈ ends g := by simp [ha]
    have h1 := every_sound h a a.2
    rw [force_eq,force_eq,force_eq,and_iff,force_eq] at h1
    have h2 := loop_sound _ _ h1.2 b' (hrow a b' ma mb hba)
    simp only [force_eq,and_iff] at h2
    have h4 := loop_sound _ _ h2.2.2 c ((land_bit _ _ _).mpr
      ⟨hrow a c ma mc (hcb.trans hba),hrow b' c mb mc hcb⟩)
    simp only [force_eq,and_iff] at h4
    have h6 : ∀ u v w, three n b B N t ms
        (Nat.sub (Nat.sub (Nat.sub P (pt (dig dv a))) (pt (dig dv b'))) (pt (dig dv c)))
        (Nat.lor (Nat.lor (Nat.lor (Nat.lor G (Nat.pow 2 (Nat.mul 33 n))) (link n a)) (link n b'))
          (link n c))
        (Nat.add (Nat.add (Nat.succ a) (Nat.shiftLeft (Nat.succ b') 5)) (Nat.shiftLeft (Nat.succ c) 10))
        (dig dv a) (dig dv b') (dig dv c) (edge a b') (edge a c) (edge b' c) u v w = true := by
      obtain ⟨k0,k1,k2,k3,k4,k5,k6,k7⟩ := h4
      intro u v w
      cases u <;> cases v <;> cases w
      exacts [k0,k1,k2,k3,k4,k5,k6,k7]
    replace h6 := h6 (gone g a b') (gone g a c) (gone g b' c)
    have hda := dg_in g ma
    have hdb := dg_in g mb
    have hdc := dg_in g mc
    have e1 : ({a,b',c} : Finset (Fin n)).erase a = {b',c} := by
      ext i; simp only [mem_erase,mem_insert,mem_singleton]; constructor
      · rintro ⟨h1,h2⟩; exact h2.resolve_left h1
      · rintro (rfl | rfl)
        · exact ⟨hab.symm,Or.inr (Or.inl rfl)⟩
        · exact ⟨hac.symm,Or.inr (Or.inr rfl)⟩
    have e2 : ({a,b',c} : Finset (Fin n)).erase b' = {a,c} := by
      ext i; simp only [mem_erase,mem_insert,mem_singleton]; constructor
      · rintro ⟨h1,h2⟩; tauto
      · rintro (rfl | rfl)
        · exact ⟨hab,Or.inl rfl⟩
        · exact ⟨hbc.symm,Or.inr (Or.inr rfl)⟩
    have e3 : ({a,b',c} : Finset (Fin n)).erase c = {a,b'} := by
      ext i; simp only [mem_erase,mem_insert,mem_singleton]; constructor
      · rintro ⟨h1,h2⟩; tauto
      · rintro (rfl | rfl)
        · exact ⟨hac,Or.inl rfl⟩
        · exact ⟨hbc,Or.inr (Or.inl rfl)⟩
    rw [← hH,ha,e1,sum_pair hbc] at hda
    rw [← hH,ha,e2,sum_pair hac,gone_comm g b' a] at hdb
    rw [← hH,ha,e3,sum_pair hab,gone_comm g c a,gone_comm g c b'] at hdc
    unfold three at h6
    rw [hdig,hdig,hdig,less_eq _ _ hda,less_eq _ _ hdb,less_eq _ _ hdc] at h6
    refine attempt_sound hn h6 (draws_move g hn hc hG
      (J := Nat.lor (Nat.lor (Nat.lor (Nat.lor G (Nat.pow 2 (Nat.mul 33 n))) (link n a)) (link n b'))
          (link n c))
      (fun q => by rw [ha,lor_bit,lor_bit,lor_bit]; simp [or_assoc]) (fun q => ?_)) hb hpb hpB ?_
    · rw [cut_bit,cut_bit,cut_bit,and_assoc,and_assoc]
      refine and_congr_right fun _ => ?_
      rw [← not_or,← not_or]
      refine not_congr ?_
      rw [ha]
      constructor
      · rintro (⟨hu,hq | hq⟩ | ⟨hu,hq | hq⟩ | ⟨hu,hq | hq⟩)
        · exact ⟨b',by simp,c,by simp,hbc,hu,hq⟩
        · exact ⟨c,by simp,b',by simp,hbc.symm,by rwa [gone_comm],hq⟩
        · exact ⟨a,by simp,c,by simp,hac,hu,hq⟩
        · exact ⟨c,by simp,a,by simp,hac.symm,by rwa [gone_comm],hq⟩
        · exact ⟨a,by simp,b',by simp,hab,hu,hq⟩
        · exact ⟨b',by simp,a,by simp,hab.symm,by rwa [gone_comm],hq⟩
      · rintro ⟨i,hi,j,hj,hij,hu,hq⟩
        simp only [mem_insert,mem_singleton] at hi hj
        rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
        · exact absurd rfl hij
        · exact Or.inr (Or.inr ⟨hu,Or.inl hq⟩)
        · exact Or.inr (Or.inl ⟨hu,Or.inl hq⟩)
        · exact Or.inr (Or.inr ⟨by rwa [gone_comm],Or.inr hq⟩)
        · exact absurd rfl hij
        · exact Or.inl ⟨hu,Or.inl hq⟩
        · exact Or.inr (Or.inl ⟨by rwa [gone_comm],Or.inr hq⟩)
        · exact Or.inl ⟨by rwa [gone_comm],Or.inr hq⟩
        · exact absurd rfl hij
    · have hla := hlt a
      have hlb := hlt b'
      have hlc := hlt c
      have nb : a ∉ ({b',c} : Finset (Fin n)) := by simp [hab,hac]
      rw [ha,sum_insert nb,sum_pair hbc] at hle hsum
      rw [← hsum,← hcard,hk,sum_insert nb,sum_pair hbc,pt_eq _ (by omega : dg H a < 32),
        pt_eq _ (by omega : dg H b' < 32),pt_eq _ (by omega : dg H c < 32),
        pt_eq (dg g a.castSucc) (by omega),pt_eq (dg g b'.castSucc) (by omega),
        pt_eq (dg g c.castSucc) (by omega),pt_eq 3 (by norm_num)]
      change P - _ - _ - _ + _ + _ + (_ + _) = _
      omega

end ContactProofs.Search
