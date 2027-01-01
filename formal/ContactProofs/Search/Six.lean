/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Load

/-! # A search with degrees at most four

The graphs come from points of a space of dimension five. For six points in mutual contact
any two further points in contact have a common noncontact among the six. -/

open Classical Finset
namespace ContactProofs.Search
noncomputable local instance (priority := 5000) eqFin6 (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {n m r : ℕ}

/-- The condition at six pairwise nonadjacent labels. The case `i = j` is included. -/
def Six (g : SimpleGraph (Fin n)) : Prop :=
  ∀ B : Finset (Fin n), B.card = 6 → (∀ a ∈ B, ∀ b ∈ B, ¬ g.Adj a b) →
    ∀ i j, i ∉ B → j ∉ B → ¬ g.Adj i j → ∃ k ∈ B, g.Adj i k ∧ g.Adj j k

theorem Six.comap {g : SimpleGraph (Fin n)} (h : Six g) {f : Fin m → Fin n}
    (hf : Function.Injective f) : Six (g.comap f) := by
  intro B hB hi i j h1 h2 h3
  obtain ⟨k,hk,h4⟩ := h (B.map ⟨f,hf⟩) (by rw [card_map,hB]) (fun a ha b hb => by
    obtain ⟨a',ha',rfl⟩ := mem_map.mp ha
    obtain ⟨b',hb',rfl⟩ := mem_map.mp hb
    exact hi a' ha' b' hb') (f i) (f j)
    (fun h => by obtain ⟨a,ha,he⟩ := mem_map.mp h; exact h1 (hf he ▸ ha))
    (fun h => by obtain ⟨a,ha,he⟩ := mem_map.mp h; exact h2 (hf he ▸ ha)) h3
  obtain ⟨k',hk',rfl⟩ := mem_map.mp hk
  exact ⟨k',hk',h4⟩

/-- The graph `A` breaks the condition at the set `B` and the labels in `q`. -/
noncomputable def wrong (n A : ℕ) (m : Move) : Bool :=
  @Move.rec (fun _ => Bool) (fun B q _ =>
    Nat.beq (Nat.land (Nat.land (row A (low q)) (row A (high q))) B) 0 ?&
    ((Nat.beq (low q) (high q) ?| Nat.beq (Nat.land (Nat.shiftRight (row A (low q)) (high q)) 1) 0) ?&
    ((Nat.ble (Nat.succ (low q)) n ?& Nat.ble (Nat.succ (high q)) n) ?&
    ((Nat.beq (pop B (fours n)) 6 ?& Nat.ble B (Nat.pred (Nat.pow 2 n))) ?&
    ((Nat.beq (Nat.land (Nat.shiftRight B (low q)) 1) 0 ?&
      Nat.beq (Nat.land (Nat.shiftRight B (high q)) 1) 0) ?&
    every n fun b => Nat.beq (Nat.land (Nat.shiftRight B b) 1) 0 ?|
      Nat.beq (Nat.land (row A b) B) (Nat.pow 2 b)))))) m

theorem wrong_sound {A : ℕ} {g : SimpleGraph (Fin n)} (hA : Draws n A g) (hn : n ≤ 32) {m : Move}
    (h : wrong n A m = true) : ¬ Six g := by
  obtain ⟨B,q,c⟩ := m
  obtain ⟨h1,h⟩ := (and_iff _ _).mp (show (_ ?& _) = true from h)
  obtain ⟨h2,h⟩ := (and_iff _ _).mp h
  obtain ⟨h3,h⟩ := (and_iff _ _).mp h
  obtain ⟨h4,h⟩ := (and_iff _ _).mp h
  obtain ⟨h5,h6⟩ := (and_iff _ _).mp h
  rw [and_iff,ble_iff,ble_iff] at h3
  rw [and_iff,beq_iff] at h4
  rw [and_iff] at h5
  intro hs
  have hc := bits_eq_pop (n := n) fun j hj => no_bit h4.2 hj
  obtain ⟨k,hk,h7,h8⟩ := hs (bits n B) (by rw [hc]; exact h4.1) (fun a ha b hb hab => by
      have h7 := every_sound h6 a a.2
      rw [or_iff,beq_iff (Nat.land (row A a) B)] at h7
      rcases h7 with h7 | h7
      · exact not_tb h7 (mem_bits.mp ha)
      · have h8 : (Nat.land (row A a) B).testBit b = true :=
          (land_bit _ _ _).mpr ⟨(hA.row hn a b).mpr (Or.inr hab),mem_bits.mp hb⟩
        rw [h7,pow_bit] at h8
        exact hab.ne (Fin.ext h8.symm)) ⟨low q,h3.1⟩ ⟨high q,h3.2⟩
    (fun h => not_tb h5.1 (mem_bits.mp h)) (fun h => not_tb h5.2 (mem_bits.mp h)) (fun h => by
      rw [or_iff,beq_iff] at h2
      rcases h2 with h2 | h2
      · exact h.ne (Fin.ext h2)
      · exact not_tb h2 ((hA.row hn ⟨low q,h3.1⟩ ⟨high q,h3.2⟩).mpr (Or.inr h)))
  refine zero_bit h1 k ((land_bit _ _ _).mpr ⟨(land_bit _ _ _).mpr ⟨?_,?_⟩,mem_bits.mp hk⟩)
  · exact (hA.row hn ⟨low q,h3.1⟩ k).mpr (Or.inr h7)
  · exact (hA.row hn ⟨high q,h3.2⟩ k).mpr (Or.inr h8)

noncomputable def leaf₄ (r n N : ℕ) (t : Tree) (cs : List Cert) (hs : List Hit) (ms : List Move)
    (A : ℕ) : Bool :=
  any ms (fun m => wrong (Nat.succ n) A m) ?| leaf r n N t cs hs A

/-- All attachments of a new label of greatest degree at most four. -/
noncomputable def attach₄ (r n b N : ℕ) (t : Tree) (G dv : ℕ) (d : Node) : Bool :=
  @Node.rec (fun _ => Bool) (fun cs hs ms =>
    all cs (fun c => c.valid r (Nat.succ n) (fours (Nat.succ n))) ?&
      force (total (dig dv) n) fun s => force (Nat.lor G (Nat.pow 2 (Nat.mul 33 n))) fun G₁ =>
        every 5 fun D => force (Nat.add s (Nat.mul 2 D)) fun s' =>
          pick (Nat.ble s' b ?& Nat.ble s' (Nat.mul D (Nat.succ n)))
            (build n 0 D dv (leaf₄ r n N t cs hs ms) n G₁ 0 []) true) d

theorem attach₄_sound {b N G dv : ℕ} {t : Tree} {d : Node}
    (hn : n + 1 ≤ 32) (hc : clean n G dv = true) (h : attach₄ r n b N t G dv d = true)
    {g : SimpleGraph (Fin (n+1))} (hg : Reduced r g) (h6 : Six g)
    (hG : Draws n G (del g (Fin.last n))) (h4 : ∀ i, dg g i ≤ 4)
    (hD : ∀ i, dg g i ≤ dg g (Fin.last n)) (hb : tot g ≤ b) : Found N t g := by
  obtain ⟨cs,hs,ms⟩ := d
  obtain ⟨hv,h⟩ := (and_iff _ _).mp (show (_ ?& _) = true from h)
  rw [force_eq,force_eq] at h
  set D := dg g (Fin.last n) with hDdef
  let S : Finset ℕ := (univ.filter fun i : Fin n => g.Adj (Fin.last n) i.castSucc).map Fin.valEmbedding
  have hS (b) : b ∈ S ↔ ∃ h : b < n, g.Adj (Fin.last n) (Fin.castSucc ⟨b,h⟩) := by
    simp only [S,mem_map,mem_filter,mem_univ,true_and,Fin.valEmbedding_apply]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨i.2,hi⟩
    · rintro ⟨h1,h2⟩; exact ⟨⟨b,h1⟩,h2,rfl⟩
  have hcard : S.card = D := by
    rw [card_map,hDdef,← dg_sum,card_filter]
    simp only [Fin.succAbove_last]
  have hdeg (i : Fin n) : dig dv i + (if i.val ∈ S then 1 else 0) = dg g i.castSucc := by
    have h1 := dg_del g (Fin.last n) i
    rw [clean_dg hc (by omega) hG,Fin.succAbove_last] at h1
    rw [← h1]
    congr 1
    have h2 := hS i
    simp only [i.2,exists_true_left,Fin.eta] at h2
    simp only [h2]
  have hsum : total (dig dv) n + 2*D = tot g := by
    rw [total_eq,← tot_del g (Fin.last n)]
    unfold tot
    rw [sum_congr rfl fun i _ => clean_dg hc (by omega) hG i]
  replace h := every_sound h D (Nat.lt_succ_of_le (h4 _))
  rw [force_eq] at h
  have h1 : (Nat.ble (Nat.add (total (dig dv) n) (Nat.mul 2 D)) b ?&
      Nat.ble (Nat.add (total (dig dv) n) (Nat.mul 2 D)) (Nat.mul D (Nat.succ n))) = true := by
    have he : Nat.add (total (dig dv) n) (Nat.mul 2 D) = tot g := hsum
    rw [he,and_iff,ble_iff,ble_iff]
    refine ⟨hb,?_⟩
    have h5 : tot g ≤ ∑ _i : Fin (n+1), D := sum_le_sum fun i _ => hD i
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm] at h5
    exact h5
  rw [h1,pick_true] at h
  have hfil : (S.filter fun b => b < n) = S := filter_true_of_mem fun b hb => ((hS b).mp hb).1
  obtain ⟨A,h2,h3⟩ := build_sound S hcard n _ _ _ h (fun b hb => by
      have := hdeg ⟨b,hb⟩
      simp only at this
      rw [this]
      exact ⟨Nat.zero_le _,hD _⟩) ∅ (by simp) (by simp) (by rw [hfil]; simp [hcard])
  rw [empty_union,hfil] at h3
  have hA := draws_new hn hc hG hS h3
  unfold leaf₄ at h2
  rw [or_iff] at h2
  rcases h2 with h2 | h2
  · obtain ⟨m,-,hm⟩ := any_sound h2
    exact absurd h6 (wrong_sound hA hn hm)
  unfold leaf at h2
  rw [force_eq,or_iff] at h2
  rcases h2 with h2 | h2
  · obtain ⟨c,hcm,hk⟩ := any_sound h2
    exact absurd hg (Cert.sound hA hn c (all_sound hv c hcm) hk)
  · obtain ⟨⟨S',k,code⟩,-,hk⟩ := any_sound h2
    obtain ⟨-,hk⟩ := (and_iff _ _).mp hk
    obtain ⟨h5,h6⟩ := (and_iff _ _).mp hk
    obtain ⟨e,he⟩ := same_sound hn h6 hA
    exact ⟨k,(ble_iff _ _).mp h5,e,he⟩

noncomputable def run₄ (r n b N : ℕ) (t u : Tree) (l : List Node) : ℕ → Bool :=
  @List.rec Node (fun _ => ℕ → Bool) (fun _ => true)
    (fun d _ ih k => force (u.get k) (fun G => force (pack G n) fun dv => clean n G dv ?&
      attach₄ r n b N t G dv d) ?& ih (Nat.succ k)) l

/-- Every graph of level `r` on `n` labels with the condition, degrees at most four and degree
sum at most `b`. -/
def Covers₄ (r n b N : ℕ) (t : Tree) : Prop :=
  ∀ g : SimpleGraph (Fin n), Reduced r g → Six g → (∀ i, dg g i ≤ 4) → tot g ≤ b → Found N t g

/-- One attachment is checked. -/
def Good₄ (r n b N : ℕ) (t : Tree) (G : ℕ) : Prop :=
  ∀ (g : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) (e : Fin n ≃ Fin n), Reduced r g → Six g →
    (∀ i, dg g i ≤ 4) → (∀ i, dg g i ≤ dg g v) → tot g ≤ b → Draws n G ((del g v).comap e) →
    Found N t g

theorem run₄_sound {b N : ℕ} {t u : Tree} (hn : n + 1 ≤ 32) : ∀ (l : List Node) (s : ℕ),
      run₄ r n b N t u l s = true → ∀ k, s ≤ k → k < s + l.length → Good₄ r n b N t (u.get k)
  | [], _, _, _, h1, h2 => absurd h2 (by simp; omega)
  | d :: l, s, h, k, h1, h2 => by
    obtain ⟨h3,h4⟩ := (and_iff _ _).mp (show (force (u.get s) (fun G => force (pack G n) fun dv =>
      clean n G dv ?& attach₄ r n b N t G dv d) ?& run₄ r n b N t u l (s+1)) = true from h)
    rw [force_eq] at h3
    rcases h1.eq_or_lt with rfl | h1
    · intro g v e h5 h6 h6' h7 h8 h9
      rw [force_eq,and_iff] at h3
      obtain ⟨f,h0,hf⟩ := place v e
      refine Found.map (e := f) ?_
      refine attach₄_sound hn h3.1 h3.2 (h5.map f) (h6.comap f.injective)
        (by rwa [del_place hf]) (fun i => ?_) (fun i => ?_) ?_
      · rw [dg_map]; exact h6' _
      · rw [dg_map,dg_map,h0]; exact h7 _
      · rw [tot_map]; exact h8
    · exact run₄_sound hn l (s+1) h4 k h1 (by simp at h2; omega)

theorem covers₄_next {b b' N N' : ℕ} {t t' : Tree} (h : Covers₄ r n b' N' t')
    (hc : ∀ k < N', Good₄ (r+1) n b N t (t'.get k))
    (hb : ∀ D s, D ≤ 4 → s ≤ b → s ≤ (n+1)*D → s % 2 = 0 → s ≤ b' + 2*D) :
    Covers₄ (r+1) (n+1) b N t := by
  intro g hg h6 h1 h2
  obtain ⟨v,-,hv⟩ := exists_max_image univ (dg g) ⟨0,mem_univ _⟩
  replace hv := fun i => hv i (mem_univ i)
  have h3 : tot g ≤ (n+1)*dg g v := by
    have h : tot g ≤ ∑ _i : Fin (n+1), dg g v := sum_le_sum fun i _ => hv i
    rwa [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  have h4 := hb _ _ (h1 v) h2 h3 (tot_even g)
  have h5 := tot_del g v
  obtain ⟨k,hk,e,he⟩ := h (del g v) (hg.del v) (h6.comap Fin.succAbove_right_injective) (fun i => by
    have := dg_del g v i
    have := h1 (v.succAbove i)
    omega) (by omega)
  exact hc k hk g v e hg h6 h1 hv h2 he

theorem Covers₄.free {b N : ℕ} {t : Tree} (h : Covers₄ r n b N t) (hr : r < 3) (r' : ℕ) :
    Covers₄ r' n b N t := fun g _ h6 h1 h2 => h g (fun h => by omega) h6 h1 h2

theorem covers₄_zero {t : Tree} {b : ℕ} (h : t.get 0 = 0) : Covers₄ r 0 b 1 t :=
  fun g _ _ _ _ => ⟨0,by norm_num,Equiv.refl _,fun i => i.elim0⟩

end ContactProofs.Search
