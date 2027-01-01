/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Moves

/-! # The search as a whole -/

open Classical Finset
namespace ContactProofs.Search
noncomputable local instance (priority := 5000) eqFin5 (n : ℕ) : DecidableEq (Fin n) :=
  fun a b => Classical.propDecidable (a = b)

variable {n r : ℕ}

/-- Certificates for one graph: impossible attachments, attachments in the next list, and
reversed eliminations. -/
structure Node where
  cs : List Cert
  hs : List Hit
  ms : List Move

/-- A graph of level `r` with a vertex `v` of greatest degree. -/
structure Outer (r B : ℕ) {m : ℕ} (g : SimpleGraph (Fin (m+1))) (v : Fin (m+1)) : Prop where
  red : Reduced r g
  four : ∀ i, 4 ≤ dg g i
  top : ∀ i, dg g i ≤ dg g v
  few : tot g ≤ 2*B
  cap : dg g v = 4 → tot g + 2 ≤ 2*B

/-- Every graph from which `x` is reached by a deletion and eliminations is in `L`. -/
def Safe (r B : ℕ) (L : ∀ n, SimpleGraph (Fin n) → Prop) (n x : ℕ) : Prop :=
  ∀ (m : ℕ) (g : SimpleGraph (Fin (m+1))) (v : Fin (m+1)), Outer r B g v →
    ∀ H : SimpleGraph (Fin n), Reach (del g v) n H →
      ∀ e : Fin n ≃ Fin n, Draws n x (H.comap e) → L (m+1) g

/-- The check of one graph `G`. The table `t` holds the graphs of level `r` with `n+1` vertices,
`t'` the next graphs of the same run. -/
noncomputable def Node.ok (r B n N N' : ℕ) (t t' : Tree) (G : ℕ) (d : Node) : Bool :=
  @Node.rec (fun _ => Bool) (fun cs hs ms => force (pack G n) fun dv => clean n G dv ?&
    (attach r n 4 (Nat.mul 2 B) (Nat.sub (Nat.mul 2 B) 2) N t G dv cs hs ?&
      (Nat.ble B (Nat.add (Nat.mul 2 n) 3) ?|
        moves n (Nat.sub (Nat.mul 2 B) 10) (Nat.mul 2 B) N' t' G dv ms))) d

theorem Outer.pots {B m : ℕ} {g : SimpleGraph (Fin (m+1))} {v : Fin (m+1)} (h : Outer r B g v) :
    pot 3 (del g v) + 10 ≤ 2*B ∧ pot 4 (del g v) ≤ 2*B ∧ 2*(m+1) ≤ B := by
  have h1 := tot_del g v
  have h2 := h.four v
  have h3 (i : Fin m) : 3 ≤ dg (del g v) i := by
    have := dg_del g v i
    have := h.four (v.succAbove i)
    split_ifs at * <;> omega
  refine ⟨?_,?_,?_⟩
  · rw [pot_eq h3]
    have := h.few
    rcases h2.eq_or_lt with h2 | h2
    · have := h.cap h2.symm; omega
    · omega
  · have h4 : pot 4 (del g v) ≤ tot (del g v) + 2*dg g v := by
      unfold pot tot
      rw [← dg_sum g v,mul_sum,← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := dg_del g v i
      have := h.four (v.succAbove i)
      split_ifs at * <;> omega
    have := h.few
    omega
  · have h4 : ∑ _i : Fin (m+1), 4 ≤ tot g := sum_le_sum fun i _ => h.four i
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h4
    have := h.few
    omega

theorem Node.sound {B N N' G : ℕ} {t t' : Tree} {d : Node} {L : ∀ n, SimpleGraph (Fin n) → Prop}
    (hn : n + 1 ≤ 32) (hB : B < 2048) (h : d.ok r B n N N' t t' G = true)
    (hL : ∀ g : SimpleGraph (Fin (n+1)), Found N t g → L (n+1) g)
    (hN : ∀ k < N', Safe r B L (n+1) (t'.get k)) : Safe r B L n G := by
  obtain ⟨cs,hs,ms⟩ := d
  change force (pack G n) (fun dv => clean n G dv ?&
    (attach r n 4 (Nat.mul 2 B) (Nat.sub (Nat.mul 2 B) 2) N t G dv cs hs ?&
      (Nat.ble B (Nat.add (Nat.mul 2 n) 3) ?|
        moves n (Nat.sub (Nat.mul 2 B) 10) (Nat.mul 2 B) N' t' G dv ms))) = true at h
  rw [force_eq,and_iff,and_iff,or_iff,ble_iff] at h
  obtain ⟨hc,ha,hm⟩ := h
  intro m g v ho H hR e hG
  obtain ⟨p3,p4,hmB⟩ := ho.pots
  cases hR with
  | refl =>
    obtain ⟨f,h0,h1⟩ := place v e
    refine hL g (Found.map (e := f) ?_)
    refine attach_sound hn hc ha (ho.red.map f) (by rwa [del_place h1]) (fun i => ?_) (fun i => ?_)
      ?_ fun h4 => ?_
    · rw [dg_map]; exact ho.four _
    · rw [dg_map,dg_map,h0]; exact ho.top _
    · rw [tot_map]; exact ho.few
    · rw [dg_map,h0] at h4
      have := ho.cap h4
      rw [tot_map]
      exact Nat.le_sub_of_add_le this
  | @step _ G' hR w hw =>
    have hle := hR.le
    have hm := hm.resolve_left fun h => by
      have : B ≤ 2*n+3 := h
      omega
    obtain ⟨f,h0,h1⟩ := place w e
    have h2 := (hR.pot (c := 3) le_rfl)
    have h3 := (hR.pot (c := 4) (by norm_num))
    obtain ⟨k,hk,e',he⟩ := moves_sound hn hc hm (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by
        change 2*B < 4096; omega)) (g := G'.comap f)
      (by rwa [elim_place h0 h1]) (by rw [dg_map,h0]; exact hw)
      (by rw [pot_map]; change _ ≤ 2*B-10; omega) (by rw [pot_map]; change _ ≤ 2*B; omega)
    exact hN k hk m g v ho G' hR (e'.trans f) he

/-- The checks of consecutive entries of the table `u`. -/
noncomputable def runNodes (r B n N N' : ℕ) (t t' u : Tree) (l : List Node) : ℕ → Bool :=
  @List.rec Node (fun _ => ℕ → Bool) (fun _ => true)
    (fun d _ ih k => force (u.get k) (fun G => d.ok r B n N N' t t' G) ?& ih (Nat.succ k)) l

theorem runNodes_sound {B N N' : ℕ} {t t' u : Tree} {L : ∀ n, SimpleGraph (Fin n) → Prop}
    (hn : n + 1 ≤ 32) (hB : B < 2048)
    (hL : ∀ g : SimpleGraph (Fin (n+1)), Found N t g → L (n+1) g)
    (hN : ∀ k < N', Safe r B L (n+1) (t'.get k)) : ∀ (l : List Node) (s : ℕ),
      runNodes r B n N N' t t' u l s = true → ∀ k, s ≤ k → k < s + l.length → Safe r B L n (u.get k)
  | [], s, _, k, h1, h2 => absurd h2 (by simp; omega)
  | d :: l, s, h, k, h1, h2 => by
    obtain ⟨h3,h4⟩ := (and_iff _ _).mp (show (force (u.get s) (fun G => d.ok r B n N N' t t' G) ?&
      runNodes r B n N N' t t' u l (s+1)) = true from h)
    rw [force_eq] at h3
    rcases h1.eq_or_lt with rfl | h1
    · exact Node.sound hn hB h3 hL hN
    · exact runNodes_sound hn hB hL hN l (s+1) h4 k h1 (by simp at h2; omega)

/-- The tables of one level: number of entries and entries, by number of vertices. -/
structure Lists where
  N : ℕ → ℕ
  T : ℕ → Tree

def Lists.has (L : Lists) (n : ℕ) (g : SimpleGraph (Fin n)) : Prop := Found (L.N n) (L.T n) g

/-- Every listed graph has more than `b-30` for the sum of its degrees. -/
noncomputable def many (n b N : ℕ) (t : Tree) : Bool :=
  every N fun k => force (t.get k) fun G => force (pack G n) fun dv => clean n G dv ?&
    Nat.ble (Nat.succ b) (Nat.add (total (dig dv) n) 30)

theorem many_sound {b N : ℕ} {t : Tree} (hn : n ≤ 32) (h : many n b N t = true)
    {g : SimpleGraph (Fin n)} (hg : Found N t g) : b < tot g + 30 := by
  obtain ⟨k,hk,e,he⟩ := hg
  have h1 := every_sound h k hk
  rw [force_eq,force_eq,and_iff,ble_iff,total_eq] at h1
  obtain ⟨h2,h3⟩ := h1
  rw [← tot_map g e]
  unfold tot
  rw [sum_congr rfl fun i _ => clean_dg h2 hn he i]
  exact h3

theorem full_next {B : ℕ} {M L : Lists} (hr : 7 ≤ r) (hB : 15 ≤ B)
    (hM : Full (r-1) (B-5) M.has) (hmin : ∀ n g, L.has n g → 2*B < tot g + 30)
    (hs : ∀ n, ∀ k < M.N n, Safe r B L.has n ((M.T n).get k)) : Full r B L.has := by
  refine full_step hr hB hM hmin fun n g v h1 h2 h3 h4 h5 ⟨k,H,h6,h7⟩ => ?_
  obtain ⟨i,hi,e,he⟩ := h7
  exact hs k i hi n g v ⟨h1,h2,h3,h4,h5⟩ H h6 e he

/-! ### The first levels -/

/-- The check of one graph when no vertex is eliminated. -/
noncomputable def Node.low (r n δ b N : ℕ) (t : Tree) (G : ℕ) (d : Node) : Bool :=
  @Node.rec (fun _ => Bool) (fun cs hs _ => force (pack G n) fun dv => clean n G dv ?&
    attach r n δ b b N t G dv cs hs) d

noncomputable def runLow (r n δ b N : ℕ) (t u : Tree) (l : List Node) : ℕ → Bool :=
  @List.rec Node (fun _ => ℕ → Bool) (fun _ => true)
    (fun d _ ih k => force (u.get k) (fun G => d.low r n δ b N t G) ?& ih (Nat.succ k)) l

/-- Every graph of level `r` on `n` labels with least degree `δ` and degree sum at most `b`. -/
def Covers (r n δ b N : ℕ) (t : Tree) : Prop :=
  ∀ g : SimpleGraph (Fin n), Reduced r g → (∀ i, δ ≤ dg g i) → tot g ≤ b → Found N t g

/-- One attachment is checked. -/
def Good (r n δ b N : ℕ) (t : Tree) (G : ℕ) : Prop :=
  ∀ (g : SimpleGraph (Fin (n+1))) (v : Fin (n+1)) (e : Fin n ≃ Fin n), Reduced r g →
    (∀ i, δ ≤ dg g i) → (∀ i, dg g i ≤ dg g v) → tot g ≤ b → Draws n G ((del g v).comap e) →
    Found N t g

theorem runLow_sound {δ b N : ℕ} {t u : Tree} (hn : n + 1 ≤ 32) : ∀ (l : List Node) (s : ℕ),
      runLow r n δ b N t u l s = true → ∀ k, s ≤ k → k < s + l.length → Good r n δ b N t (u.get k)
  | [], s, _, k, h1, h2 => absurd h2 (by simp; omega)
  | d :: l, s, h, k, h1, h2 => by
    obtain ⟨h3,h4⟩ := (and_iff _ _).mp (show (force (u.get s) (fun G => d.low r n δ b N t G) ?&
      runLow r n δ b N t u l (s+1)) = true from h)
    rw [force_eq] at h3
    rcases h1.eq_or_lt with rfl | h1
    · intro g v e h5 h6 h7 h8 h9
      obtain ⟨cs,hs,ms⟩ := d
      change force (pack (u.get s) n) (fun dv => clean n (u.get s) dv ?&
        attach r n δ b b N t (u.get s) dv cs hs) = true at h3
      rw [force_eq,and_iff] at h3
      obtain ⟨f,h0,hf⟩ := place v e
      refine Found.map (e := f) ?_
      refine attach_sound hn h3.1 h3.2 (h5.map f) (by rwa [del_place hf]) (fun i => ?_) (fun i => ?_)
        ?_ fun _ => ?_
      · rw [dg_map]; exact h6 _
      · rw [dg_map,dg_map,h0]; exact h7 _
      · rw [tot_map]; exact h8
      · rw [tot_map]; exact h8
    · exact runLow_sound hn l (s+1) h4 k h1 (by simp at h2; omega)

theorem tot_even (g : SimpleGraph (Fin n)) : tot g % 2 = 0 := by
  have h := g.sum_degrees_eq_twice_card_edges
  have h1 : ∀ i, g.degree i = dg g i := fun i => by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold dg
    congr 1
    ext j
    simp [mem_nbr]
  unfold tot
  rw [← sum_congr rfl fun i _ => h1 i,h]
  omega

theorem covers_next {δ δ' b b' N N' : ℕ} {t t' : Tree} (h : Covers r n δ' b' N' t')
    (hc : ∀ k < N', Good (r+1) n δ b N t (t'.get k)) (hδ : δ' + 1 ≤ δ ∨ δ' = 0)
    (hb : ∀ D s, δ ≤ D → s ≤ b → s ≤ (n+1)*D → s % 2 = 0 → s ≤ b' + 2*D) :
    Covers (r+1) (n+1) δ b N t := by
  intro g hg h1 h2
  obtain ⟨v,-,hv⟩ := exists_max_image univ (dg g) ⟨0,mem_univ _⟩
  replace hv := fun i => hv i (mem_univ i)
  have h3 : tot g ≤ (n+1)*dg g v := by
    have h : tot g ≤ ∑ _i : Fin (n+1), dg g v := sum_le_sum fun i _ => hv i
    rwa [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  have h4 := hb _ _ (h1 v) h2 h3 (tot_even g)
  have h5 := tot_del g v
  obtain ⟨k,hk,e,he⟩ := h (del g v) (hg.del v) (fun i => by
    have := dg_del g v i
    have := h1 (v.succAbove i)
    split_ifs at * <;> omega) (by omega)
  exact hc k hk g v e hg h1 hv h2 he

theorem Covers.free {δ b N : ℕ} {t : Tree} (h : Covers r n δ b N t) (hr : r < 3) (r' : ℕ) :
    Covers r' n δ b N t := fun g _ h1 h2 => h g (fun h => by omega) h1 h2

theorem covers_zero {t : Tree} {b : ℕ} (h : t.get 0 = 0) : Covers r 0 0 b 1 t :=
  fun g _ _ _ => ⟨0,by norm_num,Equiv.refl _,fun i => i.elim0⟩

end ContactProofs.Search
