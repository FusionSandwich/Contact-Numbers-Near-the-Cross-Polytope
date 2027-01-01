/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LevelTools

/-! # Counting edges of reduced matrices

The excess is twice the number of edges minus twice the number of vertices. -/

open Classical Matrix Finset
noncomputable section
namespace ContactProofs.PaperA

variable {ι : Type*} [Fintype ι] {r : ℕ} {T : Matrix ι ι ℝ} {S : Finset ι}

def nb (T : Matrix ι ι ℝ) (i : ι) : Finset ι := univ.filter fun j => j ≠ i ∧ T i j ≠ 0

theorem mem_nb {i j : ι} : j ∈ nb T i ↔ j ≠ i ∧ T i j ≠ 0 := by simp [nb]
theorem deg_eq (i : ι) : deg T i = (nb T i).card := rfl

def exc (T : Matrix ι ι ℝ) : ℤ := ∑ i, ((deg T i : ℤ) - 2)

theorem exc_eq (T : Matrix ι ι ℝ) :
    exc T = ((∑ i, deg T i : ℕ) : ℤ) - 2*(Fintype.card ι : ℤ) := by
  rw [exc,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
  push_cast
  ring

theorem deg_even (hs : ∀ i j, T i j = T j i) : Even (∑ i, deg T i) := by
  let G : SimpleGraph ι :=
    { Adj := fun i j => j ≠ i ∧ T i j ≠ 0
      symm := ⟨fun i j h => ⟨h.1.symm,by rw [hs]; exact h.2⟩⟩
      loopless := ⟨fun i h => h.1 rfl⟩ }
  have h : ∀ i, G.degree i = deg T i := by
    intro i
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    unfold deg
    congr 1
    ext j
    simp [G]
  have he := G.sum_degrees_eq_twice_card_edges
  simp only [h] at he
  rw [he]
  exact even_two_mul _

theorem deg_le (hs : ∀ i j, T i j = T j i) (i : ι) : deg T i + 1 ≤ Fintype.card ι := by
  have h : nb T i ⊆ univ.erase i := fun j hj => mem_erase.mpr ⟨(mem_nb.mp hj).1,mem_univ _⟩
  have := card_le_card h
  rw [card_erase_of_mem (mem_univ _),card_univ,← deg_eq] at this
  have : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  omega

/-- Sums over a subtype. -/
theorem sum_sub (S : Finset ι) (f : ι → ℤ) : ∑ i : S, f i.val = ∑ i ∈ S, f i :=
  sum_coe_sort S f

theorem deg_sub (S : Finset ι) (i : S) :
    deg (sub T S) i = ((nb T i.val).filter fun j => j ∈ S).card := by
  rw [deg_eq,← card_map (Function.Embedding.subtype _)]
  congr 1
  ext j
  simp only [mem_map,mem_nb,mem_filter,Function.Embedding.subtype_apply,sub]
  constructor
  · rintro ⟨k,⟨h1,h2⟩,rfl⟩
    exact ⟨⟨fun he => h1 (Subtype.ext he),h2⟩,k.property⟩
  · rintro ⟨⟨h1,h2⟩,h3⟩
    exact ⟨⟨j,h3⟩,⟨fun he => h1 (congrArg Subtype.val he),h2⟩,rfl⟩

/-- Deleting one vertex. -/
theorem exc_erase (hs : ∀ i j, T i j = T j i) (v : ι) :
    exc (sub T (univ.erase v)) = exc T - 2*(deg T v : ℤ) + 2 := by
  have h (i : ↥(univ.erase v)) : ((deg (sub T (univ.erase v)) i : ℤ) - 2) =
      ((deg T i.val : ℤ) - 2) - (if i.val ∈ nb T v then 1 else 0) := by
    have hi : i.val ≠ v := (mem_erase.mp i.property).1
    have he : ((nb T i.val).filter fun j => j ∈ univ.erase v) = (nb T i.val).erase v := by
      ext j; simp only [mem_filter,mem_erase,mem_univ,and_true]; tauto
    rw [deg_sub,he]
    by_cases hm : i.val ∈ nb T v
    · have hv : v ∈ nb T i.val := mem_nb.mpr ⟨hi.symm,by rw [hs]; exact (mem_nb.mp hm).2⟩
      have hp := card_pos.mpr ⟨v,hv⟩
      rw [card_erase_of_mem hv,if_pos hm,Nat.cast_sub (by omega),deg_eq]
      push_cast
      ring
    · have hv : v ∉ nb T i.val := fun hv => hm (mem_nb.mpr ⟨hi,by rw [hs]; exact (mem_nb.mp hv).2⟩)
      rw [erase_eq_of_notMem hv,if_neg hm,deg_eq,sub_zero]
  rw [exc,sum_congr rfl (fun i _ => h i),
    sum_sub (univ.erase v) (fun i => ((deg T i : ℤ) - 2) - (if i ∈ nb T v then 1 else 0)),
    sum_sub_distrib]
  have h1 := add_sum_erase univ (fun i => ((deg T i : ℤ) - 2)) (mem_univ v)
  have h2 : ∑ i ∈ univ.erase v, (if i ∈ nb T v then (1:ℤ) else 0) = deg T v := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one,deg_eq]
    congr 2
    ext i
    simp only [mem_filter,mem_erase,mem_univ,and_true,mem_nb]
    tauto
  have h1' : ((deg T v : ℤ) - 2) + ∑ i ∈ univ.erase v, ((deg T i : ℤ) - 2) = exc T := h1
  rw [h2]
  linarith

/-- Keeping only a closed set that leaves out no vertex of degree less than two. -/
theorem exc_closed {C : Finset ι} (hc : Closed T C) (hd : ∀ i, i ∉ C → 2 ≤ deg T i) :
    exc (sub T C) ≤ exc T := by
  have h (i : C) : ((deg (sub T C) i : ℤ) - 2) = (deg T i.val : ℤ) - 2 := by
    rw [deg_sub,filter_true_of_mem,deg_eq]
    intro j hj
    by_contra hn
    exact (mem_nb.mp hj).2 (hc i.val i.property j hn)
  rw [exc,sum_congr rfl (fun i _ => h i),sum_sub C (fun i => (deg T i : ℤ) - 2),exc]
  refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ hi => ?_
  have := hd i hi
  omega

/-- Eliminating a vertex of degree one or two. -/
theorem exc_pivot (hs : ∀ i j, T i j = T j i) {v : ι} (h1 : 1 ≤ deg T v) (h2 : deg T v ≤ 2) :
    exc (pivot T v) ≤ exc T := by
  have h (i : ↥(univ.erase v)) : ((deg (pivot T v) i : ℤ) - 2) ≤
      ((deg T i.val : ℤ) - 2) + (if i.val ∈ nb T v then (deg T v : ℤ) - 2 else 0) := by
    have hi : i.val ≠ v := (mem_erase.mp i.property).1
    have hsub : (nb (pivot T v) i).map (Function.Embedding.subtype _) ⊆
        (nb T i.val).erase v ∪ (if i.val ∈ nb T v then (nb T v).erase i.val else ∅) := by
      intro j hj
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hj
      obtain ⟨h1,h2⟩ := mem_nb.mp hk
      have hki : k.val ≠ i.val := fun he => h1 (Subtype.ext he)
      have hkv : k.val ≠ v := (mem_erase.mp k.property).1
      simp only [Function.Embedding.subtype_apply]
      by_cases hT : T i.val k.val = 0
      · have h3 : T i.val v * T v k.val / T v v ≠ 0 := by
          intro h3; apply h2; simp only [pivot,hT,h3,sub_zero]
        have h4 : T i.val v * T v k.val ≠ 0 := fun h => h3 (by rw [h,zero_div])
        have h5 : i.val ∈ nb T v := mem_nb.mpr ⟨hi,by rw [hs]; exact left_ne_zero_of_mul h4⟩
        rw [if_pos h5]
        exact mem_union_right _ (mem_erase.mpr ⟨hki,mem_nb.mpr ⟨hkv,right_ne_zero_of_mul h4⟩⟩)
      · exact mem_union_left _ (mem_erase.mpr ⟨hkv,mem_nb.mpr ⟨hki,hT⟩⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_map,← deg_eq] at hc
    by_cases hm : i.val ∈ nb T v
    · have hv : v ∈ nb T i.val := mem_nb.mpr ⟨hi.symm,by rw [hs]; exact (mem_nb.mp hm).2⟩
      have hp := card_pos.mpr ⟨v,hv⟩
      rw [if_pos hm,card_erase_of_mem hv,card_erase_of_mem hm,← deg_eq,← deg_eq] at hc
      rw [← deg_eq] at hp
      rw [if_pos hm]
      omega
    · rw [if_neg hm,card_empty] at hc
      have := card_erase_le (s := nb T i.val) (a := v)
      rw [← deg_eq] at this
      rw [if_neg hm]
      omega
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_sub (univ.erase v) (fun i => ((deg T i : ℤ) - 2) +
    (if i ∈ nb T v then (deg T v : ℤ) - 2 else 0)),sum_add_distrib]
  have h3 := add_sum_erase univ (fun i => ((deg T i : ℤ) - 2)) (mem_univ v)
  have h4 : ∑ i ∈ univ.erase v, (if i ∈ nb T v then (deg T v : ℤ) - 2 else 0) =
      (deg T v : ℤ) * ((deg T v : ℤ) - 2) := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    congr 2
    rw [deg_eq]
    congr 1
    ext i
    simp only [mem_filter,mem_erase,mem_univ,and_true,mem_nb]
    tauto
  have h3' : ((deg T v : ℤ) - 2) + ∑ i ∈ univ.erase v, ((deg T i : ℤ) - 2) = exc T := h3
  rw [h4]
  have : deg T v = 1 ∨ deg T v = 2 := by omega
  rcases this with h | h <;> rw [h] at h3' ⊢ <;> push_cast at h3' ⊢ <;> linarith

theorem Conn.deg_pos (h : Conn T) (hn : 2 ≤ Fintype.card ι) (v : ι) : 1 ≤ deg T v := by
  obtain ⟨q,hq⟩ := Fintype.exists_ne_of_one_lt_card (show 1 < Fintype.card ι by omega) v
  obtain ⟨i,hi,j,hj,hT⟩ := h {v} (singleton_nonempty _) ⟨q,by simpa using hq⟩
  rw [mem_singleton] at hi hj
  subst i
  exact card_pos.mpr ⟨j,mem_nb.mpr ⟨hj,hT⟩⟩

/-- Elimination of a vertex keeps the graph connected. -/
theorem Conn.pivot (h : Conn T) (hs : ∀ i j, T i j = T j i)
    (ho : ∀ i j, i ≠ j → T i j ≤ 0) {v : ι} (hv : 0 < T v v) : Conn (pivot T v) := by
  intro A hA hA'
  by_contra! hc
  let emb := Function.Embedding.subtype (fun i => i ∈ univ.erase v)
  let B := A.map emb
  have hB (i : ↥(univ.erase v)) : i.val ∈ B ↔ i ∈ A := by simp [B,emb]
  have hvB : v ∉ B := fun hm => by
    obtain ⟨j,_,hj⟩ := mem_map.mp hm
    exact (mem_erase.mp j.property).1 hj
  have hne (i : ↥(univ.erase v)) : i.val ≠ v := (mem_erase.mp i.property).1
  have key (i j : ↥(univ.erase v)) (hi : i ∈ A) (hj : j ∉ A) :
      T i.val j.val = 0 ∧ T i.val v * T v j.val = 0 := by
    have h0 := hc i hi j hj
    simp only [PaperA.pivot] at h0
    have h1 : T i.val j.val ≤ 0 := ho _ _ (fun he => hj (by rwa [← Subtype.ext he]))
    have h2 : 0 ≤ T i.val v * T v j.val :=
      mul_nonneg_of_nonpos_of_nonpos (ho _ _ (hne i)) (ho _ _ (hne j).symm)
    have h3 := div_nonneg h2 hv.le
    have h4 : T i.val v * T v j.val / T v v = 0 := by linarith
    exact ⟨by linarith,(div_eq_zero_iff.mp h4).resolve_right hv.ne'⟩
  obtain ⟨p,hp⟩ := hA
  obtain ⟨q,hq⟩ := hA'
  by_cases hN : ∃ i ∈ A, T i.val v ≠ 0
  · obtain ⟨i₀,hi₀,hT⟩ := hN
    obtain ⟨i,hi,j,hj,hij⟩ := h (insert v B) ⟨v,mem_insert_self _ _⟩
      ⟨q.val,fun hm => (mem_insert.mp hm).elim (hne q) (fun hm => hq ((hB q).mp hm))⟩
    have hjv : j ≠ v := fun he => hj (he ▸ mem_insert_self _ _)
    have hjA : (⟨j,mem_erase.mpr ⟨hjv,mem_univ _⟩⟩ : ↥(univ.erase v)) ∉ A := fun hm =>
      hj (mem_insert_of_mem ((hB _).mpr hm))
    rcases mem_insert.mp hi with rfl | hi
    · exact hij ((mul_eq_zero.mp (key i₀ _ hi₀ hjA).2).resolve_left hT)
    · obtain ⟨k,hk,rfl⟩ := mem_map.mp hi
      exact hij (key k _ hk hjA).1
  · push Not at hN
    obtain ⟨i,hi,j,hj,hij⟩ := h B ⟨p.val,(hB p).mpr hp⟩ ⟨v,hvB⟩
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hi
    by_cases hjv : j = v
    · subst j
      exact hij (hN k hk)
    · exact hij (key k ⟨j,mem_erase.mpr ⟨hjv,mem_univ _⟩⟩ hk (fun hm => hj ((hB _).mpr hm))).1

/-! ### Tight matrices -/

/-- A connected reduced matrix at level `r` with `n` vertices, excess `x`, and all degrees at
least three. -/
def Tight (r n : ℕ) (x : ℤ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (T : Matrix κ κ ℝ), Level r T ∧ Conn T ∧ (∀ i, 3 ≤ deg T i) ∧
    Fintype.card κ = n ∧ exc T = x

theorem tighten (hr : 5 ≤ r) (n : ℕ) : ∀ (κ : Type) (_ : Fintype κ) (T : Matrix κ κ ℝ),
    Fintype.card κ ≤ n → Level r T → Conn T →
    ∃ m x, Tight r m x ∧ m ≤ Fintype.card κ ∧ x ≤ exc T := by
  induction n with
  | zero =>
    intro κ _ T hn h _
    have := h.size
    omega
  | succ n ih =>
    intro κ _ T hn h hc
    by_cases hd : ∀ i, 3 ≤ deg T i
    · exact ⟨_,_,⟨κ,_,T,h,hc,hd,rfl,rfl⟩,le_rfl,le_rfl⟩
    push Not at hd
    obtain ⟨v,hv⟩ := hd
    have hp : 0 < T v v := by
      by_contra! hn
      have := h.diag hn
      omega
    have h1 := hc.deg_pos (by have := h.size; omega) v
    have hcard : Fintype.card ↥(univ.erase v) + 1 = Fintype.card κ := by
      rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ]
      have := h.size
      omega
    obtain ⟨m,x,ht,hm,hx⟩ := ih _ _ (pivot T v) (by omega) (h.pivot hp) (hc.pivot h.symm h.off hp)
    exact ⟨m,x,ht,by omega,hx.trans (exc_pivot h.symm h1 (by omega))⟩

theorem Tight.basic {n : ℕ} {x : ℤ} (h : Tight r n x) : r+1 ≤ n ∧ (n:ℤ) ≤ x ∧ Even x := by
  obtain ⟨κ,_,T,h,_,hd,rfl,rfl⟩ := h
  refine ⟨h.size,?_,?_⟩
  · have : ∑ _i : κ, (1:ℤ) ≤ exc T := sum_le_sum fun i _ => by have := hd i; omega
    simpa using this
  · rw [exc_eq]
    have := deg_even h.symm
    exact Even.sub (by exact_mod_cast this) (even_two_mul _)

/-- One step of the recursion: delete a vertex of maximum degree `D`, pass to the component with
the negative direction and eliminate the vertices of degree at most two. -/
theorem Tight.step {n : ℕ} {x : ℤ} (h : Tight r n x) (hr : 6 ≤ r) :
    ∃ m y, ∃ D : ℕ, Tight (r-1) m y ∧ m+1 ≤ n ∧ y+2*D ≤ x+2 ∧ 3 ≤ D ∧ D+1 ≤ n ∧
      x+2*n ≤ D*n := by
  obtain ⟨κ,_,T,h,_,hd,rfl,rfl⟩ := h
  have hne : (univ : Finset κ).Nonempty := by
    rw [← card_pos,card_univ]
    have := h.size
    omega
  obtain ⟨v,_,hv⟩ := exists_max_image univ (deg T) hne
  have hS : (univ \ univ.erase v).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_erase_of_mem (mem_univ _)]
    have := card_pos.mpr hne
    omega
  have h1 := h.delete (univ.erase v) (by omega)
  rw [hS] at h1
  obtain ⟨C,hcl,h2,h3⟩ := h1.component
  obtain ⟨m,y,ht,hm,hy⟩ := tighten (by omega) _ _ _ _ le_rfl h2 h3
  have h4 : exc (sub (sub T (univ.erase v)) C) ≤ exc (sub T (univ.erase v)) := by
    refine exc_closed hcl fun i _ => ?_
    have h5 : (nb T i.val).erase v ⊆ (nb T i.val).filter fun j => j ∈ univ.erase v := by
      intro j hj
      rw [mem_erase] at hj
      exact mem_filter.mpr ⟨hj.2,mem_erase.mpr ⟨hj.1,mem_univ _⟩⟩
    rw [deg_sub]
    have h6 := card_le_card h5
    have h7 := pred_card_le_card_erase (s := nb T i.val) (a := v)
    have h8 := hd i.val
    rw [deg_eq] at h8
    omega
  rw [exc_erase h.symm] at h4
  refine ⟨m,y,deg T v,ht,?_,by linarith,hd v,deg_le h.symm v,?_⟩
  · have h5 : Fintype.card C ≤ Fintype.card ↥(univ.erase v) := by
      rw [Fintype.card_coe]
      exact (card_le_univ C)
    have h6 : Fintype.card ↥(univ.erase v) + 1 = Fintype.card κ := by
      rw [Fintype.card_coe,card_erase_of_mem (mem_univ _),card_univ]
      have := h.size
      omega
    omega
  · rw [exc_eq]
    have : ∑ i, deg T i ≤ ∑ _i : κ, deg T v := sum_le_sum fun i hi => hv i hi
    rw [sum_const,card_univ,smul_eq_mul] at this
    have h9 : ((∑ i, deg T i : ℕ) : ℤ) ≤ ((Fintype.card κ * deg T v : ℕ) : ℤ) := by
      exact_mod_cast this
    push_cast at h9 ⊢
    linarith

end ContactProofs.PaperA
