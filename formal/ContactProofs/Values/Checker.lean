/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Values.Radical
import ContactProofs.Values.Basics

/-! Correctness of the list recursion over unordered pairs. -/

namespace ContactProofs.Values.Cert

open Classical Finset

variable {c : Data}

private theorem bind_eq {a b : Option ℕ} {k : ℕ}
    (h : (do let i ← a; let j ← b; return i+j) = some k) :
    ∃ i j, a = some i ∧ b = some j ∧ i+j = k := by
  cases a with
  | none => cases h
  | some i =>
    cases b with
    | none => cases h
    | some j => exact ⟨i,j,rfl,rfl,Option.some.inj h⟩

private theorem row_spec (hd : 0 < c.den) (x : Row) (xs : List Row) (k : ℕ)
    (h : rowCount c x xs = some k) (hn : (xs.map (point c)).Nodup) :
    (∀ y ∈ (xs.map (point c)).toFinset, 1 ≤ dist (point c x) y) ∧
    degree (xs.map (point c)).toFinset (point c x) = k := by
  induction xs generalizing k with
  | nil =>
    rw [rowCount, Option.some.injEq] at h
    subst k
    simp [degree]
  | cons y ys ih =>
    rw [rowCount] at h
    obtain ⟨i,j,hi,hj,rfl⟩ := bind_eq h
    rw [List.map_cons, List.nodup_cons] at hn
    obtain ⟨hxy,hi'⟩ := pair_spec hd hi
    obtain ⟨hy,hj'⟩ := ih j hj hn.2
    rw [List.map_cons, List.toFinset_cons]
    refine ⟨?_, ?_⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy
      · exact hy _ hz
    · have hf : point c y ∉ (ys.map (point c)).toFinset := by
        rw [List.mem_toFinset]
        exact hn.1
      rw [deg_add hf, hi', hj']

private theorem count_spec (hd : 0 < c.den) (xs : List Row) (m : ℕ)
    (h : count c xs = some m) :
    (xs.map (point c)).Nodup ∧ Separated (xs.map (point c)).toFinset ∧
      contacts (xs.map (point c)).toFinset = m := by
  induction xs generalizing m with
  | nil =>
    rw [count, Option.some.injEq] at h
    subst m
    simp [Separated]
  | cons x xs ih =>
    rw [count] at h
    obtain ⟨i,j,hi,hj,rfl⟩ := bind_eq h
    obtain ⟨hn,hs,hc⟩ := ih j hj
    obtain ⟨hx,hg⟩ := row_spec hd x xs i hi hn
    have hf := fresh hx
    rw [List.map_cons, List.nodup_cons, List.toFinset_cons, edge_add hf, hg, hc]
    rw [List.mem_toFinset] at hf
    exact ⟨⟨hf, hn⟩, sep_insert hs hx, rfl⟩

/-- A successful coordinate certificate realizes the specified contact count. -/
theorem sound (c : Data) (d n m : ℕ) (h : check c d n m = true) :
    m ∈ contactCounts d n := by
  rw [check, decide_eq_true_eq] at h
  obtain ⟨hd,rfl,rfl,h⟩ := h
  obtain ⟨hn,hs,hc⟩ := count_spec hd c.points m h
  exact ⟨(c.points.map (point c)).toFinset,
    by rw [List.toFinset_card_of_nodup hn, List.length_map], hs, hc⟩

/-- NEAR, planar exceptional endpoint. -/
theorem triangular : 7 ∈ contactCounts 2 5 :=
  sound ⟨[1,3], 2, [[(0,0),(0,0)],[(2,0),(0,0)],[(1,0),(0,1)],
    [(3,0),(0,1)],[(4,0),(0,0)]]⟩ 2 5 7 (by decide +kernel)

end ContactProofs.Values.Cert

#print axioms ContactProofs.Values.Cert.sound
