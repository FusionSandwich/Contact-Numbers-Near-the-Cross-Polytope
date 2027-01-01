/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Connected

/-! # One and two initial values on connected blocks of small degree -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ}

def neighbors (B : Finset (E d)) (x : E d) : Finset (E d) :=
  B.filter fun y => 1 < dist x y

theorem neighbor_mem {B : Finset (E d)} {x y : E d} :
    y ∈ neighbors B x ↔ y ∈ B ∧ 1 < dist x y := mem_filter

/-- The homogeneous row equation at a zero coordinate determines the last
unknown neighbor whenever all other neighbors already vanish. -/
def Propagates (B : Finset (E d)) (u : E d → ℝ) : Prop :=
  ∀ x ∈ B, u x = 0 → ∀ y ∈ neighbors B x,
    (∀ z ∈ neighbors B x, z ≠ y → u z = 0) → u y = 0

variable {B : Finset (E d)} {u : E d → ℝ} {a b : E d}

theorem Linked.has_neighbor (hl : Linked B) (hn : 2 ≤ B.card) (ha : a ∈ B) :
    (neighbors B a).Nonempty := by
  have hnot : ¬ B ⊆ {a} := by
    intro h
    have h' := card_le_card h
    rw [card_singleton] at h'
    omega
  obtain ⟨x, hx, _, y, _, hy, he⟩ := hl.2 {a} ⟨a, ha, mem_singleton_self a⟩ hnot
  rw [mem_singleton] at hy
  exact ⟨x, neighbor_mem.mpr ⟨hx, by rw [dist_comm, ← hy]; exact he⟩⟩

lemma neighbor_self (B : Finset (E d)) (x : E d) : x ∉ neighbors B x := by
  intro h
  have he := (neighbor_mem.mp h).2
  rw [dist_self] at he
  exact (by norm_num : ¬ (1 : ℝ) < 0) he

lemma edge_small (hn : B.card = 2) : ∀ x ∈ B, (neighbors B x).card ≤ 1 := by
  intro x hx
  have hsub : neighbors B x ⊆ B.erase x := by
    intro y hy
    refine mem_erase.mpr ⟨?_, (neighbor_mem.mp hy).1⟩
    exact fun he => neighbor_self B x (he ▸ hy)
  have h := card_le_card hsub
  rwa [card_erase_of_mem hx, hn] at h

theorem Propagates.one (h : Propagates B u) (hl : Linked B)
    (hd : ∀ x ∈ B, (neighbors B x).card ≤ 1) (ha : a ∈ B) (hz : u a = 0) :
    ∀ x ∈ B, u x = 0 := by
  let R := B.filter fun x => u x = 0
  have hsub : B ⊆ R := by
    by_contra hn
    obtain ⟨x, hx, hnx, y, hy, hyr, he⟩ :=
      hl.2 R ⟨a, ha, mem_filter.mpr ⟨ha,hz⟩⟩ hn
    have hxy : x ∈ neighbors B y := neighbor_mem.mpr ⟨hx, by rwa [dist_comm]⟩
    apply hnx
    refine mem_filter.mpr ⟨hx, h y hy (mem_filter.mp hyr).2 x hxy ?_⟩
    intro z hz' hne
    exact (hne (card_le_one.mp (hd y hy) z hz' x hxy)).elim
  exact fun x hx => (mem_filter.mp (hsub hx)).2

/-- On a path or a cycle, two consecutive zeros propagate to every vertex.
The cut consists of the zeros already adjacent to another zero. -/
theorem Propagates.two (h : Propagates B u) (hl : Linked B)
    (hd : ∀ x ∈ B, (neighbors B x).card ≤ 2) (ha : a ∈ B) (hb : b ∈ neighbors B a)
    (hza : u a = 0) (hzb : u b = 0) : ∀ x ∈ B, u x = 0 := by
  let R := B.filter fun x => u x = 0 ∧ ∃ y ∈ neighbors B x, u y = 0
  have hsub : B ⊆ R := by
    by_contra hn
    have haR : a ∈ R := mem_filter.mpr ⟨ha,hza,b,hb,hzb⟩
    obtain ⟨x, hx, hnx, y, hy, hyr, he⟩ := hl.2 R ⟨a, ha, haR⟩ hn
    obtain ⟨hzy,z,hz,hzz⟩ := (mem_filter.mp hyr).2
    have hxy : x ∈ neighbors B y := neighbor_mem.mpr ⟨hx, by rwa [dist_comm]⟩
    have hyx : y ∈ neighbors B x := neighbor_mem.mpr ⟨hy, he⟩
    have hzx : z ≠ x := by
      intro heq
      exact hnx (mem_filter.mpr ⟨hx, heq ▸ hzz, y, hyx, hzy⟩)
    have hle : ((neighbors B y).erase x).card ≤ 1 := by
      rw [card_erase_of_mem hxy]
      have := hd y hy
      omega
    apply hnx
    refine mem_filter.mpr ⟨hx, h y hy hzy x hxy ?_, y, hyx, hzy⟩
    intro w hw hne
    have heq := card_le_one.mp hle w (mem_erase.mpr ⟨hne,hw⟩) z (mem_erase.mpr ⟨hzx,hz⟩)
    exact heq.symm ▸ hzz
  exact fun x hx => (mem_filter.mp (hsub hx)).2.1

#print axioms Propagates.one
#print axioms Propagates.two

end ContactProofs.PaperA
