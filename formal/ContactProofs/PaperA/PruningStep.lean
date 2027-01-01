/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.PruningTable
import ContactProofs.PaperA.DepthCost
import ContactProofs.PaperA.WidthThree

/-! # Realization of a maximum-degree pruning step -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d w m n : ℕ} {X : Finset (E d)}

/-- One persistent level of the process, with the original width w. -/
structure Pruned {d : ℕ} (X : Finset (E d)) (w m : ℕ) where
  S : Finset (E d)
  U : Finset (E d)
  D : E d → Finset (E d)
  sub : S ⊆ X
  del : Deletions S U D
  size : S.card = d+3+m
  width : w+3 ≤ d
  order : (central S D).card+w ≤ d+3+m
  edges : noncontacts (central S D) ≤ (central S D).card+pruningBound d w m

namespace Pruned

abbrev B (P : Pruned X w m) := central P.S P.D

/-- The actual vertex selected at the preceding level, with the
pruning and nesting estimates preserved. -/
def Next (P : Pruned X w m) (Q : Pruned X w n) : Prop :=
  ∃ v ∈ P.B, Q.S = P.S.erase v ∧ Q.B ⊆ P.B.erase v ∧
    (∀ x ∈ P.B, (neighbors P.B x).card ≤ (neighbors P.B v).card) ∧
    noncontacts Q.B + P.B.card + (neighbors P.B v).card ≤ noncontacts P.B + Q.B.card + 1

theorem start (hd : d = 6 ∨ d = 7) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 4*d+1) (hp : Deep X 1) :
    ∃ w, ∃ P : Pruned X w d, P.S = X ∧ P.U.card+w = X.card := by
  obtain ⟨U,D,H⟩ := (hp.robust (by omega)).data hX
  have hu := H.root.width_three hX (by omega) hn he
  have hb := card_le_card H.family.subset
  have ha := card_le_card H.root.subset
  have hg := H.root.linked.cycle_mono H.family.subset H.family.nonempty
  have hx := noncontacts_mono H.root.subset
  let w := X.card-U.card
  have hw : w+3 ≤ d := by unfold w; omega
  have hh : U.card+w = X.card := by unfold w; omega
  have hlim : pruningBound d w d = 2*d-2+w := by
    rcases hd with rfl|rfl <;> norm_num [pruningBound]
  refine ⟨w,⟨X,U,D,Subset.refl _,H,by omega,hw,by omega,?_⟩,rfl,hh⟩
  rw [hlim]
  omega

theorem next_level (P : Pruned X w m) (hd : d = 6 ∨ d = 7)
    (hp : Deep X 1) (hl : 3 ≤ m) (hu : m ≤ d) :
    ∃ Q : Pruned X w (m-1), P.Next Q := by
  have hn := P.size
  have hs := hp.subset P.sub
  obtain ⟨v,hv,hmax⟩ := exists_max_image P.B (fun u => (neighbors P.B u).card)
    P.del.family.nonempty
  obtain ⟨x,hx,h3,h4,h5⟩ := P.del.pick (by omega)
  have hdeg := hmax x hx
  obtain ⟨V,D',H,hb,he⟩ := P.del.child hs (by omega) hv
  have hlim := pruning_step hd P.width hl hu P.order P.edges he
    (h3.trans hdeg) (fun h => (h4 h).trans hdeg) (fun h => (h5 h).trans hdeg)
  have hw := P.order
  have hsize : (P.S.erase v).card = d+3+(m-1) := by
    rw [card_erase_of_mem (central_sub _ _ hv)]
    omega
  have hsub : central (P.S.erase v) D' ⊆ P.B.erase v :=
    subset_erase.mpr ⟨P.del.nesting H (erase_subset v P.S),
      fun hm => notMem_erase v P.S (central_sub _ _ hm)⟩
  exact ⟨⟨P.S.erase v,V,D',(erase_subset v _).trans P.sub,H,hsize,P.width,by omega,hlim⟩,
    v,hv,rfl,hsub,hmax,he⟩

theorem Next.subset {P : Pruned X w m} {Q : Pruned X w n} (h : P.Next Q) : Q.S ⊆ P.S := by
  obtain ⟨v,_,he,_⟩ := h
  rw [he]
  exact erase_subset _ _

theorem lower (P : Pruned X w m) (hp : Deep X 1) (hm : 2 ≤ m) :
    P.B.card + 2*m ≤ noncontacts P.B + 3 := by
  have hn := P.size
  have he := (depth_cost (m-2) (t := 1) (by decide) P.del (hp.subset P.sub) (by omega)).1
  change (central P.S P.D).card + 2*m ≤ noncontacts (central P.S P.D) + 3
  omega

end Pruned
#print axioms Pruned.next_level
#print axioms Pruned.lower

end ContactProofs.PaperA
