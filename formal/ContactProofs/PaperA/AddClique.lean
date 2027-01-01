/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Cross
import ContactProofs.PaperA.ManyArithmetic
import ContactProofs.PaperA.Missing

/-! # Adding a contact clique with prescribed degree into the core -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d j a : ℕ} {S T : Finset (E d)}

/-- Each point of the clique contributes a fixed number of noncontacts
with the old set and no noncontacts with earlier additions. -/
theorem add_clique (hs : Separated S) (hsep : ∀ x ∈ T, ∀ z ∈ S, 1 ≤ dist x z)
    (hcl : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → dist x y = 1)
    (ha : ∀ x ∈ T, misses S x = a) :
    (S ∪ T).card = S.card + T.card ∧ Separated (S ∪ T) ∧
      noncontacts (S ∪ T) = noncontacts S + T.card*a := by
  induction T using Finset.induction_on with
  | empty => simp [hs]
  | @insert x T hx ih =>
    obtain ⟨hn,hs',he⟩ := ih (fun _ h => hsep _ (mem_insert_of_mem h))
      (fun _ h _ h' => hcl _ (mem_insert_of_mem h) _ (mem_insert_of_mem h'))
      (fun _ h => ha _ (mem_insert_of_mem h))
    have hxt (y : E d) (hy : y ∈ T) : dist x y = 1 :=
      hcl x (mem_insert_self _ _) y (mem_insert_of_mem hy) (fun he => hx (he ▸ hy))
    have hp (z : E d) (hz : z ∈ S ∪ T) : 1 ≤ dist x z :=
      (mem_union.mp hz).elim (hsep x (mem_insert_self _ _) z) (fun h => (hxt _ h).ge)
    have hmiss : misses (S ∪ T) x = a := by
      have hz : T.filter (fun y => dist x y ≠ 1) = ∅ := by
        ext y
        simp only [mem_filter,notMem_empty,iff_false]
        exact fun h => h.2 (hxt y h.1)
      rw [misses,filter_union,hz,union_empty]
      exact ha x (mem_insert_self _ _)
    have hu : S ∪ insert x T = insert x (S ∪ T) := by
      ext z
      simp only [mem_insert,mem_union]
      tauto
    rw [hu,card_insert_of_notMem (fresh hp),card_insert_of_notMem hx,hn,
      noncontacts_insert (fresh hp),he,hmiss]
    exact ⟨by omega,sep_insert hs' hp,by ring⟩

theorem clique_lower (hd : 1 ≤ d) (x : Fin j → E d)
    (hsep : ∀ i, ∀ z ∈ cross d, 1 ≤ dist (x i) z)
    (hcl : ∀ i l, i ≠ l → dist (x i) (x l) = 1)
    (ha : ∀ i, degree (cross d) (x i) + a = d)
    (hl : manyLoss d j = j*a) : manyValue d j ∈ contactCounts d (2*d+j) := by
  have hi := (image_packing (p := x) (fun i l h => (hcl i l h).ge)).1
  let T := univ.image x
  have ht : T.card = j := (card_image_of_injective _ hi).trans (by simp)
  have hsep' (y : E d) (hy : y ∈ T) : ∀ z ∈ cross d, 1 ≤ dist y z := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hsep i
  have hcl' (y : E d) (hy : y ∈ T) (z : E d) (hz : z ∈ T) (hne : y ≠ z) : dist y z = 1 := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨l,_,rfl⟩ := mem_image.mp hz
    exact hcl i l (fun e => hne (congrArg x e))
  have hm (y : E d) (hy : y ∈ T) : misses (cross d) y = d+a := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    have h := degree_add_misses (cross d) (x i)
    rw [cross_card] at h
    have := ha i
    omega
  obtain ⟨hn,hs,he⟩ := add_clique (cross_separated d) hsep' hcl' hm
  rw [cross_card,ht] at hn
  have hc : noncontacts (cross d) = d := by
    rw [noncontacts,cross_card,cross_contacts]
    have h : (2*d).choose 2 = 2*d*(d-1)+d := by simpa using many_choose hd 0
    omega
  rw [hc,ht] at he
  have hcost : noncontacts (cross d ∪ T) = (j+1)*d + manyLoss d j := by rw [he,hl]; ring
  refine ⟨_,hn,hs,?_⟩
  rw [noncontacts,hn,many_balance hd] at hcost
  have hpos : 0 < (j+1)*d := Nat.mul_pos (by omega) hd
  omega

#print axioms add_clique
#print axioms clique_lower

end ContactProofs.PaperA
