/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Realisation
import ContactProofs.Next.Soundness
import ContactProofs.Values.Near

/-! # NEXT §§1–2. Reducing an upper bound to the stated search and exclusions -/

open Finset Classical
namespace ContactProofs.Next
open PaperA

variable {d n k : ℕ} {b : ℕ → ℕ} {L : List (Residue n)}

/-- A table of noncontact bounds, used only on proper restrictions. -/
def Prior (d n : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ X : Finset (E d), Separated X → X.card < n → b X.card ≤ noncontacts X

theorem Layout.budget {p : Fin n → E d} (h : Layout p) (prev : Prior d n b) :
    Budget d b (paint p) := by
  intro V hn
  rw [h.edges_eq,← h.size V]
  refine ⟨prev _ (h.separated V) (by rwa [h.size]),?_,?_⟩
  · intro he
    obtain ⟨x,hx,_,hy⟩ := Values.has_far (V.image p) (by omega)
    exact Values.linked hx hy
  · intro he
    have ht := Values.near_bound _ (h.separated V) he
    change _ ≤ d + noncontacts (V.image p) at ht
    omega

theorem Realisation.of_match {p : Fin n → E d} {r : Residue n} (h : Layout p)
    {σ : Equiv.Perm (Fin n)} (hf : r.Matches (paint p) σ) :
    Realisation r (p ∘ σ) :=
  ⟨fun i j he => h.sep _ _ (σ.injective.ne he),
   fun i j => (hf i j).1.trans (painted _ _ _),
   fun i j hu he => (painted_two _ _ _).mp ((hf i j).2 hu he)⟩

/-- Every graph in the search list has been ruled out geometrically. -/
theorem search_bound (search : Search d n k b L) (prev : Prior d n b)
    (exc : Excludes d L) (X : Finset (E d)) (hs : Separated X) (hn : X.card = n) :
    k < noncontacts X := by
  obtain ⟨p,hp,rfl⟩ := enumerate_set hs hn
  by_contra! h
  obtain ⟨r,hr,σ,hf⟩ := search (paint p) (by rwa [hp.edges_eq]) (hp.budget prev) hp.passes
  exact exc _ hr _ (Realisation.of_match hp hf)

theorem from_search {m : ℕ} (hm : n.choose 2 = m + k + 1)
    (lower : m ∈ contactCounts d n) (search : Search d n k b L)
    (prev : Prior d n b) (exc : Excludes d L) : IsMaxContacts d n m := by
  refine ⟨lower,?_⟩
  rintro e ⟨X,hn,hs,rfl⟩
  have he := search_bound search prev exc X hs hn
  rw [noncontacts,hn,hm] at he
  omega

#print axioms from_search
end ContactProofs.Next
