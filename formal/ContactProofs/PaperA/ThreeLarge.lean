/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.Depth
import ContactProofs.PaperA.ThreeInterval
import ContactProofs.PaperA.ThreeBudget
import ContactProofs.PaperA.DimensionBudget
import ContactProofs.PaperA.Extract

/-! # Theorem `th:three` from dimension eight onwards -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {d : ℕ} {X : Finset (E d)}

/-- Extract the entire spherical section and apply both budgets. -/
theorem three_large_core (hd : 8 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X)
    (he : noncontacts X ≤ 4*d+1) (h8 : d = 8 → noncontacts X ≤ 31) :
    ContainsCross X := by
  obtain ⟨Y,hy,hy',hc⟩ := depth_large hd hn hX he h8
  obtain ⟨c,hc⟩ := extract_center hX hy (by omega) hc
  let Z := sphereSlice X c
  let q := (criticalParts (N Z)).card
  have hs : OnSphere Z c := slice_sphere X c
  have hz : Z ⊆ X := slice_subset _ _
  have hZ := separated_subset hX hz
  have hsize : d+4 ≤ Z.card := hy'.trans (card_le_card hc)
  have hmax := hs.size_le hZ
  have hq : Z.card-d ≤ q := (hs.critical_bounds hZ).1
  have hb : (X.card-Z.card+1)*q ≤ noncontacts X := sphere_budget_simple hX c
  have ht : X.card+(X.card-Z.card)*q ≤ d+1+noncontacts X+q := dimension_budget hX c
  have hi := three_interval hd (i := X.card-Z.card) (q := q)
    (by omega) (by omega) (by omega) he hb (by rw [← hn]; exact ht)
  exact (containsCross_iff _).mpr ⟨Z,hz,hs.full_cross hZ (by omega)⟩

theorem upper_three_large (hd : 8 ≤ d) (hn : X.card = 2*d+3) (hX : Separated X) :
    contacts X ≤ Values.twoDPlusThreeValue d := by
  by_contra! h
  have he := three_sparse (by omega) hn h
  apply no_three_core (by omega) hn hX he
  apply three_large_core hd hn hX he.1
  intro h8
  have hodd : Values.OddSquare d := ⟨1,by decide,by omega⟩
  have hh := he.2 hodd
  omega

theorem three_large (hd : 8 ≤ d) :
    IsMaxContacts d (2*d+3) (Values.twoDPlusThreeValue d) := by
  refine ⟨lower_three (by omega),?_⟩
  rintro k ⟨X,hn,hX,rfl⟩
  exact upper_three_large hd hn hX

#print axioms three_large_core
#print axioms upper_three_large
#print axioms three_large

end ContactProofs.PaperA
