/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.FourMetric
import ContactProofs.PaperA.PetersenFeatures
import ContactProofs.PaperA.Restriction
import ContactProofs.PaperA.Budget

/-! # Recovery of the Petersen block from four outsiders -/

open Classical Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.PaperA

namespace Petersen

theorem entry_test : ∀ i j : V, (i = j → adjacent i j = false) := by decide +kernel

theorem M_val (i j : V) : M i j = if i = j then 1 else if adjacent i j then -1 else 0 := by
  simp only [M,A,Matrix.sub_apply,Matrix.one_apply,Matrix.of_apply]
  by_cases h : i = j
  · rw [if_pos h,if_pos h,entry_test i j h]; norm_num
  · rw [if_neg h,if_neg h]
    split_ifs <;> norm_num

end Petersen

namespace FourData
variable {d : ℕ} {Z O : Finset (E d)} {c : E d} (H : FourData Z O c)
include H

theorem distance {v : E d} (hv : v ∈ O) (he : (excess c v)⁻¹ = 2) (i : Z) :
    1 - dist v i.val ^ 2 = (⟪ray c v,radial c i⟫ - 1)/2 := by
  have hp := H.pos v hv
  have hx : excess c v = 1/2 := by
    rw [← inv_inv (excess c v),he]; norm_num
  have hi : excess c v * ⟪ray c v,radial c i⟫ = 1 + excess c v - dist v i.val ^ 2 := by
    rw [radial,← real_inner_smul_left,ray_scale hp,real_inner_smul_left,real_inner_smul_right,
      ← mul_assoc,← sq,Real.sq_sqrt (by norm_num)]
    have h := norm_sub_sq_real (v - c) (i.val - c)
    rw [sub_sub_sub_cancel_right,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,
      H.sphere _ i.property] at h
    unfold excess
    linarith
  rw [hx] at hi
  linarith

theorem light_energy {R : Finset (E d)} (hR : R = H.light.image Subtype.val) (u : R → ℝ)
    (hu : u ≠ 0) : 0 < energy (N R) u := by
  have hs : R ⊆ Z := by
    intro x hx
    rw [hR] at hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact i.property
  have he := extend_energy hs u
  have hp := energy_nonneg (H.sphere.psd) (fun i : Z => atPoint u i.val)
  rw [he] at hp
  refine lt_of_le_of_ne hp fun h0 => hu ?_
  have hk := (energy_zero_iff H.sphere.psd).mp (he.trans h0.symm)
  funext x
  by_contra hx
  have hc := critical_of_nonzero_coord (N_nonneg Z H.sep) H.sphere.psd hk
    (i := ⟨x.val,hs x.property⟩) (by
      change atPoint u x.val ≠ 0
      rw [atPoint_val]; exact hx)
  have hxR : ∀ y ∈ R, ∃ i ∈ H.light, i.val = y := by
    rw [hR]; exact fun y hy => mem_image.mp hy
  obtain ⟨i,hi,hix⟩ := hxR x.val x.property
  have : i = ⟨x.val,hs x.property⟩ := Subtype.ext hix
  rw [← this] at hc
  exact (mem_filter.mp hi).2 hc

theorem recovered : ∃ D : Finset (E d), Nonempty (Petersen.Recovered D (H.light.image Subtype.val)) ∧
    D ⊆ Z ∪ O := by
  obtain ⟨x,y,z,w,g1,g2,g3,g4,g5,g6,hO⟩ := card_eq_four.mp H.four
  have hx : x ∈ O := by simp [hO]
  have hy : y ∈ O := by simp [hO]
  have hz : z ∈ O := by simp [hO]
  have hw : w ∈ O := by simp [hO]
  obtain ⟨L,M,R,hc,h1,h2,h3⟩ := H.matchings hO g1 g2 g3 g4 g5 g6
  have hh := H.heights hO g1 g2 g3 g4 g5 g6 hc h1 h2 h3
  let p : Petersen.V → E d := ![L.a,M.a,R.a,x,R.b,M.b,y,L.b,z,w]
  -- products of the radial vectors
  have dd (v) (hv : v ∈ O) (i : Z) := H.distance hv (hh v hv).1 i
  have dneg {P : Finset (E d)} (T : Matched Z O c P) (v : E d) :
      ⟪ray c v,radial c T.b⟫ = -⟪ray c v,radial c T.a⟫ := by rw [T.neg,inner_neg_right]
  have tab {P : Finset (E d)} (T : Matched Z O c P) : dist T.a.val T.b.val ^ 2 = 2 := by
    have h := H.sphere.radial_inner T.a T.b
    rw [T.neg,inner_neg_right,H.sphere.radial_unit] at h
    linarith
  have tt {P Q : Finset (E d)} (T : Matched Z O c P) (S : Matched Z O c Q)
      (hn : ({T.a,T.b} : Finset Z) ≠ {S.a,S.b}) (i j : Z) (hi : i ∈ ({T.a,T.b} : Finset Z))
      (hj : j ∈ ({S.a,S.b} : Finset Z)) : dist i.val j.val = 1 :=
    between_parts H.sep (mem_filter.mp T.mem).1 hi
      fun h => disjoint_left.mp (crit_disjoint T.mem S.mem hn) h hj
  have L1 := tt L M h1 L.a M.a (by simp) (by simp)
  have L2 := tt L M h1 L.a M.b (by simp) (by simp)
  have L3 := tt L M h1 L.b M.a (by simp) (by simp)
  have L4 := tt L M h1 L.b M.b (by simp) (by simp)
  have R1 := tt L R h2 L.a R.a (by simp) (by simp)
  have R2 := tt L R h2 L.a R.b (by simp) (by simp)
  have R3 := tt L R h2 L.b R.a (by simp) (by simp)
  have R4 := tt L R h2 L.b R.b (by simp) (by simp)
  have M1 := tt M R h3 M.a R.a (by simp) (by simp)
  have M2 := tt M R h3 M.a R.b (by simp) (by simp)
  have M3 := tt M R h3 M.b R.a (by simp) (by simp)
  have M4 := tt M R h3 M.b R.b (by simp) (by simp)
  have key {P : Finset (E d)} (T : Matched Z O c P) {v : E d} (hv : v ∈ O) :
      (v ∈ P → dist v T.a.val ^ 2 = 1 ∧ dist v T.b.val ^ 2 = 2) ∧
      (v ∉ P → dist v T.a.val ^ 2 = 2 ∧ dist v T.b.val ^ 2 = 1) := by
    have h1 := dd v hv T.a
    have h2 := dd v hv T.b
    rw [dneg] at h2
    rw [T.sign v hv] at h1 h2
    constructor <;> intro h <;> simp only [h,if_true,if_false] at h1 h2 <;>
      exact ⟨by linarith,by linarith⟩
  have xL := (key L hx).1 (by simp)
  have yL := (key L hy).1 (by simp)
  have zL := (key L hz).2 (by simp [g2.symm,g4.symm])
  have wL := (key L hw).2 (by simp [g3.symm,g5.symm])
  have xM := (key M hx).1 (by simp)
  have yM := (key M hy).2 (by simp [g1.symm,g4])
  have zM := (key M hz).1 (by simp)
  have wM := (key M hw).2 (by simp [g3.symm,g6.symm])
  have xR := (key R hx).1 (by simp)
  have yR := (key R hy).2 (by simp [g1.symm,g5])
  have zR := (key R hz).2 (by simp [g2.symm,g6])
  have wR := (key R hw).1 (by simp)
  have half (i j : Petersen.V) (hij : i ≤ j) : 1 - dist (p i) (p j) ^ 2 = Petersen.M i j := by
    rw [Petersen.M_val]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | (simp [p,Petersen.adjacent,Petersen.incident,Petersen.edge,tab,L1,L2,L3,L4,R1,R2,R3,R4,
          M1,M2,M3,M4,xL,yL,zL,wL,xM,yM,zM,wM,xR,yR,zR,wR,H.touch x hx y hy g1,
          H.touch x hx z hz g2,H.touch x hx w hw g3,H.touch y hy z hz g4,H.touch y hy w hw g5,
          H.touch z hz w hw g6]; done)
      | (rw [dist_comm]
         simp [p,Petersen.adjacent,Petersen.incident,Petersen.edge,tab,L1,L2,L3,L4,R1,R2,R3,R4,
          M1,M2,M3,M4,xL,yL,zL,wL,xM,yM,zM,wM,xR,yR,zR,wR]; done)
      | (rw [dist_comm]
         simp [p,Petersen.adjacent,Petersen.incident,Petersen.edge,tab,L1,L2,L3,L4,R1,R2,R3,R4,
          M1,M2,M3,M4,xL,yL,zL,wL,xM,yM,zM,wM,xR,yR,zR,wR]; norm_num; done)
      | (simp [p,Petersen.adjacent,Petersen.incident,Petersen.edge,tab,L1,L2,L3,L4,R1,R2,R3,R4,
          M1,M2,M3,M4,xL,yL,zL,wL,xM,yM,zM,wM,xR,yR,zR,wR]; norm_num; done)
  have full (i j : Petersen.V) : 1 - dist (p i) (p j) ^ 2 = Petersen.M i j := by
    rcases le_total i j with h|h
    · exact half i j h
    · rw [dist_comm,Petersen.symm]; exact half j i h
  have hinj : Function.Injective p := by
    intro i j hij
    have h := full i j
    rw [hij,dist_self,Petersen.M_val] at h
    by_contra hn
    rw [if_neg hn] at h
    split_ifs at h <;> norm_num at h
  let D := univ.image p
  let f : Petersen.V → D := fun i => ⟨p i,mem_image_of_mem p (mem_univ i)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j h
      exact hinj (congrArg Subtype.val h)
    · rintro ⟨x,hx⟩
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact ⟨i,rfl⟩
  have hp : ∀ i, (∃ k : Z, k ∉ H.light ∧ p i = k.val) ∨ p i ∈ O := by
    have hl {P : Finset (E d)} (T : Matched Z O c P) (k : Z) (hk : k ∈ ({T.a,T.b} : Finset Z)) :
        k ∉ H.light := by
      intro h
      apply (mem_filter.mp h).2
      rw [piece_eq (mem_filter.mp T.mem).1 hk]
      exact T.mem
    intro i
    fin_cases i
    · exact Or.inl ⟨_,hl L L.a (by simp),rfl⟩
    · exact Or.inl ⟨_,hl M M.a (by simp),rfl⟩
    · exact Or.inl ⟨_,hl R R.a (by simp),rfl⟩
    · exact Or.inr hx
    · exact Or.inl ⟨_,hl R R.b (by simp),rfl⟩
    · exact Or.inl ⟨_,hl M M.b (by simp),rfl⟩
    · exact Or.inr hy
    · exact Or.inl ⟨_,hl L L.b (by simp),rfl⟩
    · exact Or.inr hz
    · exact Or.inr hw
  have hsub : H.light.image Subtype.val ⊆ Z := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact i.property
  refine ⟨D,⟨⟨Equiv.ofBijective f hf,full,?_,?_,separated_subset H.sep hsub,
    H.light_energy rfl⟩⟩,?_⟩
  · intro u hu v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
    rcases hp i with ⟨k,hk,he⟩|h
    · rw [he,dist_comm]
      apply between_parts H.sep (piece_mem _ j) (self_mem_piece _ j)
      intro h
      apply hk
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [piece_eq (piece_mem _ j) h]
      exact (mem_filter.mp hj).2
    · exact (hh _ h).2 j hj
  · rw [card_image_of_injective _ Subtype.val_injective]
    have hsum := card_filter_add_card_filter_not (s := (univ : Finset Z))
      (fun i => piece (N Z) i ∈ criticalParts (N Z))
    have hcr : (univ.filter fun i : Z => piece (N Z) i ∈ criticalParts (N Z)).card = 6 := by
      have he : (univ.filter fun i : Z => piece (N Z) i ∈ criticalParts (N Z)) =
          (criticalParts (N Z)).biUnion fun C => C := by
        ext i
        rw [mem_filter,mem_biUnion]
        constructor
        · rintro ⟨_,h⟩
          exact ⟨_,h,self_mem_piece _ _⟩
        · rintro ⟨C,hC,hi⟩
          refine ⟨mem_univ _,?_⟩
          rw [piece_eq (mem_filter.mp hC).1 hi]
          exact hC
      rw [he,card_biUnion (fun A ha B hb hn => crit_disjoint ha hb hn),hc,
        sum_insert (by simp [h1,h2]),sum_pair h3,card_pair L.ne,card_pair M.ne,card_pair R.ne]
      norm_num
    rw [hcr,card_univ,Fintype.card_coe,H.size] at hsum
    change 6 + H.light.card = d+3 at hsum
    omega
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    rcases hp i with ⟨k,_,he⟩|h
    · rw [he]; exact mem_union_left _ k.property
    · exact mem_union_right _ h

end FourData
#print axioms FourData.recovered

end ContactProofs.PaperA
