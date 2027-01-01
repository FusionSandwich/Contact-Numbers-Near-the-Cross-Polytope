/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.ExceptionGraphRaw
import ContactProofs.PaperA.CoreUpper

/-! # The contact graph of any exceptional copy -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

variable {Y : Finset (E 5)}

/-- Labeling the twelve points by the displayed rows in the paper. -/
structure ExceptionGraph (Y : Finset (E 5)) where
  f : Fin 12 → E 5
  onto : ∀ y ∈ Y, ∃ i, f i = y
  deg : ∀ i : Fin 12, degree Y (f i) = if i.val < 10 then 8 else 10
  touch : ∀ i j, dist (f i) (f j) = 1 ↔ rawTouch i j

def exceptionLabel (i : Fin 12) := exceptionPoint i.castSucc

theorem exceptionLabel_injective : Function.Injective exceptionLabel := by
  refine (image_packing (p := exceptionLabel) ?_).1
  intro i j h
  apply exception_sep
  intro he
  exact h (Fin.ext (congrArg (fun k : Fin 13 => k.val) he))

theorem exceptionLabel_degree (i : Fin 12) :
    degree exceptional (exceptionLabel i) = if i.val < 10 then 8 else 10 := by
  change degree (univ.image exceptionLabel) _ = _
  rw [degree_sum,sum_image exceptionLabel_injective.injOn]
  simp only [exceptionLabel,exception_contact]
  exact raw_degrees i

theorem exception_graph (hc : Congruent exceptional Y) : Nonempty (ExceptionGraph Y) := by
  obtain ⟨g,rfl⟩ := hc
  refine ⟨⟨fun i => g (exceptionLabel i),?_,?_,?_⟩⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact ⟨i,rfl⟩
  · intro i
    rw [degree_isometry,exceptionLabel_degree]
  · intro i j
    rw [g.isometry.dist_eq]
    exact exception_contact _ _

theorem ExceptionGraph.degree_cases (G : ExceptionGraph Y) {y : E 5} (hy : y ∈ Y) :
    degree Y y = 8 ∨ degree Y y = 10 := by
  obtain ⟨i,rfl⟩ := G.onto y hy
  rw [G.deg]
  split <;> simp

/-- Among any three points one has degree eight. -/
theorem ExceptionGraph.some_eight (G : ExceptionGraph Y)
    {x y z : E 5} (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    degree Y x = 8 ∨ degree Y y = 8 ∨ degree Y z = 8 := by
  obtain ⟨i,rfl⟩ := G.onto x hx
  obtain ⟨j,rfl⟩ := G.onto y hy
  obtain ⟨k,rfl⟩ := G.onto z hz
  have hi : i ≠ j := fun h => hxy (congrArg G.f h)
  have hj : i ≠ k := fun h => hxz (congrArg G.f h)
  have hk : j ≠ k := fun h => hyz (congrArg G.f h)
  rw [G.deg,G.deg,G.deg]
  split_ifs <;> omega

theorem ExceptionGraph.other_eight (G : ExceptionGraph Y) {x y : E 5}
    (hx : x ∈ Y) (hy : y ∈ Y) (hd : degree Y x = 8) (h : dist x y ≠ 1) :
    degree Y y = 8 := by
  obtain ⟨i,rfl⟩ := G.onto x hx
  obtain ⟨j,rfl⟩ := G.onto y hy
  rw [G.deg] at hd ⊢
  have hi : i.val < 10 := by split at hd <;> omega
  have hj : j.val < 10 := by
    by_contra! he
    exact h ((G.touch i j).mpr (raw_mixed i j hi he))
  rw [if_pos hj]

theorem ExceptionGraph.no_triangle (G : ExceptionGraph Y)
    {x y z : E 5} (hx : x ∈ Y) (hy : y ∈ Y) (hz : z ∈ Y)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (h : dist x y ≠ 1) :
    dist x z = 1 ∨ dist y z = 1 := by
  obtain ⟨i,rfl⟩ := G.onto x hx
  obtain ⟨j,rfl⟩ := G.onto y hy
  obtain ⟨k,rfl⟩ := G.onto z hz
  have h' := mt (G.touch i j).mpr h
  rw [G.touch,G.touch]
  exact raw_triangle i j (fun e => hxy (congrArg G.f e)) h' k
    (fun e => hxz (congrArg G.f e.symm)) (fun e => hyz (congrArg G.f e.symm))

#print axioms exception_graph
#print axioms ExceptionGraph.no_triangle

end ContactProofs.PaperA
