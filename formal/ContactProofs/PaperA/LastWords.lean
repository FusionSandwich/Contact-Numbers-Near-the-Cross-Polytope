/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.PaperA.LastProjection
import ContactProofs.PaperA.QuadCode

/-! # Projections of the three surviving outsiders -/

open Classical Finset
noncomputable section
namespace ContactProofs.PaperA

open scoped RealInnerProductSpace
open TripleSign
variable {d : ℕ} {X : Finset (E d)} {F : FinalStage X} {x y : E d}
namespace LastAxes
variable (G : LastAxes F)

def signs (x : E d) := G.frame.word F.c x

theorem dot (x y : E d) :
    ⟪G.proj x,G.proj y⟫ =
    F.axisVal x G.frame.i * F.axisVal y G.frame.i +
    F.axisVal x G.frame.j * F.axisVal y G.frame.j +
    F.axisVal x G.frame.k * F.axisVal y G.frame.k := by
  have he := G.orth x y
  rw [rem,inner_sub_left,sub_eq_zero] at he
  rw [← he]
  simp only [proj,inner_add_right,real_inner_smul_right,FinalStage.axisVal]
  ring

theorem bound (hx : x ∈ F.O) : ‖G.proj x‖^2 ≤ 3 := by
  rw [← real_inner_self_eq_norm_sq,G.dot,← sq,← sq,← sq]
  linarith only [FinalStage.axis_sq hx G.frame.a,FinalStage.axis_sq hx G.frame.b,
    FinalStage.axis_sq hx G.frame.f]

theorem coords (hx : x ∈ F.Remainder) :
    value (G.signs x).1 = F.axisVal x G.frame.i ∧
    value (G.signs x).2.1 = F.axisVal x G.frame.j ∧
    value (G.signs x).2.2 = F.axisVal x G.frame.k :=
  ⟨FinalStage.rem_sign hx G.frame.a,FinalStage.rem_sign hx G.frame.b,
    FinalStage.rem_sign hx G.frame.f⟩

theorem sign_dot (hx : x ∈ F.Remainder) (hy : y ∈ F.Remainder) :
    ⟪G.proj x,G.proj y⟫ = 3 - 2*(flips (G.signs x) (G.signs y) : ℝ) := by
  obtain ⟨a,b,c⟩ := G.coords hx
  obtain ⟨e,f,g⟩ := G.coords hy
  rw [G.dot,← a,← b,← c,← e,← f,← g,sign_inner]

theorem norm_proj (hx : x ∈ F.Remainder) : ‖G.proj x‖^2 = 3 := by
  rw [← real_inner_self_eq_norm_sq,G.sign_dot hx hx]
  simp [flips]

theorem norm_ray (hx : x ∈ F.O) :
    ‖ray F.c x‖^2 = ‖G.rem x‖^2 + ‖G.proj x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,G.split_inner hx hx,real_inner_self_eq_norm_sq]

include G in
theorem norm_same (hx : x ∈ F.Remainder) (hy : y ∈ F.Remainder) :
    ‖ray F.c x‖^2 = ‖ray F.c y‖^2 := by
  rw [G.norm_ray (F.rem_sub hx),G.norm_ray (F.rem_sub hy),G.norm_proj hx,G.norm_proj hy,
    G.common (F.rem_sub hx) (F.rem_sub hy)]

theorem dist_proj (hx : x ∈ F.Remainder) (hy : y ∈ F.Remainder) :
    ‖ray F.c x - ray F.c y‖^2 = 4*(flips (G.signs x) (G.signs y) : ℝ) := by
  have hu := F.rem_sub hx
  have hv := F.rem_sub hy
  rw [norm_sub_sq_real,G.norm_same hx hy,G.norm_ray hv,G.norm_proj hy,
    G.split_inner hu hv,G.common hu hv,G.sign_dot hx hy]
  ring

theorem uniform {a : E d} (ha : a ∈ F.Remainder)
    (hx : x ∈ F.Remainder) (hy : y ∈ F.Remainder) (hne : x ≠ y) :
    4*(flips (G.signs x) (G.signs y) : ℝ)*excess F.c a ^ 2 = 2 := by
  have hu := F.pos (F.rem_sub hx)
  have hv := F.pos (F.rem_sub hy)
  rw [← same_excess hu (F.pos (F.rem_sub ha)) (G.norm_same hx ha)]
  exact (repeated_signs hu hv (G.norm_same hx hy)
    (F.rem_touch _ hx _ hy hne) (G.dist_proj hx hy)).1

end LastAxes
#print axioms LastAxes.uniform
#print axioms LastAxes.bound

end ContactProofs.PaperA
