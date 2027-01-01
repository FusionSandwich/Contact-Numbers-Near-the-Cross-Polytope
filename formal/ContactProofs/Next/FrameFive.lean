/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.CriticalTest

/-! # NEXT §3. A frame with three orthogonal axes and a two by two block -/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace ContactProofs.Next.Five

abbrev Site := E 5

/-- Off the diagonal this is the weight of NEXT in physical coordinates.
The diagonal value is minus one. -/
def W (x y : Site) := dist x y ^ 2 - 1

@[simp] theorem diag (x : Site) : W x x = -1 := by simp [W]
theorem flip (x y : Site) : W x y = W y x := by rw [W,W,dist_comm]

private def dot (x y : Site) := 2 * ⟪x,y⟫
private theorem swap (x y : Site) : dot x y = dot y x := by rw [dot,dot,real_inner_comm]

private theorem six (a b c d e x : Site) :
    ∃ A B C D F X : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0 ∨ D ≠ 0 ∨ F ≠ 0 ∨ X ≠ 0) ∧
      ∀ y, A * dot a y + B * dot b y + C * dot c y +
        D * dot d y + F * dot e y + X * dot x y = 0 := by
  let v : Fin 6 → Site := ![a,b,c,d,e,x]
  have hn : ¬ LinearIndependent ℝ v := by
    intro hi
    have ht := hi.fintype_card_le_finrank
    rw [Fintype.card_fin,show Module.finrank ℝ Site = 5 from finrank_euclideanSpace_fin] at ht
    omega
  rw [Fintype.linearIndependent_iff] at hn
  push Not at hn
  obtain ⟨f,hf,i,hi⟩ := hn
  refine ⟨f 0,f 1,f 2,f 3,f 4,f 5,?_,?_⟩
  · by_contra! he
    obtain ⟨h0,h1,h2,h3,h4,h5⟩ := he
    fin_cases i <;> exact hi (by assumption)
  · intro y
    have h := congrArg (fun z : Site => ⟪z,y⟫) hf
    simp only [sum_inner,real_inner_smul_left,inner_zero_left] at h
    simp [Fin.sum_univ_succ,v] at h
    unfold dot
    linarith only [h]

set_option maxHeartbeats 800000 in
private theorem block (a b c d e x y : Site) (w : ℝ)
    (aa : dot a a = 1) (bb : dot b b = 1) (cc : dot c c = 1)
    (dd : dot d d = 1) (ee : dot e e = 1)
    (ab : dot a b = 0) (ac : dot a c = 0) (ad : dot a d = 0) (ae : dot a e = 0)
    (bc : dot b c = 0) (bd : dot b d = 0) (be : dot b e = 0)
    (cd : dot c d = 0) (ce : dot c e = 0) (de : dot d e = -w)
    (hw : 1 - w ^ 2 ≠ 0) :
    (1-w^2) * (dot x y - dot x a * dot y a - dot x b * dot y b - dot x c * dot y c) =
      (dot x d + w * dot x e) * dot y d + (dot x e + w * dot x d) * dot y e := by
  obtain ⟨A,B,C,D,F,X,hn,hr⟩ := six a b c d e x
  have ha := hr a
  have hb := hr b
  have hc := hr c
  have hd := hr d
  have he := hr e
  rw [aa, swap b a,ab,swap c a,ac,swap d a,ad,swap e a,ae] at ha
  rw [ab,bb,swap c b,bc,swap d b,bd,swap e b,be] at hb
  rw [ac,bc,cc,swap d c,cd,swap e c,ce] at hc
  rw [ad,bd,cd,dd,swap e d,de] at hd
  rw [ae,be,ce,de,ee] at he
  have hx : X ≠ 0 := by
    intro hz
    rw [hz] at ha hb hc hd he
    have hD : D = 0 := by
      apply mul_left_cancel₀ hw
      linear_combination hd + w * he
    have hF : F = 0 := by rw [hD] at he; linarith only [he]
    rcases hn with hn|hn|hn|hn|hn|hn <;> apply hn <;> linarith only [ha,hb,hc,hD,hF,hz]
  have hy := hr y
  rw [swap a y,swap b y,swap c y,swap d y,swap e y] at hy
  apply mul_left_cancel₀ hx
  linear_combination (1-w^2) * hy -
    ((1-w^2)*dot y a)*ha - ((1-w^2)*dot y b)*hb - ((1-w^2)*dot y c)*hc -
    (dot y d + w * dot y e)*hd - (dot y e + w * dot y d)*he

def S (a m x : Site) := W x a + W x m
def C (a m x i : Site) := S a m x - 2 * W x i

/-- All sites in the frame touch both ends of one diameter except
for its positive end. Only the last angle is left unspecified. -/
structure Frame (a m b c d e : Site) : Prop where
  am : W a m = 1
  ba : W b a = 0
  bm : W b m = 0
  ca : W c a = 0
  cm : W c m = 0
  da : W d a = 0
  dm : W d m = 0
  ea : W e a = 0
  em : W e m = 0
  bc : W b c = 0
  bd : W b d = 0
  be : W b e = 0
  cd : W c d = 0
  ce : W c e = 0

variable {a m b c d e : Site}

theorem centred (am : W a m = 1) (x : Site) :
    S a m x = 2 * dist x ((1/2 : ℝ) • (a+m)) ^ 2 - 1 := by
  unfold S W
  unfold W at am
  linarith only [am,mid_identity a m x]

theorem Frame.diameter (h : Frame a m b c d e) (he : W d e = 1) (x : Site) :
    S a m x = W x d + W x e := by
  let o := (1/2 : ℝ) • (a+m)
  have hd : dist d o ^ 2 = 1/2 := by
    have r := centred h.am d
    rw [S,h.da,h.dm] at r
    unfold o
    linarith
  have he' : dist e o ^ 2 = 1/2 := by
    have r := centred h.am e
    rw [S,h.ea,h.em] at r
    unfold o
    linarith
  have ho := (diameter_bound hd he').2 (show dist d e ^ 2 = 2 by unfold W at he; linarith)
  change S a m x = S d e x
  rw [centred h.am,centred he,← ho]

private theorem measure (am : W a m = 1) (x y : Site) :
    4 * dot (x - (1/2 : ℝ) • (a+m)) (y - (1/2 : ℝ) • (a+m)) =
      2 * (S a m x + S a m y) - 4 * W x y := by
  rw [centred am,centred am,W]
  let o := (1/2 : ℝ) • (a+m)
  have he := Values.dist_formula (x-o) (y-o)
  rw [dist_sub_right,← dist_eq_norm,← dist_eq_norm] at he
  unfold dot
  dsimp [o] at he
  linarith only [he]

set_option maxHeartbeats 1000000 in
/-- The inverse Gram identity with its denominator cleared. -/
theorem Frame.gram (h : Frame a m b c d e) (hw : 1 - W d e ^ 2 ≠ 0) (x y : Site) :
    (1-W d e^2) * (2 * (S a m x + S a m y) - 4 * W x y -
      C a m x a * C a m y a - C a m x b * C a m y b - C a m x c * C a m y c) =
      (C a m x d + W d e * C a m x e) * C a m y d +
      (C a m x e + W d e * C a m x d) * C a m y e := by
  let v (z : Site) := z - (1/2 : ℝ) • (a+m)
  have sa : S a m a = 0 := by simp [S,h.am]
  have sb : S a m b = 0 := by simp [S,h.ba,h.bm]
  have sc : S a m c = 0 := by simp [S,h.ca,h.cm]
  have sd : S a m d = 0 := by simp [S,h.da,h.dm]
  have se : S a m e = 0 := by simp [S,h.ea,h.em]
  have g (i j : Site) (hi : S a m i = 0) (hj : S a m j = 0) : dot (v i) (v j) = -W i j := by
    unfold v
    linarith only [measure h.am i j,hi,hj]
  have r := block (v a) (v b) (v c) (v d) (v e) (v x) (v y) (W d e)
    (by rw [g _ _ sa sa,diag,neg_neg]) (by rw [g _ _ sb sb,diag,neg_neg])
    (by rw [g _ _ sc sc,diag,neg_neg]) (by rw [g _ _ sd sd,diag,neg_neg])
    (by rw [g _ _ se se,diag,neg_neg])
    (by rw [g _ _ sa sb,flip a b,h.ba,neg_zero]) (by rw [g _ _ sa sc,flip a c,h.ca,neg_zero])
    (by rw [g _ _ sa sd,flip a d,h.da,neg_zero]) (by rw [g _ _ sa se,flip a e,h.ea,neg_zero])
    (by rw [g _ _ sb sc,h.bc,neg_zero]) (by rw [g _ _ sb sd,h.bd,neg_zero])
    (by rw [g _ _ sb se,h.be,neg_zero]) (by rw [g _ _ sc sd,h.cd,neg_zero])
    (by rw [g _ _ sc se,h.ce,neg_zero]) (g _ _ sd se) hw
  have coord (z i : Site) (hi : S a m i = 0) : C a m z i = 2 * dot (v z) (v i) := by
    unfold C v
    linarith only [measure h.am z i,hi]
  rw [← measure h.am x y]
  simp only [coord _ _ sa,coord _ _ sb,coord _ _ sc,coord _ _ sd,coord _ _ se]
  dsimp [v] at r
  dsimp [v]
  linear_combination 4 * r

#print axioms Frame.gram
end ContactProofs.Next.Five
