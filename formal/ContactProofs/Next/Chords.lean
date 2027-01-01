/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Reflection

/-! # Eleven §3, the four chords

Both outside points have the same missed anchor in the seven-vertex
core reduction. For each possible chord we retain the reflection formula
as a function of the test point, so no trigonometric functions are needed. -/

namespace ContactProofs.Next
noncomputable section

variable {a b r u v w t x y : E 4}

/-- Three unit anchors and a path of unit contacts in their common link. -/
structure Chain (a b r u v w t : E 4) : Prop where
  ab : sqd a b = 1
  ra : sqd r a = 1
  rb : sqd r b = 1
  ua : sqd u a = 1
  ub : sqd u b = 1
  ur : sqd u r = 1
  va : sqd v a = 1
  vb : sqd v b = 1
  vr : sqd v r = 1
  wa : sqd w a = 1
  wb : sqd w b = 1
  wr : sqd w r = 1
  ta : sqd t a = 1
  tb : sqd t b = 1
  tr : sqd t r = 1
  uv : sqd u v = 1
  vw : sqd v w = 1
  wt : sqd w t = 1
  uw : u ≠ w
  vt : v ≠ t
  ut : u ≠ t

theorem ne_of_unit {p q : E 4} (h : sqd p q = 1) : p ≠ q := by
  rintro rfl
  simp at h

theorem unit_symm {p q : E 4} (h : sqd p q = 1) : sqd q p = 1 :=
  (sqd_comm _ _).trans h

theorem Chain.distances (h : Chain a b r u v w t) :
    sqd u w = 5/2 ∧ sqd v t = 5/2 ∧ sqd u t = 9/4 := by
  have e := reflection h.ab (unit_symm h.ra) (unit_symm h.va) (unit_symm h.rb)
    (unit_symm h.vb) (ne_of_unit (unit_symm h.vr)) h.ua h.ub h.ur h.uv
    h.wa h.wb h.wr (unit_symm h.vw) h.uw
  have e' := reflection h.ab (unit_symm h.ra) (unit_symm h.wa) (unit_symm h.rb)
    (unit_symm h.wb) (ne_of_unit (unit_symm h.wr)) h.va h.vb h.vr h.vw
    h.ta h.tb h.tr (unit_symm h.wt) h.vt
  have f := e u
  have g := e' v
  have k := e t
  rw [unit_symm h.vr,sqd_self,h.ua,h.ub,h.ur,h.uv] at f
  rw [unit_symm h.wr,sqd_self,h.va,h.vb,h.vr,h.vw] at g
  rw [unit_symm h.vr,unit_symm h.wt,h.ta,h.tb,h.tr,sqd_comm t v,sqd_comm t u] at k
  exact ⟨by linarith,by linarith,by linarith⟩

/-- The six unordered pairs, including the two excluded diagonals. -/
def Chord (u v w t x : E 4) : Prop :=
  (sqd x u = 1 ∧ sqd x v = 1) ∨ (sqd x v = 1 ∧ sqd x w = 1) ∨
  (sqd x w = 1 ∧ sqd x t = 1) ∨ (sqd x u = 1 ∧ sqd x t = 1) ∨
  (sqd x u = 1 ∧ sqd x w = 1) ∨ (sqd x v = 1 ∧ sqd x t = 1)

def Test (a b r p q x : E 4) : Prop :=
  ∀ z, (3 - sqd p q) * (sqd z r + sqd z x) =
    (2 - sqd p q) * (1 + sqd z a + sqd z b) + sqd z p + sqd z q

def FourTests (a b r u v w t x : E 4) : Prop :=
  Test a b r u v x ∨ Test a b r v w x ∨ Test a b r w t x ∨ Test a b r u t x

theorem Chain.tests (h : Chain a b r u v w t) (ha : sqd x a = 1) (hb : sqd x b = 1)
    (hr : 1 < sqd x r) (hc : Chord u v w t x) : FourTests a b r u v w t x := by
  have hn : r ≠ x := by rintro rfl; norm_num at hr
  have e (p q : E 4) (pa : sqd p a = 1) (pb : sqd p b = 1) (pr : sqd p r = 1)
      (qa : sqd q a = 1) (qb : sqd q b = 1) (qr : sqd q r = 1)
      (pq : p ≠ q) (hit : sqd x p = 1 ∧ sqd x q = 1) : Test a b r p q x :=
    reflection h.ab (unit_symm pa) (unit_symm qa) (unit_symm pb) (unit_symm qb)
      pq h.ra h.rb (unit_symm pr) (unit_symm qr) ha hb hit.1 hit.2 hn
  rcases hc with hc | hc | hc | hc | hc | hc
  · exact .inl (e u v h.ua h.ub h.ur h.va h.vb h.vr (ne_of_unit h.uv) hc)
  · exact .inr (.inl (e v w h.va h.vb h.vr h.wa h.wb h.wr (ne_of_unit h.vw) hc))
  · exact .inr (.inr (.inl (e w t h.wa h.wb h.wr h.ta h.tb h.tr (ne_of_unit h.wt) hc)))
  · exact .inr (.inr (.inr (e u t h.ua h.ub h.ur h.ta h.tb h.tr h.ut hc)))
  · have k := e u w h.ua h.ub h.ur h.wa h.wb h.wr h.uw hc x
    rw [h.distances.1,sqd_self,ha,hb,hc.1,hc.2] at k
    linarith
  · have k := e v t h.va h.vb h.vr h.ta h.tb h.tr h.vt hc x
    rw [h.distances.2.1,sqd_self,ha,hb,hc.1,hc.2] at k
    linarith

/-- The four distance rows. The first entry records the squared distance
to the missed anchor. -/
def Profile (r u v w t x : E 4) : Prop :=
  (sqd x r = 5/2 ∧ sqd x u = 1 ∧ sqd x v = 1 ∧ sqd x w = 9/4 ∧ sqd x t = 23/8) ∨
  (sqd x r = 5/2 ∧ sqd x u = 9/4 ∧ sqd x v = 1 ∧ sqd x w = 1 ∧ sqd x t = 9/4) ∨
  (sqd x r = 5/2 ∧ sqd x u = 23/8 ∧ sqd x v = 9/4 ∧ sqd x w = 1 ∧ sqd x t = 1) ∨
  (sqd x r = 5/3 ∧ sqd x u = 1 ∧ sqd x v = 8/3 ∧ sqd x w = 8/3 ∧ sqd x t = 1)

set_option maxHeartbeats 800000 in
theorem Chain.profile (h : Chain a b r u v w t)
    (hx : FourTests a b r u v w t x) : Profile r u v w t x := by
  obtain ⟨duw,dvt,dut⟩ := h.distances
  unfold Profile
  rcases hx with e | e | e | e
  · left
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      first | rw [sqd_comm x r]; have g := e r
            | rw [sqd_comm x u]; have g := e u
            | rw [sqd_comm x v]; have g := e v
            | rw [sqd_comm x w]; have g := e w
            | rw [sqd_comm x t]; have g := e t
      simp only [h.ua,h.ub,h.ur,h.va,h.vb,h.vr,h.wa,h.wb,h.wr,h.ta,h.tb,h.tr,
        h.ra,h.rb,sqd_self,sqd_comm t u,sqd_comm t v,sqd_comm w v,
        sqd_comm w u,sqd_comm v u,sqd_comm r u,sqd_comm r v,
        duw,dvt,dut,h.uv,h.vw] at g
      linarith only [g]
  · right; left
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      first | rw [sqd_comm x r]; have g := e r
            | rw [sqd_comm x u]; have g := e u
            | rw [sqd_comm x v]; have g := e v
            | rw [sqd_comm x w]; have g := e w
            | rw [sqd_comm x t]; have g := e t
      simp only [h.ua,h.ub,h.ur,h.va,h.vb,h.vr,h.wa,h.wb,h.wr,h.ta,h.tb,h.tr,
        h.ra,h.rb,sqd_self,sqd_comm t v,sqd_comm t w,sqd_comm w v,
        sqd_comm r v,sqd_comm r w,
        duw,dvt,h.uv,h.vw,h.wt] at g
      linarith only [g]
  · right; right; left
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      first | rw [sqd_comm x r]; have g := e r
            | rw [sqd_comm x u]; have g := e u
            | rw [sqd_comm x v]; have g := e v
            | rw [sqd_comm x w]; have g := e w
            | rw [sqd_comm x t]; have g := e t
      simp only [h.ua,h.ub,h.ur,h.va,h.vb,h.vr,h.wa,h.wb,h.wr,h.ta,h.tb,h.tr,
        h.ra,h.rb,sqd_self,sqd_comm t w,
        sqd_comm r w,sqd_comm r t,
        duw,dvt,dut,h.vw,h.wt] at g
      linarith only [g]
  · right; right; right
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      first | rw [sqd_comm x r]; have g := e r
            | rw [sqd_comm x u]; have g := e u
            | rw [sqd_comm x v]; have g := e v
            | rw [sqd_comm x w]; have g := e w
            | rw [sqd_comm x t]; have g := e t
      simp only [h.ua,h.ub,h.ur,h.va,h.vb,h.vr,h.wa,h.wb,h.wr,h.ta,h.tb,h.tr,
        h.ra,h.rb,sqd_self,sqd_comm t u,
        sqd_comm w u,sqd_comm v u,sqd_comm r u,sqd_comm r t,
        duw,dvt,dut,h.uv,h.wt] at g
      linarith only [g]

set_option maxHeartbeats 600000 in
/-- Eleven §3, the two outside points cannot touch. -/
theorem Chain.no_contact (h : Chain a b r u v w t)
    (hx : FourTests a b r u v w t x) (hy : FourTests a b r u v w t y)
    (ha : sqd y a = 1) (hb : sqd y b = 1) (he : sqd y x = 1) : False := by
  have hp := h.profile hy
  have hd := h.distances.2.2
  rcases hx with k | k | k | k <;>
    have g := k y <;>
    rcases hp with ⟨hr,hu,hv,hw,ht⟩ | ⟨hr,hu,hv,hw,ht⟩ |
      ⟨hr,hu,hv,hw,ht⟩ | ⟨hr,hu,hv,hw,ht⟩ <;>
    norm_num [ha,hb,he,h.uv,h.vw,h.wt,hd,hr,hu,hv,hw,ht] at g

#print axioms Chain.no_contact
end
end ContactProofs.Next
