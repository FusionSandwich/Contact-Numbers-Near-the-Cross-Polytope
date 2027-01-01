/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Path
import ContactProofs.Next.Peeling
import ContactProofs.Next.Core
import ContactProofs.Next.Density

/-! # Eleven §3, the nine-point strengthening inside a counterexample -/

open Classical Finset
noncomputable section
namespace ContactProofs.Next
open PaperA

variable {X S T W U : Points} {x y r : E 4}

theorem Bad.persists_nine (b : Bad X) (h : S ⊆ X) (hn : S.card = 9)
    (hk : noncontacts S ≤ 9) : Persists S := by
  intro T ht hsize
  by_contra hx
  have hh : ∀ C ∈ components (N T), ¬ Supercritical (N T) C :=
    fun C hC hs => hx ⟨_,C,hC,hs,rfl⟩
  obtain ⟨c,hc⟩ := extract_center (Values.sep_sub b.sep h) ht (by omega) hh
  exact (b.no_seven_nine h hn hk c).not_ge (hsize.trans (card_le_card hc))

/-- The three isolated anchors prevent any other point from touching
all three. Their affine independence follows from the heavy component. -/
theorem misses_third (hs : Separated S) (ht : T ⊆ S) (hn : T.card = 7)
    (hw : HeavyPart T W) (hc : W.card = 4) (hx : x ∈ S) (hxt : x ∉ T)
    (hr : r ∈ T \ W) (hall : ∀ z ∈ T \ W, z ≠ r → dist x z = 1) :
    1 < dist x r := by
  have hT := Values.sep_sub hs ht
  have hd := hs hx (ht (mem_sdiff.mp hr).1) (fun he => hxt (he ▸ (mem_sdiff.mp hr).1))
  rcases hd.eq_or_lt with hd | hd
  · have hi := hw.independent hT (show T \ W ⊆ T from sdiff_subset) (x := x)
      (fun _ hz hm => ((mem_sdiff.mp hz).2 hm).elim)
    have hW : insert x W ⊆ S := insert_subset hx (hw.subset.trans ht)
    have hh := common_plane (by decide)
      (Values.sep_sub hT (show T \ W ⊆ T from sdiff_subset)) hi
      (by rw [card_sdiff_of_subset hw.subset,hn,hc])
      (Values.sep_sub hs hW) (by
        intro y hy z hz
        rcases mem_insert.mp hy with rfl | hy
        · by_cases he : z = r
          · rw [he]; exact hd.symm
          · exact hall z hz he
        · exact hw.touches hT hy hz)
    rw [card_insert_of_notMem (fun h => hxt (hw.subset h)),hc] at hh
    omega
  · exact hd

theorem outside_core (hs : Separated S) (h : U ⊆ S) (he : noncontacts U = noncontacts S)
    (hx : x ∈ S) (hd : (neighbors S x).card = 3) : x ∈ U := by
  by_contra hn
  have := outside_degree_zero hs h he hx hn
  omega

set_option maxHeartbeats 800000 in
/-- Eleven §3. In the tight nine-point budget, the two deletions are
inside the seven-point core. Thus both have the same missed anchor. -/
theorem Bad.nine (b : Bad X) : NineBound X := by
  intro S h hn
  by_contra! hn'
  have hs := Values.sep_sub b.sep h
  have hp := b.persists_nine h hn (by omega)
  obtain ⟨U,hU,hu,huk,hsk,hd⟩ := nine_core hs hn hp (by omega)
  obtain ⟨x,hx,y,hy,hne,hxy,dx,dy,htn,htk⟩ :=
    peel_two hs hn (b.robust h hn.ge) hd
  let T := (S.erase x).erase y
  have ht : T ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hT := Values.sep_sub hs ht
  change T.card = 7 at htn
  change noncontacts S = noncontacts T + 6 at htk
  have hk : noncontacts T ≤ 3 := by omega
  obtain ⟨W,hW⟩ := hp T ht (by omega)
  obtain ⟨hc,hk'⟩ := heavy_four hT htn hk hW
  have hw := hW.subset.trans ht
  have hwu := hW.mono hU hs hw
  have he := huk.trans hsk.symm
  have hxu := outside_core hs hU.subset he hx dx
  have hyu := outside_core hs hU.subset he hy dy
  have hxt : x ∉ T := fun hz => notMem_erase x S (mem_of_mem_erase hz)
  have hyt : y ∉ T := notMem_erase y (S.erase x)
  have hA : S \ U ⊆ T \ W := by
    intro z hz
    obtain ⟨hz,hm⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e => hm (e ▸ hyu),
      mem_erase.mpr ⟨fun e => hm (e ▸ hxu),hz⟩⟩,fun hh => hm (hwu hh)⟩
  have ha2 : (S \ U).card = 2 := by rw [card_sdiff_of_subset hU.subset,hn,hu]
  have ha3 : (T \ W).card = 3 := by rw [card_sdiff_of_subset hW.subset,htn,hc]
  obtain ⟨a,d,had,ead⟩ := card_eq_two.mp ha2
  have ha : a ∈ S \ U := by rw [ead]; simp
  have hd' : d ∈ S \ U := by rw [ead]; simp
  obtain ⟨r,her⟩ := card_eq_one.mp (show ((T \ W) \ (S \ U)).card = 1 by
    rw [card_sdiff_of_subset hA,ha3,ha2])
  have hrr : r ∈ (T \ W) \ (S \ U) := by rw [her]; simp
  obtain ⟨hr,hr'⟩ := mem_sdiff.mp hrr
  have hrt := (mem_sdiff.mp hr).1
  have hrw := (mem_sdiff.mp hr).2
  have iso (z : E 4) (hz : z ∈ S \ U) (p : E 4) (hp : p ∈ U) : dist p z = 1 := by
    rw [dist_comm]
    exact outside_touches hs hU.subset he (mem_sdiff.mp hz).1 (mem_sdiff.mp hz).2
      (hU.subset hp) (fun eq => (mem_sdiff.mp hz).2 (eq ▸ hp))
  have hru : r ∈ U := Classical.byContradiction fun no => hr' (mem_sdiff.mpr ⟨ht hrt,no⟩)
  have all (p : E 4) (hp : p ∈ U) (z : E 4) (hz : z ∈ T \ W) (hne : z ≠ r) :
      dist p z = 1 := by
    refine iso z ?_ p hp
    by_contra hm
    have hh : z ∈ (T \ W) \ (S \ U) := mem_sdiff.mpr ⟨hz,hm⟩
    rw [her,mem_singleton] at hh
    exact hne hh
  have mx := misses_third hs ht htn hW hc hx hxt hr (all x hxu)
  have my := misses_third hs ht htn hW hc hy hyt hr (all y hyu)
  obtain ⟨u,v,w,t,ew,uv,vw,wt,uw,vt,ut⟩ := path_order hT htn hk hW
  have hlink (p : E 4) (hp : p ∈ W) :
      sqd p a = 1 ∧ sqd p d = 1 ∧ sqd p r = 1 :=
    ⟨sqd_unit (iso _ ha _ (hwu hp)),sqd_unit (iso _ hd' _ (hwu hp)),
      sqd_unit (hW.touches hT hp hr)⟩
  obtain ⟨ua,ud,ur⟩ := hlink u (by rw [ew]; simp)
  obtain ⟨va,vd,vr⟩ := hlink v (by rw [ew]; simp)
  obtain ⟨wa,wd,wr⟩ := hlink w (by rw [ew]; simp)
  obtain ⟨ta,td,tr⟩ := hlink t (by rw [ew]; simp)
  have hab := outside_touches hs hU.subset he (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2
    (mem_sdiff.mp hd').1 had
  have ch : Chain a d r u v w t :=
    ⟨sqd_unit hab,sqd_unit (iso _ ha _ hru),sqd_unit (iso _ hd' _ hru),
      ua,ud,ur,va,vd,vr,wa,wd,wr,ta,td,tr,uv,vw,wt,uw,vt,ut⟩
  have cx := gets_chord hs hx (hd x hx) hw (fun e => hxt (hW.subset e)) hc ew
    (ht hrt) hrw mx
  have cy := gets_chord hs hy (hd y hy) hw (fun e => hyt (hW.subset e)) hc ew
    (ht hrt) hrw my
  have ya := sqd_unit (iso _ ha _ hyu)
  have yd := sqd_unit (iso _ hd' _ hyu)
  exact ch.no_contact
    (ch.tests (sqd_unit (iso _ ha _ hxu)) (sqd_unit (iso _ hd' _ hxu)) (square_long mx) cx)
    (ch.tests ya yd (square_long my) cy) ya yd (unit_symm (sqd_unit hxy))

#print axioms Bad.nine
end ContactProofs.Next
