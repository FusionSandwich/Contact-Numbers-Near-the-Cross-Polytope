/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Next.Tests

/-! # L11. Finite inputs and the residue masks

Row i has bit j set for a noncontact. A two-bit mask in units specifies
a compulsory weight. In a match the permutation goes from the displayed
labels to the labels of the candidate.
-/

open Finset
namespace ContactProofs.Next

structure Residue (n : ℕ) where
  row : Fin n → ℕ
  units : List ℕ

variable {n : ℕ}

def Residue.Matches (r : Residue n) (g : Colours n) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, ((r.row i).testBit j.val = true ↔ g (σ i) (σ j) ≠ 0) ∧
    (2^i.val + 2^j.val ∈ r.units → i ≠ j → g (σ i) (σ j) = 2)

/-- The extra function is a lower bound for every proper induced subgraph.
The bipyramid and near-clique bounds are included at all smaller sizes. -/
def Budget (d : ℕ) (b : ℕ → ℕ) (g : Colours n) : Prop :=
  ∀ V : Vertices n, V.card < n →
    b V.card ≤ edges g V ∧
    (V.card = d+2 → 1 ≤ edges g V) ∧
    (d+3 ≤ V.card → V.card - d ≤ edges g V)

def Search (d n k : ℕ) (b : ℕ → ℕ) (L : List (Residue n)) : Prop :=
  ∀ g : Colours n, edges g univ ≤ k → Budget d b g → Passes d ⟨univ,g⟩ →
    ∃ r ∈ L, ∃ σ, r.Matches g σ

namespace Input

def r5_12_1 : Residue 12 :=
  ⟨![1056,3136,3200,3328,3584,2049,2,4,8,16,31,62], [132,264,33,528,66]⟩

def r5_12_2 : Residue 12 :=
  ⟨![1056,1088,3200,3328,3584,2049,2050,4,8,16,31,124], [132,264,33,528,66]⟩

def r5_12_3 : Residue 12 :=
  ⟨![1056,1088,1152,3328,3584,2049,2050,2052,8,16,31,248], [132,264,33,528,66]⟩

def r5_12_4 : Residue 12 :=
  ⟨![1056,1088,1152,1280,3584,2049,2050,2052,2056,16,31,496], [132,264,33,528,66]⟩

def r5_12_5 : Residue 12 :=
  ⟨![1056,1088,1152,1280,1536,2049,2050,2052,2056,2064,31,992], [132,264,33,528,66]⟩

def r5_14_1 : Residue 14 :=
  ⟨![14336,8512,5408,16,1544,8324,5250,2656,2566,12688,10324,1409,581,1571], [2049,66,36,4097,258,160,8193,260,192,8194,4100,2176,8224,4160,2304]⟩

def r5_14_2 : Residue 14 :=
  ⟨![14336,8512,5408,1040,520,8324,5250,2656,2566,12688,10316,1409,581,1571], [2049,66,36,4097,258,160,8193,260,192,8194,4100,2176,8224,4160,2304]⟩

def r5_15_1 : Residue 15 :=
  ⟨![28672,7168,4864,19136,4256,19024,9512,9496,18628,9260,17090,8490,23,2753,1321], [8193,1026,260,48,16385,2050,516,144,17408,16640,16416,10240,2304,2080,8704,1536,544,8320,1152,384]⟩

def r5_15_2 : Residue 15 :=
  ⟨![18816,28992,28832,30736,17928,2628,3106,9221,4611,8496,4304,105,1294,654,31], [66,36,2056,16400,8320,4352]⟩

def r5_15_3 : Residue 15 :=
  ⟨![28672,19456,11008,16960,16672,10896,10632,21600,5204,5164,9090,4198,2945,1125,155], [4097,1026,72,48,8193,2050,520,272,9216,8256,8224,6144,2112,2080,4608,1536,544,4352,1280,320]⟩

def r5_15_4 : Residue 15 :=
  ⟨![16384,14592,13440,7232,11296,12816,10760,6660,1538,16864,16668,16602,16558,16502,15873], [16385,258,132,72,48]⟩

def r5_15_5 : Residue 15 :=
  ⟨![3584,18752,9504,16400,28680,18564,9346,4704,4614,24961,20549,12323,11664,6740,1594], [513,66,36,1025,258,160,2049,260,192,2050,1028,640,2080,1088,768]⟩

def r5_15_6 : Residue 15 :=
  ⟨![3584,18752,9504,24592,20488,18564,9346,4704,4614,24961,20549,12323,11664,6732,1594], [513,66,36,1025,258,160,2049,260,192,2050,1028,640,2080,1088,768]⟩

def r4_12_1 : Residue 12 :=
  ⟨![3616,2448,3336,2692,1602,321,176,1098,550,281,149,15], []⟩

def r4_12_2 : Residue 12 :=
  ⟨![3360,2704,3592,2436,1346,705,48,1066,537,294,149,15], []⟩

def r4_12_3 : Residue 12 :=
  ⟨![1920,2880,2720,16,3080,1348,1186,2117,2083,1031,625,406], []⟩

def r4_12_4 : Residue 12 :=
  ⟨![1920,2880,2720,2064,1032,1348,1186,2117,2083,1031,625,398], []⟩

def r4_14_1 : Residue 14 :=
  ⟨![10048,15368,10640,12930,14372,1744,6305,1132,5637,2345,8611,598,346,1055], [192,768,2052,4104,10,4098,257,513]⟩

def r4_14_2 : Residue 14 :=
  ⟨![13696,14912,15376,9008,8396,7304,13074,2609,3145,1226,805,422,103,95], [257,514,20]⟩

def r4_14_3 : Residue 14 :=
  ⟨![15360,11136,9824,848,8872,6420,14476,5202,13354,4126,2437,1123,993,343], []⟩

def b5_14 (m : ℕ) := if m = 13 then 21 else 0
def b5_15 (m : ℕ) := if m = 14 then 27 else if m = 12 then 16 else b5_14 m
def b6_16 (m : ℕ) := if m = 15 then 26 else 0

/-- Auxiliary short search to avoid taking the 2d+2 formula as an input. -/
def search_5_12 : Prop := Search 5 12 15 (fun _ => 0)
  [r5_12_1,r5_12_2,r5_12_3,r5_12_4,r5_12_5]

def search_5_14 : Prop := Search 5 14 26 b5_14 [r5_14_1,r5_14_2]

def search_5_15 : Prop := Search 5 15 33 b5_15
  [r5_15_1,r5_15_2,r5_15_3,r5_15_4,r5_15_5,r5_15_6]

def search_6_16 : Prop := Search 6 16 30 b6_16 []

end Input
end ContactProofs.Next
