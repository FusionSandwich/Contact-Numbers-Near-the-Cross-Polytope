/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S5_14Data1
import ContactProofs.Enum.S5_14Data2
import ContactProofs.Enum.S5_14Data3
import ContactProofs.Enum.S5_14Data4
import ContactProofs.Enum.S5_14Data5
import ContactProofs.Enum.S5_14Data6
import ContactProofs.Enum.S5_14Data7
import ContactProofs.Enum.S5_14Data8

/-! Graph lists in dimension 5, joined. -/

noncomputable section
namespace ContactProofs.Enum.S5_14

def d5_1_1_1 : List Entry := d5_1_1_1_0
def d6_2_2_1 : List Entry := d6_2_2_1_0
def d6_2_2_2 : List Entry := d6_2_2_2_0
def d7_4_2_2 : List Entry := d7_4_2_2_0
def d8_6_2_2 : List Entry := d8_6_2_2_0
def d6_2_1_1 : List Entry := d6_2_1_1_0
def d6_1_1_1 : List Entry := d6_1_1_1_0
def d7_3_2_1 : List Entry := d7_3_2_1_0
def d7_3_2_2 : List Entry := d7_3_2_2_0
def d7_2_2_1 : List Entry := d7_2_2_1_0
def d7_2_2_2 : List Entry := d7_2_2_2_0
def d8_5_3_2 : List Entry := d8_5_3_2_0
def d8_5_3_3 : List Entry := d8_5_3_3_0
def d9_8_3_2 : List Entry := d9_8_3_2_0
def d9_8_3_3 : List Entry := d9_8_3_3_0
def d10_11_3_3 : List Entry := d10_11_3_3_0 ++ d10_11_3_3_1
def d11_14_3_3 : List Entry := d11_14_3_3_0 ++ d11_14_3_3_1
def d9_8_2_2 : List Entry := d9_8_2_2_0
def d8_5_2_2 : List Entry := d8_5_2_2_0
def d7_3_1_1 : List Entry := d7_3_1_1_0
def d7_1_1_1 : List Entry := d7_1_1_1_0
def d8_4_3_1 : List Entry := d8_4_3_1_0
def d8_4_3_2 : List Entry := d8_4_3_2_0
def d8_4_3_3 : List Entry := d8_4_3_3_0
def d9_7_3_2 : List Entry := d9_7_3_2_0
def d9_7_3_3 : List Entry := d9_7_3_3_0
def d10_10_3_2 : List Entry := d10_10_3_2_0
def d10_10_3_3 : List Entry := d10_10_3_3_0
def d9_7_2_2 : List Entry := d9_7_2_2_0
def d8_4_2_1 : List Entry := d8_4_2_1_0
def d8_4_2_2 : List Entry := d8_4_2_2_0
def d7_2_1_1 : List Entry := d7_2_1_1_0
def d8_3_3_1 : List Entry := d8_3_3_1_0
def d8_3_3_2 : List Entry := d8_3_3_2_0
def d9_6_3_2 : List Entry := d9_6_3_2_0
def d9_6_3_3 : List Entry := d9_6_3_3_0
def d8_3_2_1 : List Entry := d8_3_2_1_0
def d8_3_2_2 : List Entry := d8_3_2_2_0
def d9_5_4_2 : List Entry := d9_5_4_2_0
def d10_9_4_2 : List Entry := d10_9_4_2_0
def d10_9_4_3 : List Entry := d10_9_4_3_0
def d10_9_4_4 : List Entry := d10_9_4_4_0
def d11_13_4_3 : List Entry := d11_13_4_3_0
def d11_13_4_4 : List Entry := d11_13_4_4_0
def d12_17_4_3 : List Entry := d12_17_4_3_0
def d12_17_4_4 : List Entry := d12_17_4_4_0
def d13_21_4_4 : List Entry := d13_21_4_4_0
def d14_25_13_4 : List Entry := d14_25_13_4_0
def d4_1_1_1 : List Entry := d4_1_1_1_0
def d5_2_1_1 : List Entry := d5_2_1_1_0
def d6_3_2_1 : List Entry := d6_3_2_1_0
def d6_3_2_2 : List Entry := d6_3_2_2_0
def d7_5_2_2 : List Entry := d7_5_2_2_0
def d8_7_2_2 : List Entry := d8_7_2_2_0
def d7_3_3_1 : List Entry := d7_3_3_1_0
def d7_3_3_2 : List Entry := d7_3_3_2_0
def d7_3_3_3 : List Entry := d7_3_3_3_0
def d8_6_3_2 : List Entry := d8_6_3_2_0
def d8_6_3_3 : List Entry := d8_6_3_3_0
def d9_9_3_2 : List Entry := d9_9_3_2_0
def d9_9_3_3 : List Entry := d9_9_3_3_0
def d10_12_3_3 : List Entry := d10_12_3_3_0 ++ d10_12_3_3_1 ++ d10_12_3_3_2
def d11_15_3_3 : List Entry := d11_15_3_3_0 ++ d11_15_3_3_1 ++ d11_15_3_3_2 ++ d11_15_3_3_3
def d9_6_4_2 : List Entry := d9_6_4_2_0
def d9_6_4_3 : List Entry := d9_6_4_3_0
def d10_10_4_2 : List Entry := d10_10_4_2_0
def d10_10_4_3 : List Entry := d10_10_4_3_0
def d10_10_4_4 : List Entry := d10_10_4_4_0
def d11_14_4_3 : List Entry := d11_14_4_3_0 ++ d11_14_4_3_1
def d11_14_4_4 : List Entry := d11_14_4_4_0 ++ d11_14_4_4_1
def d12_18_4_3 : List Entry := d12_18_4_3_0 ++ d12_18_4_3_1
def d12_18_4_4 : List Entry := d12_18_4_4_0 ++ d12_18_4_4_1 ++ d12_18_4_4_2 ++ d12_18_4_4_3 ++ d12_18_4_4_4
def d13_22_4_4 : List Entry := d13_22_4_4_0 ++ d13_22_4_4_1 ++ d13_22_4_4_2 ++ d13_22_4_4_3 ++ d13_22_4_4_4
def d11_13_3_3 : List Entry := d11_13_3_3_0
def d10_9_3_2 : List Entry := d10_9_3_2_0
def d10_9_3_3 : List Entry := d10_9_3_3_0
def d9_6_2_2 : List Entry := d9_6_2_2_0
def d9_5_3_2 : List Entry := d9_5_3_2_0
def d8_3_1_1 : List Entry := d8_3_1_1_0
def d9_4_4_1 : List Entry := d9_4_4_1_0
def d10_8_4_2 : List Entry := d10_8_4_2_0
def d10_8_4_3 : List Entry := d10_8_4_3_0
def d10_8_4_4 : List Entry := d10_8_4_4_0
def d11_12_4_3 : List Entry := d11_12_4_3_0
def d11_12_4_4 : List Entry := d11_12_4_4_0
def d10_9_2_2 : List Entry := d10_9_2_2_0
def d10_8_3_2 : List Entry := d10_8_3_2_0
def d10_8_3_3 : List Entry := d10_8_3_3_0
def d9_5_2_2 : List Entry := d9_5_2_2_0
def d9_4_3_1 : List Entry := d9_4_3_1_0
def d10_7_4_2 : List Entry := d10_7_4_2_0
def d10_7_4_3 : List Entry := d10_7_4_3_0
def d9_4_2_1 : List Entry := d9_4_2_1_0
def d10_6_5_2 : List Entry := d10_6_5_2_0
def d11_11_5_2 : List Entry := d11_11_5_2_0
def d11_11_5_3 : List Entry := d11_11_5_3_0
def d11_11_5_4 : List Entry := d11_11_5_4_0
def d11_11_5_5 : List Entry := d11_11_5_5_0
def d12_16_5_3 : List Entry := d12_16_5_3_0
def d12_16_5_4 : List Entry := d12_16_5_4_0
def d12_16_5_5 : List Entry := d12_16_5_5_0
def d13_21_5_4 : List Entry := d13_21_5_4_0
def d13_21_5_5 : List Entry := d13_21_5_5_0
def d14_26_13_4 : List Entry := d14_26_13_4_0
def d14_26_13_5 : List Entry := d14_26_13_5_0

end ContactProofs.Enum.S5_14
