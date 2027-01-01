/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S4_12Data

/-! The graph search in dimension 4, checked by the kernel, part 3. -/

noncomputable section
namespace ContactProofs.Enum.S4_12

def e10_14_4 : Bool := kills4 10 q10_14_4.flatten && parts4 m10_14_4.flatten l10_14_4.flatten q10_14_4.flatten
checked f10_14_4 : e10_14_4

def e9_11_4 : Bool := kills4 9 q9_11_4.flatten && parts4 m9_11_4.flatten l9_11_4.flatten q9_11_4.flatten
checked f9_11_4 : e9_11_4

def e12_23_11 : Bool := kills4 12 q12_23_11.flatten && parts4 m12_23_11.flatten l12_23_11.flatten q12_23_11.flatten
checked f12_23_11 : e12_23_11

def e9_10_3 : Bool := kills4 9 q9_10_3.flatten && parts4 m9_10_3.flatten l9_10_3.flatten q9_10_3.flatten
checked f9_10_3 : e9_10_3

def e9_11_3 : Bool := kills4 9 q9_11_3.flatten && parts4 m9_11_3.flatten l9_11_3.flatten q9_11_3.flatten
checked f9_11_3 : e9_11_3

def b11_18_4_4_0 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_4 d11_18_4_4_0
checked k11_18_4_4_0 : b11_18_4_4_0
theorem c11_18_4_4_0 : ∀ e ∈ d11_18_4_4_0, e.Ok 4 10 4 m11_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_4_4_0

def b11_18_4_4_2 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_4 d11_18_4_4_2
checked k11_18_4_4_2 : b11_18_4_4_2
theorem c11_18_4_4_2 : ∀ e ∈ d11_18_4_4_2, e.Ok 4 10 4 m11_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_4_4_2

def b11_18_4_4_4 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_4 d11_18_4_4_4
checked k11_18_4_4_4 : b11_18_4_4_4
theorem c11_18_4_4_4 : ∀ e ∈ d11_18_4_4_4, e.Ok 4 10 4 m11_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_4_4_4

def b11_18_4_4_6 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_4 d11_18_4_4_6
checked k11_18_4_4_6 : b11_18_4_4_6
theorem c11_18_4_4_6 : ∀ e ∈ d11_18_4_4_6, e.Ok 4 10 4 m11_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_4_4_6

def b11_18_4_4_8 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_4 d11_18_4_4_8
checked k11_18_4_4_8 : b11_18_4_4_8
theorem c11_18_4_4_8 : ∀ e ∈ d11_18_4_4_8, e.Ok 4 10 4 m11_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_4_4_8

def b11_19_4_4_0 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_0
checked k11_19_4_4_0 : b11_19_4_4_0
theorem c11_19_4_4_0 : ∀ e ∈ d11_19_4_4_0, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_0

def b11_19_4_4_2 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_2
checked k11_19_4_4_2 : b11_19_4_4_2
theorem c11_19_4_4_2 : ∀ e ∈ d11_19_4_4_2, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_2

def b11_19_4_4_4 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_4
checked k11_19_4_4_4 : b11_19_4_4_4
theorem c11_19_4_4_4 : ∀ e ∈ d11_19_4_4_4, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_4

def b11_19_4_4_6 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_6
checked k11_19_4_4_6 : b11_19_4_4_6
theorem c11_19_4_4_6 : ∀ e ∈ d11_19_4_4_6, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_6

def b11_19_4_4_8 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_8
checked k11_19_4_4_8 : b11_19_4_4_8
theorem c11_19_4_4_8 : ∀ e ∈ d11_19_4_4_8, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_8

def b11_19_4_4_10 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_10
checked k11_19_4_4_10 : b11_19_4_4_10
theorem c11_19_4_4_10 : ∀ e ∈ d11_19_4_4_10, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_10

def b11_19_4_4_12 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_12
checked k11_19_4_4_12 : b11_19_4_4_12
theorem c11_19_4_4_12 : ∀ e ∈ d11_19_4_4_12, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_12

def b11_19_4_4_14 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_14
checked k11_19_4_4_14 : b11_19_4_4_14
theorem c11_19_4_4_14 : ∀ e ∈ d11_19_4_4_14, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_14

def b11_19_4_4_16 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_16
checked k11_19_4_4_16 : b11_19_4_4_16
theorem c11_19_4_4_16 : ∀ e ∈ d11_19_4_4_16, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_16

def b11_19_4_4_18 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_18
checked k11_19_4_4_18 : b11_19_4_4_18
theorem c11_19_4_4_18 : ∀ e ∈ d11_19_4_4_18, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_18

def b11_19_4_4_20 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_20
checked k11_19_4_4_20 : b11_19_4_4_20
theorem c11_19_4_4_20 : ∀ e ∈ d11_19_4_4_20, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_20

def b11_19_4_4_22 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_22
checked k11_19_4_4_22 : b11_19_4_4_22
theorem c11_19_4_4_22 : ∀ e ∈ d11_19_4_4_22, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_22

def b11_19_4_4_24 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_24
checked k11_19_4_4_24 : b11_19_4_4_24
theorem c11_19_4_4_24 : ∀ e ∈ d11_19_4_4_24, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_24

def b11_19_4_4_26 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_26
checked k11_19_4_4_26 : b11_19_4_4_26
theorem c11_19_4_4_26 : ∀ e ∈ d11_19_4_4_26, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_26

def b11_19_4_4_28 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_28
checked k11_19_4_4_28 : b11_19_4_4_28
theorem c11_19_4_4_28 : ∀ e ∈ d11_19_4_4_28, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_28

def b11_19_4_4_30 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_30
checked k11_19_4_4_30 : b11_19_4_4_30
theorem c11_19_4_4_30 : ∀ e ∈ d11_19_4_4_30, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_30

def b11_19_4_4_32 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_32
checked k11_19_4_4_32 : b11_19_4_4_32
theorem c11_19_4_4_32 : ∀ e ∈ d11_19_4_4_32, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_32

def b11_19_4_4_34 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_34
checked k11_19_4_4_34 : b11_19_4_4_34
theorem c11_19_4_4_34 : ∀ e ∈ d11_19_4_4_34, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_34

def b11_19_4_4_36 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_36
checked k11_19_4_4_36 : b11_19_4_4_36
theorem c11_19_4_4_36 : ∀ e ∈ d11_19_4_4_36, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_36

def b11_19_4_4_38 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_38
checked k11_19_4_4_38 : b11_19_4_4_38
theorem c11_19_4_4_38 : ∀ e ∈ d11_19_4_4_38, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_38

def b11_19_4_4_40 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_40
checked k11_19_4_4_40 : b11_19_4_4_40
theorem c11_19_4_4_40 : ∀ e ∈ d11_19_4_4_40, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_40

def b11_19_4_4_42 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_42
checked k11_19_4_4_42 : b11_19_4_4_42
theorem c11_19_4_4_42 : ∀ e ∈ d11_19_4_4_42, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_42

def b11_19_4_4_44 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_44
checked k11_19_4_4_44 : b11_19_4_4_44
theorem c11_19_4_4_44 : ∀ e ∈ d11_19_4_4_44, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_44

def b11_19_4_4_46 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_46
checked k11_19_4_4_46 : b11_19_4_4_46
theorem c11_19_4_4_46 : ∀ e ∈ d11_19_4_4_46, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_46

def b11_19_4_4_48 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_48
checked k11_19_4_4_48 : b11_19_4_4_48
theorem c11_19_4_4_48 : ∀ e ∈ d11_19_4_4_48, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_48

def b11_19_4_4_50 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_50
checked k11_19_4_4_50 : b11_19_4_4_50
theorem c11_19_4_4_50 : ∀ e ∈ d11_19_4_4_50, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_50

def b11_19_4_4_52 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_52
checked k11_19_4_4_52 : b11_19_4_4_52
theorem c11_19_4_4_52 : ∀ e ∈ d11_19_4_4_52, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_52

def b11_19_4_4_54 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_54
checked k11_19_4_4_54 : b11_19_4_4_54
theorem c11_19_4_4_54 : ∀ e ∈ d11_19_4_4_54, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_54

def b11_19_4_4_56 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_56
checked k11_19_4_4_56 : b11_19_4_4_56
theorem c11_19_4_4_56 : ∀ e ∈ d11_19_4_4_56, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_56

def b11_19_4_4_58 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_58
checked k11_19_4_4_58 : b11_19_4_4_58
theorem c11_19_4_4_58 : ∀ e ∈ d11_19_4_4_58, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_58

def b11_19_4_4_60 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_60
checked k11_19_4_4_60 : b11_19_4_4_60
theorem c11_19_4_4_60 : ∀ e ∈ d11_19_4_4_60, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_60

def b11_19_4_4_62 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_62
checked k11_19_4_4_62 : b11_19_4_4_62
theorem c11_19_4_4_62 : ∀ e ∈ d11_19_4_4_62, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_62

def b11_19_4_4_64 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_64
checked k11_19_4_4_64 : b11_19_4_4_64
theorem c11_19_4_4_64 : ∀ e ∈ d11_19_4_4_64, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_64

def b11_19_4_4_66 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_66
checked k11_19_4_4_66 : b11_19_4_4_66
theorem c11_19_4_4_66 : ∀ e ∈ d11_19_4_4_66, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_66

def b11_19_4_4_68 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_68
checked k11_19_4_4_68 : b11_19_4_4_68
theorem c11_19_4_4_68 : ∀ e ∈ d11_19_4_4_68, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_68

def b11_19_4_4_70 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_70
checked k11_19_4_4_70 : b11_19_4_4_70
theorem c11_19_4_4_70 : ∀ e ∈ d11_19_4_4_70, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_70

def b11_19_4_4_72 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_72
checked k11_19_4_4_72 : b11_19_4_4_72
theorem c11_19_4_4_72 : ∀ e ∈ d11_19_4_4_72, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_72

def b11_19_4_4_74 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_74
checked k11_19_4_4_74 : b11_19_4_4_74
theorem c11_19_4_4_74 : ∀ e ∈ d11_19_4_4_74, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_74

def b11_19_4_4_76 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_76
checked k11_19_4_4_76 : b11_19_4_4_76
theorem c11_19_4_4_76 : ∀ e ∈ d11_19_4_4_76, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_76

def b11_19_4_4_78 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_78
checked k11_19_4_4_78 : b11_19_4_4_78
theorem c11_19_4_4_78 : ∀ e ∈ d11_19_4_4_78, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_78

def b11_19_4_4_80 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_80
checked k11_19_4_4_80 : b11_19_4_4_80
theorem c11_19_4_4_80 : ∀ e ∈ d11_19_4_4_80, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_80

def b11_19_4_4_82 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_82
checked k11_19_4_4_82 : b11_19_4_4_82
theorem c11_19_4_4_82 : ∀ e ∈ d11_19_4_4_82, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_82

def b11_19_4_4_84 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_84
checked k11_19_4_4_84 : b11_19_4_4_84
theorem c11_19_4_4_84 : ∀ e ∈ d11_19_4_4_84, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_84

def b11_19_4_4_86 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_86
checked k11_19_4_4_86 : b11_19_4_4_86
theorem c11_19_4_4_86 : ∀ e ∈ d11_19_4_4_86, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_86

def b11_19_4_4_88 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_88
checked k11_19_4_4_88 : b11_19_4_4_88
theorem c11_19_4_4_88 : ∀ e ∈ d11_19_4_4_88, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_88

def b11_19_4_4_90 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_90
checked k11_19_4_4_90 : b11_19_4_4_90
theorem c11_19_4_4_90 : ∀ e ∈ d11_19_4_4_90, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_90

def b11_19_4_4_92 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_92
checked k11_19_4_4_92 : b11_19_4_4_92
theorem c11_19_4_4_92 : ∀ e ∈ d11_19_4_4_92, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_92

def b11_19_4_4_94 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_94
checked k11_19_4_4_94 : b11_19_4_4_94
theorem c11_19_4_4_94 : ∀ e ∈ d11_19_4_4_94, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_94

def b11_19_4_4_96 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_96
checked k11_19_4_4_96 : b11_19_4_4_96
theorem c11_19_4_4_96 : ∀ e ∈ d11_19_4_4_96, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_96

def b11_19_4_4_98 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_98
checked k11_19_4_4_98 : b11_19_4_4_98
theorem c11_19_4_4_98 : ∀ e ∈ d11_19_4_4_98, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_98

def b11_19_4_4_100 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_100
checked k11_19_4_4_100 : b11_19_4_4_100
theorem c11_19_4_4_100 : ∀ e ∈ d11_19_4_4_100, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_100

def b11_19_4_4_102 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_102
checked k11_19_4_4_102 : b11_19_4_4_102
theorem c11_19_4_4_102 : ∀ e ∈ d11_19_4_4_102, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_102

def b11_19_4_4_104 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_104
checked k11_19_4_4_104 : b11_19_4_4_104
theorem c11_19_4_4_104 : ∀ e ∈ d11_19_4_4_104, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_104

def b11_19_4_4_106 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_106
checked k11_19_4_4_106 : b11_19_4_4_106
theorem c11_19_4_4_106 : ∀ e ∈ d11_19_4_4_106, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_106

def b11_19_4_4_108 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_108
checked k11_19_4_4_108 : b11_19_4_4_108
theorem c11_19_4_4_108 : ∀ e ∈ d11_19_4_4_108, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_108

def b11_19_4_4_110 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_110
checked k11_19_4_4_110 : b11_19_4_4_110
theorem c11_19_4_4_110 : ∀ e ∈ d11_19_4_4_110, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_110

def b11_19_4_4_112 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_112
checked k11_19_4_4_112 : b11_19_4_4_112
theorem c11_19_4_4_112 : ∀ e ∈ d11_19_4_4_112, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_112

def b11_19_4_4_114 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_114
checked k11_19_4_4_114 : b11_19_4_4_114
theorem c11_19_4_4_114 : ∀ e ∈ d11_19_4_4_114, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_114

def b11_19_4_4_116 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_116
checked k11_19_4_4_116 : b11_19_4_4_116
theorem c11_19_4_4_116 : ∀ e ∈ d11_19_4_4_116, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_116

def b11_18_5_4_1 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_5 d11_18_5_4_1
checked k11_18_5_4_1 : b11_18_5_4_1
theorem c11_18_5_4_1 : ∀ e ∈ d11_18_5_4_1, e.Ok 4 10 4 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_4_1

def b11_18_5_4_3 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_5 d11_18_5_4_3
checked k11_18_5_4_3 : b11_18_5_4_3
theorem c11_18_5_4_3 : ∀ e ∈ d11_18_5_4_3, e.Ok 4 10 4 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_4_3

def b11_18_5_4_5 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_5 d11_18_5_4_5
checked k11_18_5_4_5 : b11_18_5_4_5
theorem c11_18_5_4_5 : ∀ e ∈ d11_18_5_4_5, e.Ok 4 10 4 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_4_5

def b11_18_5_4_7 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_5 d11_18_5_4_7
checked k11_18_5_4_7 : b11_18_5_4_7
theorem c11_18_5_4_7 : ∀ e ∈ d11_18_5_4_7, e.Ok 4 10 4 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_4_7

def b9_11_3_3_0 : Bool := Fast.all (Fast.refute 4 9) 8 3 m9_11_3 d9_11_3_3_0
checked k9_11_3_3_0 : b9_11_3_3_0
theorem c9_11_3_3_0 : ∀ e ∈ d9_11_3_3_0, e.Ok 4 8 3 m9_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_11_3_3_0

def b9_12_3_3_0 : Bool := Fast.all (Fast.refute 4 9) 8 3 m9_12_3 d9_12_3_3_0
checked k9_12_3_3_0 : b9_12_3_3_0
theorem c9_12_3_3_0 : ∀ e ∈ d9_12_3_3_0, e.Ok 4 8 3 m9_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_12_3_3_0

def b9_11_4_3_0 : Bool := Fast.all (Fast.refute 4 9) 8 3 m9_11_4 d9_11_4_3_0
checked k9_11_4_3_0 : b9_11_4_3_0
theorem c9_11_4_3_0 : ∀ e ∈ d9_11_4_3_0, e.Ok 4 8 3 m9_11_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_11_4_3_0

def b10_14_4_3_0 : Bool := Fast.all (Fast.refute 4 10) 9 3 m10_14_4 d10_14_4_3_0
checked k10_14_4_3_0 : b10_14_4_3_0
theorem c10_14_4_3_0 : ∀ e ∈ d10_14_4_3_0, e.Ok 4 9 3 m10_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_14_4_3_0

def b10_15_4_3_0 : Bool := Fast.all (Fast.refute 4 10) 9 3 m10_15_4 d10_15_4_3_0
checked k10_15_4_3_0 : b10_15_4_3_0
theorem c10_15_4_3_0 : ∀ e ∈ d10_15_4_3_0, e.Ok 4 9 3 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_3_0

def b10_15_4_3_2 : Bool := Fast.all (Fast.refute 4 10) 9 3 m10_15_4 d10_15_4_3_2
checked k10_15_4_3_2 : b10_15_4_3_2
theorem c10_15_4_3_2 : ∀ e ∈ d10_15_4_3_2, e.Ok 4 9 3 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_3_2

def b10_14_4_4_0 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_14_4 d10_14_4_4_0
checked k10_14_4_4_0 : b10_14_4_4_0
theorem c10_14_4_4_0 : ∀ e ∈ d10_14_4_4_0, e.Ok 4 9 4 m10_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_14_4_4_0

def b10_14_4_4_2 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_14_4 d10_14_4_4_2
checked k10_14_4_4_2 : b10_14_4_4_2
theorem c10_14_4_4_2 : ∀ e ∈ d10_14_4_4_2, e.Ok 4 9 4 m10_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_14_4_4_2

def b10_15_4_4_0 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_0
checked k10_15_4_4_0 : b10_15_4_4_0
theorem c10_15_4_4_0 : ∀ e ∈ d10_15_4_4_0, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_0

def b10_15_4_4_2 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_2
checked k10_15_4_4_2 : b10_15_4_4_2
theorem c10_15_4_4_2 : ∀ e ∈ d10_15_4_4_2, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_2

def b10_15_4_4_4 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_4
checked k10_15_4_4_4 : b10_15_4_4_4
theorem c10_15_4_4_4 : ∀ e ∈ d10_15_4_4_4, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_4

def b10_15_4_4_6 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_6
checked k10_15_4_4_6 : b10_15_4_4_6
theorem c10_15_4_4_6 : ∀ e ∈ d10_15_4_4_6, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_6

def b10_15_4_4_8 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_8
checked k10_15_4_4_8 : b10_15_4_4_8
theorem c10_15_4_4_8 : ∀ e ∈ d10_15_4_4_8, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_8

def b10_15_4_4_11 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_11
checked k10_15_4_4_11 : b10_15_4_4_11
theorem c10_15_4_4_11 : ∀ e ∈ d10_15_4_4_11, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_11

def b10_15_4_4_14 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_14
checked k10_15_4_4_14 : b10_15_4_4_14
theorem c10_15_4_4_14 : ∀ e ∈ d10_15_4_4_14, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_14

def b10_15_4_4_17 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_17
checked k10_15_4_4_17 : b10_15_4_4_17
theorem c10_15_4_4_17 : ∀ e ∈ d10_15_4_4_17, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_17

def b10_15_4_4_20 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_20
checked k10_15_4_4_20 : b10_15_4_4_20
theorem c10_15_4_4_20 : ∀ e ∈ d10_15_4_4_20, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_20

def b10_15_4_4_23 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_23
checked k10_15_4_4_23 : b10_15_4_4_23
theorem c10_15_4_4_23 : ∀ e ∈ d10_15_4_4_23, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_23

def b10_15_4_4_26 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_26
checked k10_15_4_4_26 : b10_15_4_4_26
theorem c10_15_4_4_26 : ∀ e ∈ d10_15_4_4_26, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_26

def b12_23_11_5_2 : Bool := Fast.all (Fast.refute 4 12) 11 5 m12_23_11 d12_23_11_5_2
checked k12_23_11_5_2 : b12_23_11_5_2
theorem c12_23_11_5_2 : ∀ e ∈ d12_23_11_5_2, e.Ok 4 11 5 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_5_2

def b12_23_11_4_1 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_1
checked k12_23_11_4_1 : b12_23_11_4_1
theorem c12_23_11_4_1 : ∀ e ∈ d12_23_11_4_1, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_1

def b12_23_11_4_4 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_4
checked k12_23_11_4_4 : b12_23_11_4_4
theorem c12_23_11_4_4 : ∀ e ∈ d12_23_11_4_4, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_4

def b12_23_11_4_7 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_7
checked k12_23_11_4_7 : b12_23_11_4_7
theorem c12_23_11_4_7 : ∀ e ∈ d12_23_11_4_7, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_7

def b12_23_11_4_10 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_10
checked k12_23_11_4_10 : b12_23_11_4_10
theorem c12_23_11_4_10 : ∀ e ∈ d12_23_11_4_10, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_10

def b12_23_11_4_13 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_13
checked k12_23_11_4_13 : b12_23_11_4_13
theorem c12_23_11_4_13 : ∀ e ∈ d12_23_11_4_13, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_13

def b12_23_11_4_16 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_16
checked k12_23_11_4_16 : b12_23_11_4_16
theorem c12_23_11_4_16 : ∀ e ∈ d12_23_11_4_16, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_16

def b12_23_11_4_19 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_19
checked k12_23_11_4_19 : b12_23_11_4_19
theorem c12_23_11_4_19 : ∀ e ∈ d12_23_11_4_19, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_19

def b12_23_11_4_22 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_22
checked k12_23_11_4_22 : b12_23_11_4_22
theorem c12_23_11_4_22 : ∀ e ∈ d12_23_11_4_22, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_22

def b9_10_4_3_0 : Bool := Fast.all (Fast.refute 4 9) 8 3 m9_10_4 d9_10_4_3_0
checked k9_10_4_3_0 : b9_10_4_3_0
theorem c9_10_4_3_0 : ∀ e ∈ d9_10_4_3_0, e.Ok 4 8 3 m9_10_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_10_4_3_0

def b11_18_5_5_0 : Bool := Fast.all (Fast.refute 4 11) 10 5 m11_18_5 d11_18_5_5_0
checked k11_18_5_5_0 : b11_18_5_5_0
theorem c11_18_5_5_0 : ∀ e ∈ d11_18_5_5_0, e.Ok 4 10 5 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_5_0

def b12_22_11_4_0 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_22_11 d12_22_11_4_0
checked k12_22_11_4_0 : b12_22_11_4_0
theorem c12_22_11_4_0 : ∀ e ∈ d12_22_11_4_0, e.Ok 4 11 4 m12_22_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_22_11_4_0

def e8_6_4 : Bool := kills4 8 q8_6_4.flatten && parts4 m8_6_4.flatten l8_6_4.flatten q8_6_4.flatten
checked f8_6_4 : e8_6_4

def e9_9_4 : Bool := kills4 9 q9_9_4.flatten && parts4 m9_9_4.flatten l9_9_4.flatten q9_9_4.flatten
checked f9_9_4 : e9_9_4

def b9_11_4_4_1 : Bool := Fast.all (Fast.refute 4 9) 8 4 m9_11_4 d9_11_4_4_1
checked k9_11_4_4_1 : b9_11_4_4_1
theorem c9_11_4_4_1 : ∀ e ∈ d9_11_4_4_1, e.Ok 4 8 4 m9_11_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_11_4_4_1

def b11_18_5_4_9 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_5 d11_18_5_4_9
checked k11_18_5_4_9 : b11_18_5_4_9
theorem c11_18_5_4_9 : ∀ e ∈ d11_18_5_4_9, e.Ok 4 10 4 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_4_9

def e7_6_3 : Bool := kills4 7 q7_6_3.flatten && parts4 m7_6_3.flatten l7_6_3.flatten q7_6_3.flatten
checked f7_6_3 : e7_6_3

def e8_6_2 : Bool := kills4 8 q8_6_2.flatten && parts4 m8_6_2.flatten l8_6_2.flatten q8_6_2.flatten
checked f8_6_2 : e8_6_2

def b9_10_4_4_0 : Bool := Fast.all (Fast.refute 4 9) 8 4 m9_10_4 d9_10_4_4_0
checked k9_10_4_4_0 : b9_10_4_4_0
theorem c9_10_4_4_0 : ∀ e ∈ d9_10_4_4_0, e.Ok 4 8 4 m9_10_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_10_4_4_0

def a12_23_11_4 : Bool := Fast.names d12_23_11_4 l11_19_4.flatten
checked h12_23_11_4 : a12_23_11_4
theorem n12_23_11_4 : d12_23_11_4.map Entry.graph = l11_19_4.flatten := Fast.names_sound h12_23_11_4

def a9_12_3_3 : Bool := Fast.names d9_12_3_3 l8_9_3.flatten
checked h9_12_3_3 : a9_12_3_3
theorem n9_12_3_3 : d9_12_3_3.map Entry.graph = l8_9_3.flatten := Fast.names_sound h9_12_3_3

def a11_18_4_4 : Bool := Fast.names d11_18_4_4 l10_14_4.flatten
checked h11_18_4_4 : a11_18_4_4
theorem n11_18_4_4 : d11_18_4_4.map Entry.graph = l10_14_4.flatten := Fast.names_sound h11_18_4_4

def a9_11_3_3 : Bool := Fast.names d9_11_3_3 l8_8_3.flatten
checked h9_11_3_3 : a9_11_3_3
theorem n9_11_3_3 : d9_11_3_3.map Entry.graph = l8_8_3.flatten := Fast.names_sound h9_11_3_3

def a10_14_4_3 : Bool := Fast.names d10_14_4_3 l9_11_3.flatten
checked h10_14_4_3 : a10_14_4_3
theorem n10_14_4_3 : d10_14_4_3.map Entry.graph = l9_11_3.flatten := Fast.names_sound h10_14_4_3

def b10_13_5_5_0 : Bool := Fast.all (Fast.refute 4 10) 9 5 m10_13_5 d10_13_5_5_0
checked k10_13_5_5_0 : b10_13_5_5_0
theorem c10_13_5_5_0 : ∀ e ∈ d10_13_5_5_0, e.Ok 4 9 5 m10_13_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_13_5_5_0

def b7_6_3_3_0 : Bool := Fast.all (Fast.refute 4 7) 6 3 m7_6_3 d7_6_3_3_0
checked k7_6_3_3_0 : b7_6_3_3_0
theorem c7_6_3_3_0 : ∀ e ∈ d7_6_3_3_0, e.Ok 4 6 3 m7_6_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_6_3_3_0

def b8_6_3_2_0 : Bool := Fast.all (Fast.refute 4 8) 7 2 m8_6_3 d8_6_3_2_0
checked k8_6_3_2_0 : b8_6_3_2_0
theorem c8_6_3_2_0 : ∀ e ∈ d8_6_3_2_0, e.Ok 4 7 2 m8_6_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_6_3_2_0

def a9_10_4_3 : Bool := Fast.names d9_10_4_3 l8_7_3.flatten
checked h9_10_4_3 : a9_10_4_3
theorem n9_10_4_3 : d9_10_4_3.map Entry.graph = l8_7_3.flatten := Fast.names_sound h9_10_4_3

def b7_6_3_2_0 : Bool := Fast.all (Fast.refute 4 7) 6 2 m7_6_3 d7_6_3_2_0
checked k7_6_3_2_0 : b7_6_3_2_0
theorem c7_6_3_2_0 : ∀ e ∈ d7_6_3_2_0, e.Ok 4 6 2 m7_6_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_6_3_2_0

def b8_6_3_3_0 : Bool := Fast.all (Fast.refute 4 8) 7 3 m8_6_3 d8_6_3_3_0
checked k8_6_3_3_0 : b8_6_3_3_0
theorem c8_6_3_3_0 : ∀ e ∈ d8_6_3_3_0, e.Ok 4 7 3 m8_6_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_6_3_3_0

def b7_5_3_2_0 : Bool := Fast.all (Fast.refute 4 7) 6 2 m7_5_3 d7_5_3_2_0
checked k7_5_3_2_0 : b7_5_3_2_0
theorem c7_5_3_2_0 : ∀ e ∈ d7_5_3_2_0, e.Ok 4 6 2 m7_5_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_5_3_2_0

def b9_8_5_2_0 : Bool := Fast.all (Fast.refute 4 9) 8 2 m9_8_5 d9_8_5_2_0
checked k9_8_5_2_0 : b9_8_5_2_0
theorem c9_8_5_2_0 : ∀ e ∈ d9_8_5_2_0, e.Ok 4 8 2 m9_8_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_8_5_2_0

def a12_23_11_5 : Bool := Fast.names d12_23_11_5 l11_18_5.flatten
checked h12_23_11_5 : a12_23_11_5
theorem n12_23_11_5 : d12_23_11_5.map Entry.graph = l11_18_5.flatten := Fast.names_sound h12_23_11_5

def a9_10_4_4 : Bool := Fast.names d9_10_4_4 l8_6_4.flatten
checked h9_10_4_4 : a9_10_4_4
theorem n9_10_4_4 : d9_10_4_4.map Entry.graph = l8_6_4.flatten := Fast.names_sound h9_10_4_4

def a9_9_4_3 : Bool := Fast.names d9_9_4_3 l8_6_3.flatten
checked h9_9_4_3 : a9_9_4_3
theorem n9_9_4_3 : d9_9_4_3.map Entry.graph = l8_6_3.flatten := Fast.names_sound h9_9_4_3

def a8_7_3_2 : Bool := Fast.names d8_7_3_2 m7_5_2.flatten
checked h8_7_3_2 : a8_7_3_2
theorem n8_7_3_2 : d8_7_3_2.map Entry.graph = m7_5_2.flatten := Fast.names_sound h8_7_3_2

def a8_7_4_3 : Bool := Fast.names d8_7_4_3 m7_4_3.flatten
checked h8_7_4_3 : a8_7_4_3
theorem n8_7_4_3 : d8_7_4_3.map Entry.graph = m7_4_3.flatten := Fast.names_sound h8_7_4_3

def a7_6_3_2 : Bool := Fast.names d7_6_3_2 m6_4_2.flatten
checked h7_6_3_2 : a7_6_3_2
theorem n7_6_3_2 : d7_6_3_2.map Entry.graph = m6_4_2.flatten := Fast.names_sound h7_6_3_2

def a7_5_2_2 : Bool := Fast.names d7_5_2_2 m6_3_2.flatten
checked h7_5_2_2 : a7_5_2_2
theorem n7_5_2_2 : d7_5_2_2.map Entry.graph = m6_3_2.flatten := Fast.names_sound h7_5_2_2

def a8_6_2_2 : Bool := Fast.names d8_6_2_2 m7_4_2.flatten
checked h8_6_2_2 : a8_6_2_2
theorem n8_6_2_2 : d8_6_2_2.map Entry.graph = m7_4_2.flatten := Fast.names_sound h8_6_2_2

def b7_4_3_3_0 : Bool := Fast.all (Fast.refute 4 7) 6 3 m7_4_3 d7_4_3_3_0
checked k7_4_3_3_0 : b7_4_3_3_0
theorem c7_4_3_3_0 : ∀ e ∈ d7_4_3_3_0, e.Ok 4 6 3 m7_4_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_4_3_3_0

def a6_4_2_2 : Bool := Fast.names d6_4_2_2 m5_2_2.flatten
checked h6_4_2_2 : a6_4_2_2
theorem n6_4_2_2 : d6_4_2_2.map Entry.graph = m5_2_2.flatten := Fast.names_sound h6_4_2_2

def a7_4_3_2 : Bool := Fast.names d7_4_3_2 m6_2_2.flatten
checked h7_4_3_2 : a7_4_3_2
theorem n7_4_3_2 : d7_4_3_2.map Entry.graph = m6_2_2.flatten := Fast.names_sound h7_4_3_2

def a8_7_4_4 : Bool := Fast.names d8_7_4_4 m7_3_3.flatten
checked h8_7_4_4 : a8_7_4_4
theorem n8_7_4_4 : d8_7_4_4.map Entry.graph = m7_3_3.flatten := Fast.names_sound h8_7_4_4

def a8_5_3_2 : Bool := Fast.names d8_5_3_2 m7_3_2.flatten
checked h8_5_3_2 : a8_5_3_2
theorem n8_5_3_2 : d8_5_3_2.map Entry.graph = m7_3_2.flatten := Fast.names_sound h8_5_3_2

def b7_3_2_2_0 : Bool := Fast.all (Fast.refute 4 7) 6 2 m7_3_2 d7_3_2_2_0
checked k7_3_2_2_0 : b7_3_2_2_0
theorem c7_3_2_2_0 : ∀ e ∈ d7_3_2_2_0, e.Ok 4 6 2 m7_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_2_2_0

def a5_1_1_1 : Bool := Fast.names d5_1_1_1 m4_0_0.flatten
checked h5_1_1_1 : a5_1_1_1
theorem n5_1_1_1 : d5_1_1_1.map Entry.graph = m4_0_0.flatten := Fast.names_sound h5_1_1_1

def a6_2_2_1 : Bool := Fast.names d6_2_2_1 m5_1_1.flatten
checked h6_2_2_1 : a6_2_2_1
theorem n6_2_2_1 : d6_2_2_1.map Entry.graph = m5_1_1.flatten := Fast.names_sound h6_2_2_1

def a7_4_3_3 : Bool := Fast.names d7_4_3_3 m6_1_1.flatten
checked h7_4_3_3 : a7_4_3_3
theorem n7_4_3_3 : d7_4_3_3.map Entry.graph = m6_1_1.flatten := Fast.names_sound h7_4_3_3

def a7_3_3_2 : Bool := Fast.names d7_3_3_2 m6_1_1.flatten
checked h7_3_3_2 : a7_3_3_2
theorem n7_3_3_2 : d7_3_3_2.map Entry.graph = m6_1_1.flatten := Fast.names_sound h7_3_3_2

def a6_3_3_3 : Bool := Fast.names d6_3_3_3 m5_0_0.flatten
checked h6_3_3_3 : a6_3_3_3
theorem n6_3_3_3 : d6_3_3_3.map Entry.graph = m5_0_0.flatten := Fast.names_sound h6_3_3_3

def a7_3_1_1 : Bool := Fast.names d7_3_1_1 m6_2_1.flatten
checked h7_3_1_1 : a7_3_1_1
theorem n7_3_1_1 : d7_3_1_1.map Entry.graph = m6_2_1.flatten := Fast.names_sound h7_3_1_1

def a10_13_5_5 : Bool := Fast.names d10_13_5_5 l9_8_5.flatten
checked h10_13_5_5 : a10_13_5_5
theorem n10_13_5_5 : d10_13_5_5.map Entry.graph = l9_8_5.flatten := Fast.names_sound h10_13_5_5

def b6_3_3_2_0 : Bool := Fast.all (Fast.refute 4 6) 5 2 m6_3_3 d6_3_3_2_0
checked k6_3_3_2_0 : b6_3_3_2_0
theorem c6_3_3_2_0 : ∀ e ∈ d6_3_3_2_0, e.Ok 4 5 2 m6_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_3_3_2_0

def a9_8_5_3 : Bool := Fast.names d9_8_5_3 l8_5_3.flatten
checked h9_8_5_3 : a9_8_5_3
theorem n9_8_5_3 : d9_8_5_3.map Entry.graph = l8_5_3.flatten := Fast.names_sound h9_8_5_3

def b7_3_3_1_0 : Bool := Fast.all (Fast.refute 4 7) 6 1 m7_3_3 d7_3_3_1_0
checked k7_3_3_1_0 : b7_3_3_1_0
theorem c7_3_3_1_0 : ∀ e ∈ d7_3_3_1_0, e.Ok 4 6 1 m7_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_3_1_0

def b6_3_2_1_0 : Bool := Fast.all (Fast.refute 4 6) 5 1 m6_3_2 d6_3_2_1_0
checked k6_3_2_1_0 : b6_3_2_1_0
theorem c6_3_2_1_0 : ∀ e ∈ d6_3_2_1_0, e.Ok 4 5 1 m6_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_3_2_1_0

def b6_2_2_1_0 : Bool := Fast.all (Fast.refute 4 6) 5 1 m6_2_2 d6_2_2_1_0
checked k6_2_2_1_0 : b6_2_2_1_0
theorem c6_2_2_1_0 : ∀ e ∈ d6_2_2_1_0, e.Ok 4 5 1 m6_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_2_2_1_0

def b6_3_3_1_0 : Bool := Fast.all (Fast.refute 4 6) 5 1 m6_3_3 d6_3_3_1_0
checked k6_3_3_1_0 : b6_3_3_1_0
theorem c6_3_3_1_0 : ∀ e ∈ d6_3_3_1_0, e.Ok 4 5 1 m6_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_3_3_1_0

def b9_9_4_4_0 : Bool := Fast.all (Fast.refute 4 9) 8 4 m9_9_4 d9_9_4_4_0
checked k9_9_4_4_0 : b9_9_4_4_0
theorem c9_9_4_4_0 : ∀ e ∈ d9_9_4_4_0, e.Ok 4 8 4 m9_9_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_9_4_4_0

def b9_8_5_3_0 : Bool := Fast.all (Fast.refute 4 9) 8 3 m9_8_5 d9_8_5_3_0
checked k9_8_5_3_0 : b9_8_5_3_0
theorem c9_8_5_3_0 : ∀ e ∈ d9_8_5_3_0, e.Ok 4 8 3 m9_8_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_8_5_3_0


end ContactProofs.Enum.S4_12
