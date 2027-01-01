/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Enum.S4_12Data

/-! The graph search in dimension 4, checked by the kernel, part 4. -/

noncomputable section
namespace ContactProofs.Enum.S4_12

def e11_18_5 : Bool := kills4 11 q11_18_5.flatten && parts4 m11_18_5.flatten l11_18_5.flatten q11_18_5.flatten
checked f11_18_5 : e11_18_5

def e11_18_4 : Bool := kills4 11 q11_18_4.flatten && parts4 m11_18_4.flatten l11_18_4.flatten q11_18_4.flatten
checked f11_18_4 : e11_18_4

def e9_10_4 : Bool := kills4 9 q9_10_4.flatten && parts4 m9_10_4.flatten l9_10_4.flatten q9_10_4.flatten
checked f9_10_4 : e9_10_4

def e10_13_5 : Bool := kills4 10 q10_13_5.flatten && parts4 m10_13_5.flatten l10_13_5.flatten q10_13_5.flatten
checked f10_13_5 : e10_13_5

def e8_8_3 : Bool := kills4 8 q8_8_3.flatten && parts4 m8_8_3.flatten l8_8_3.flatten q8_8_3.flatten
checked f8_8_3 : e8_8_3

def e8_9_3 : Bool := kills4 8 q8_9_3.flatten && parts4 m8_9_3.flatten l8_9_3.flatten q8_9_3.flatten
checked f8_9_3 : e8_9_3

def a11_19_4_4 : Bool := Fast.names d11_19_4_4 l10_15_4.flatten
checked h11_19_4_4 : a11_19_4_4
theorem n11_19_4_4 : d11_19_4_4.map Entry.graph = l10_15_4.flatten := Fast.names_sound h11_19_4_4

def e8_7_4 : Bool := kills4 8 q8_7_4.flatten && parts4 m8_7_4.flatten l8_7_4.flatten q8_7_4.flatten
checked f8_7_4 : e8_7_4

def b11_18_4_4_1 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_4 d11_18_4_4_1
checked k11_18_4_4_1 : b11_18_4_4_1
theorem c11_18_4_4_1 : ∀ e ∈ d11_18_4_4_1, e.Ok 4 10 4 m11_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_4_4_1

def b11_18_4_4_3 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_4 d11_18_4_4_3
checked k11_18_4_4_3 : b11_18_4_4_3
theorem c11_18_4_4_3 : ∀ e ∈ d11_18_4_4_3, e.Ok 4 10 4 m11_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_4_4_3

def b11_18_4_4_5 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_4 d11_18_4_4_5
checked k11_18_4_4_5 : b11_18_4_4_5
theorem c11_18_4_4_5 : ∀ e ∈ d11_18_4_4_5, e.Ok 4 10 4 m11_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_4_4_5

def b11_18_4_4_7 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_4 d11_18_4_4_7
checked k11_18_4_4_7 : b11_18_4_4_7
theorem c11_18_4_4_7 : ∀ e ∈ d11_18_4_4_7, e.Ok 4 10 4 m11_18_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_4_4_7

def b9_11_4_4_0 : Bool := Fast.all (Fast.refute 4 9) 8 4 m9_11_4 d9_11_4_4_0
checked k9_11_4_4_0 : b9_11_4_4_0
theorem c9_11_4_4_0 : ∀ e ∈ d9_11_4_4_0, e.Ok 4 8 4 m9_11_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_11_4_4_0

def b11_19_4_4_1 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_1
checked k11_19_4_4_1 : b11_19_4_4_1
theorem c11_19_4_4_1 : ∀ e ∈ d11_19_4_4_1, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_1

def b11_19_4_4_3 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_3
checked k11_19_4_4_3 : b11_19_4_4_3
theorem c11_19_4_4_3 : ∀ e ∈ d11_19_4_4_3, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_3

def b11_19_4_4_5 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_5
checked k11_19_4_4_5 : b11_19_4_4_5
theorem c11_19_4_4_5 : ∀ e ∈ d11_19_4_4_5, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_5

def b11_19_4_4_7 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_7
checked k11_19_4_4_7 : b11_19_4_4_7
theorem c11_19_4_4_7 : ∀ e ∈ d11_19_4_4_7, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_7

def b11_19_4_4_9 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_9
checked k11_19_4_4_9 : b11_19_4_4_9
theorem c11_19_4_4_9 : ∀ e ∈ d11_19_4_4_9, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_9

def b11_19_4_4_11 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_11
checked k11_19_4_4_11 : b11_19_4_4_11
theorem c11_19_4_4_11 : ∀ e ∈ d11_19_4_4_11, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_11

def b11_19_4_4_13 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_13
checked k11_19_4_4_13 : b11_19_4_4_13
theorem c11_19_4_4_13 : ∀ e ∈ d11_19_4_4_13, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_13

def b11_19_4_4_15 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_15
checked k11_19_4_4_15 : b11_19_4_4_15
theorem c11_19_4_4_15 : ∀ e ∈ d11_19_4_4_15, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_15

def b11_19_4_4_17 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_17
checked k11_19_4_4_17 : b11_19_4_4_17
theorem c11_19_4_4_17 : ∀ e ∈ d11_19_4_4_17, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_17

def b11_19_4_4_19 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_19
checked k11_19_4_4_19 : b11_19_4_4_19
theorem c11_19_4_4_19 : ∀ e ∈ d11_19_4_4_19, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_19

def b11_19_4_4_21 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_21
checked k11_19_4_4_21 : b11_19_4_4_21
theorem c11_19_4_4_21 : ∀ e ∈ d11_19_4_4_21, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_21

def b11_19_4_4_23 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_23
checked k11_19_4_4_23 : b11_19_4_4_23
theorem c11_19_4_4_23 : ∀ e ∈ d11_19_4_4_23, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_23

def b11_19_4_4_25 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_25
checked k11_19_4_4_25 : b11_19_4_4_25
theorem c11_19_4_4_25 : ∀ e ∈ d11_19_4_4_25, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_25

def b11_19_4_4_27 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_27
checked k11_19_4_4_27 : b11_19_4_4_27
theorem c11_19_4_4_27 : ∀ e ∈ d11_19_4_4_27, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_27

def b11_19_4_4_29 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_29
checked k11_19_4_4_29 : b11_19_4_4_29
theorem c11_19_4_4_29 : ∀ e ∈ d11_19_4_4_29, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_29

def b11_19_4_4_31 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_31
checked k11_19_4_4_31 : b11_19_4_4_31
theorem c11_19_4_4_31 : ∀ e ∈ d11_19_4_4_31, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_31

def b11_19_4_4_33 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_33
checked k11_19_4_4_33 : b11_19_4_4_33
theorem c11_19_4_4_33 : ∀ e ∈ d11_19_4_4_33, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_33

def b11_19_4_4_35 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_35
checked k11_19_4_4_35 : b11_19_4_4_35
theorem c11_19_4_4_35 : ∀ e ∈ d11_19_4_4_35, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_35

def b11_19_4_4_37 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_37
checked k11_19_4_4_37 : b11_19_4_4_37
theorem c11_19_4_4_37 : ∀ e ∈ d11_19_4_4_37, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_37

def b11_19_4_4_39 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_39
checked k11_19_4_4_39 : b11_19_4_4_39
theorem c11_19_4_4_39 : ∀ e ∈ d11_19_4_4_39, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_39

def b11_19_4_4_41 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_41
checked k11_19_4_4_41 : b11_19_4_4_41
theorem c11_19_4_4_41 : ∀ e ∈ d11_19_4_4_41, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_41

def b11_19_4_4_43 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_43
checked k11_19_4_4_43 : b11_19_4_4_43
theorem c11_19_4_4_43 : ∀ e ∈ d11_19_4_4_43, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_43

def b11_19_4_4_45 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_45
checked k11_19_4_4_45 : b11_19_4_4_45
theorem c11_19_4_4_45 : ∀ e ∈ d11_19_4_4_45, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_45

def b11_19_4_4_47 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_47
checked k11_19_4_4_47 : b11_19_4_4_47
theorem c11_19_4_4_47 : ∀ e ∈ d11_19_4_4_47, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_47

def b11_19_4_4_49 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_49
checked k11_19_4_4_49 : b11_19_4_4_49
theorem c11_19_4_4_49 : ∀ e ∈ d11_19_4_4_49, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_49

def b11_19_4_4_51 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_51
checked k11_19_4_4_51 : b11_19_4_4_51
theorem c11_19_4_4_51 : ∀ e ∈ d11_19_4_4_51, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_51

def b11_19_4_4_53 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_53
checked k11_19_4_4_53 : b11_19_4_4_53
theorem c11_19_4_4_53 : ∀ e ∈ d11_19_4_4_53, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_53

def b11_19_4_4_55 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_55
checked k11_19_4_4_55 : b11_19_4_4_55
theorem c11_19_4_4_55 : ∀ e ∈ d11_19_4_4_55, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_55

def b11_19_4_4_57 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_57
checked k11_19_4_4_57 : b11_19_4_4_57
theorem c11_19_4_4_57 : ∀ e ∈ d11_19_4_4_57, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_57

def b11_19_4_4_59 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_59
checked k11_19_4_4_59 : b11_19_4_4_59
theorem c11_19_4_4_59 : ∀ e ∈ d11_19_4_4_59, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_59

def b11_19_4_4_61 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_61
checked k11_19_4_4_61 : b11_19_4_4_61
theorem c11_19_4_4_61 : ∀ e ∈ d11_19_4_4_61, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_61

def b11_19_4_4_63 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_63
checked k11_19_4_4_63 : b11_19_4_4_63
theorem c11_19_4_4_63 : ∀ e ∈ d11_19_4_4_63, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_63

def b11_19_4_4_65 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_65
checked k11_19_4_4_65 : b11_19_4_4_65
theorem c11_19_4_4_65 : ∀ e ∈ d11_19_4_4_65, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_65

def b11_19_4_4_67 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_67
checked k11_19_4_4_67 : b11_19_4_4_67
theorem c11_19_4_4_67 : ∀ e ∈ d11_19_4_4_67, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_67

def b11_19_4_4_69 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_69
checked k11_19_4_4_69 : b11_19_4_4_69
theorem c11_19_4_4_69 : ∀ e ∈ d11_19_4_4_69, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_69

def b11_19_4_4_71 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_71
checked k11_19_4_4_71 : b11_19_4_4_71
theorem c11_19_4_4_71 : ∀ e ∈ d11_19_4_4_71, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_71

def b11_19_4_4_73 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_73
checked k11_19_4_4_73 : b11_19_4_4_73
theorem c11_19_4_4_73 : ∀ e ∈ d11_19_4_4_73, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_73

def b11_19_4_4_75 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_75
checked k11_19_4_4_75 : b11_19_4_4_75
theorem c11_19_4_4_75 : ∀ e ∈ d11_19_4_4_75, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_75

def b11_19_4_4_77 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_77
checked k11_19_4_4_77 : b11_19_4_4_77
theorem c11_19_4_4_77 : ∀ e ∈ d11_19_4_4_77, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_77

def b11_19_4_4_79 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_79
checked k11_19_4_4_79 : b11_19_4_4_79
theorem c11_19_4_4_79 : ∀ e ∈ d11_19_4_4_79, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_79

def b11_19_4_4_81 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_81
checked k11_19_4_4_81 : b11_19_4_4_81
theorem c11_19_4_4_81 : ∀ e ∈ d11_19_4_4_81, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_81

def b11_19_4_4_83 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_83
checked k11_19_4_4_83 : b11_19_4_4_83
theorem c11_19_4_4_83 : ∀ e ∈ d11_19_4_4_83, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_83

def b11_19_4_4_85 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_85
checked k11_19_4_4_85 : b11_19_4_4_85
theorem c11_19_4_4_85 : ∀ e ∈ d11_19_4_4_85, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_85

def b11_19_4_4_87 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_87
checked k11_19_4_4_87 : b11_19_4_4_87
theorem c11_19_4_4_87 : ∀ e ∈ d11_19_4_4_87, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_87

def b11_19_4_4_89 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_89
checked k11_19_4_4_89 : b11_19_4_4_89
theorem c11_19_4_4_89 : ∀ e ∈ d11_19_4_4_89, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_89

def b11_19_4_4_91 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_91
checked k11_19_4_4_91 : b11_19_4_4_91
theorem c11_19_4_4_91 : ∀ e ∈ d11_19_4_4_91, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_91

def b11_19_4_4_93 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_93
checked k11_19_4_4_93 : b11_19_4_4_93
theorem c11_19_4_4_93 : ∀ e ∈ d11_19_4_4_93, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_93

def b11_19_4_4_95 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_95
checked k11_19_4_4_95 : b11_19_4_4_95
theorem c11_19_4_4_95 : ∀ e ∈ d11_19_4_4_95, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_95

def b11_19_4_4_97 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_97
checked k11_19_4_4_97 : b11_19_4_4_97
theorem c11_19_4_4_97 : ∀ e ∈ d11_19_4_4_97, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_97

def b11_19_4_4_99 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_99
checked k11_19_4_4_99 : b11_19_4_4_99
theorem c11_19_4_4_99 : ∀ e ∈ d11_19_4_4_99, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_99

def b11_19_4_4_101 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_101
checked k11_19_4_4_101 : b11_19_4_4_101
theorem c11_19_4_4_101 : ∀ e ∈ d11_19_4_4_101, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_101

def b11_19_4_4_103 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_103
checked k11_19_4_4_103 : b11_19_4_4_103
theorem c11_19_4_4_103 : ∀ e ∈ d11_19_4_4_103, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_103

def b11_19_4_4_105 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_105
checked k11_19_4_4_105 : b11_19_4_4_105
theorem c11_19_4_4_105 : ∀ e ∈ d11_19_4_4_105, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_105

def b11_19_4_4_107 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_107
checked k11_19_4_4_107 : b11_19_4_4_107
theorem c11_19_4_4_107 : ∀ e ∈ d11_19_4_4_107, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_107

def b11_19_4_4_109 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_109
checked k11_19_4_4_109 : b11_19_4_4_109
theorem c11_19_4_4_109 : ∀ e ∈ d11_19_4_4_109, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_109

def b11_19_4_4_111 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_111
checked k11_19_4_4_111 : b11_19_4_4_111
theorem c11_19_4_4_111 : ∀ e ∈ d11_19_4_4_111, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_111

def b11_19_4_4_113 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_113
checked k11_19_4_4_113 : b11_19_4_4_113
theorem c11_19_4_4_113 : ∀ e ∈ d11_19_4_4_113, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_113

def b11_19_4_4_115 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_19_4 d11_19_4_4_115
checked k11_19_4_4_115 : b11_19_4_4_115
theorem c11_19_4_4_115 : ∀ e ∈ d11_19_4_4_115, e.Ok 4 10 4 m11_19_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_19_4_4_115

def b11_18_5_4_0 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_5 d11_18_5_4_0
checked k11_18_5_4_0 : b11_18_5_4_0
theorem c11_18_5_4_0 : ∀ e ∈ d11_18_5_4_0, e.Ok 4 10 4 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_4_0

def b11_18_5_4_2 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_5 d11_18_5_4_2
checked k11_18_5_4_2 : b11_18_5_4_2
theorem c11_18_5_4_2 : ∀ e ∈ d11_18_5_4_2, e.Ok 4 10 4 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_4_2

def b11_18_5_4_4 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_5 d11_18_5_4_4
checked k11_18_5_4_4 : b11_18_5_4_4
theorem c11_18_5_4_4 : ∀ e ∈ d11_18_5_4_4, e.Ok 4 10 4 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_4_4

def b11_18_5_4_6 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_5 d11_18_5_4_6
checked k11_18_5_4_6 : b11_18_5_4_6
theorem c11_18_5_4_6 : ∀ e ∈ d11_18_5_4_6, e.Ok 4 10 4 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_4_6

def b11_18_5_4_8 : Bool := Fast.all (Fast.refute 4 11) 10 4 m11_18_5 d11_18_5_4_8
checked k11_18_5_4_8 : b11_18_5_4_8
theorem c11_18_5_4_8 : ∀ e ∈ d11_18_5_4_8, e.Ok 4 10 4 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_4_8

def b9_11_3_3_1 : Bool := Fast.all (Fast.refute 4 9) 8 3 m9_11_3 d9_11_3_3_1
checked k9_11_3_3_1 : b9_11_3_3_1
theorem c9_11_3_3_1 : ∀ e ∈ d9_11_3_3_1, e.Ok 4 8 3 m9_11_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_11_3_3_1

def b9_12_3_3_1 : Bool := Fast.all (Fast.refute 4 9) 8 3 m9_12_3 d9_12_3_3_1
checked k9_12_3_3_1 : b9_12_3_3_1
theorem c9_12_3_3_1 : ∀ e ∈ d9_12_3_3_1, e.Ok 4 8 3 m9_12_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_12_3_3_1

def b9_11_4_3_1 : Bool := Fast.all (Fast.refute 4 9) 8 3 m9_11_4 d9_11_4_3_1
checked k9_11_4_3_1 : b9_11_4_3_1
theorem c9_11_4_3_1 : ∀ e ∈ d9_11_4_3_1, e.Ok 4 8 3 m9_11_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_11_4_3_1

def b10_14_4_3_1 : Bool := Fast.all (Fast.refute 4 10) 9 3 m10_14_4 d10_14_4_3_1
checked k10_14_4_3_1 : b10_14_4_3_1
theorem c10_14_4_3_1 : ∀ e ∈ d10_14_4_3_1, e.Ok 4 9 3 m10_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_14_4_3_1

def b10_15_4_3_1 : Bool := Fast.all (Fast.refute 4 10) 9 3 m10_15_4 d10_15_4_3_1
checked k10_15_4_3_1 : b10_15_4_3_1
theorem c10_15_4_3_1 : ∀ e ∈ d10_15_4_3_1, e.Ok 4 9 3 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_3_1

def b10_13_5_3_0 : Bool := Fast.all (Fast.refute 4 10) 9 3 m10_13_5 d10_13_5_3_0
checked k10_13_5_3_0 : b10_13_5_3_0
theorem c10_13_5_3_0 : ∀ e ∈ d10_13_5_3_0, e.Ok 4 9 3 m10_13_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_13_5_3_0

def b10_14_4_4_1 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_14_4 d10_14_4_4_1
checked k10_14_4_4_1 : b10_14_4_4_1
theorem c10_14_4_4_1 : ∀ e ∈ d10_14_4_4_1, e.Ok 4 9 4 m10_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_14_4_4_1

def b10_14_4_4_3 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_14_4 d10_14_4_4_3
checked k10_14_4_4_3 : b10_14_4_4_3
theorem c10_14_4_4_3 : ∀ e ∈ d10_14_4_4_3, e.Ok 4 9 4 m10_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_14_4_4_3

def b10_15_4_4_1 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_1
checked k10_15_4_4_1 : b10_15_4_4_1
theorem c10_15_4_4_1 : ∀ e ∈ d10_15_4_4_1, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_1

def b10_15_4_4_3 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_3
checked k10_15_4_4_3 : b10_15_4_4_3
theorem c10_15_4_4_3 : ∀ e ∈ d10_15_4_4_3, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_3

def b10_15_4_4_5 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_5
checked k10_15_4_4_5 : b10_15_4_4_5
theorem c10_15_4_4_5 : ∀ e ∈ d10_15_4_4_5, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_5

def b10_15_4_4_7 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_7
checked k10_15_4_4_7 : b10_15_4_4_7
theorem c10_15_4_4_7 : ∀ e ∈ d10_15_4_4_7, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_7

def b10_15_4_4_9 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_9
checked k10_15_4_4_9 : b10_15_4_4_9
theorem c10_15_4_4_9 : ∀ e ∈ d10_15_4_4_9, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_9

def b10_15_4_4_12 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_12
checked k10_15_4_4_12 : b10_15_4_4_12
theorem c10_15_4_4_12 : ∀ e ∈ d10_15_4_4_12, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_12

def b10_15_4_4_15 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_15
checked k10_15_4_4_15 : b10_15_4_4_15
theorem c10_15_4_4_15 : ∀ e ∈ d10_15_4_4_15, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_15

def b10_15_4_4_18 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_18
checked k10_15_4_4_18 : b10_15_4_4_18
theorem c10_15_4_4_18 : ∀ e ∈ d10_15_4_4_18, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_18

def b10_15_4_4_21 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_21
checked k10_15_4_4_21 : b10_15_4_4_21
theorem c10_15_4_4_21 : ∀ e ∈ d10_15_4_4_21, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_21

def b10_15_4_4_24 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_15_4 d10_15_4_4_24
checked k10_15_4_4_24 : b10_15_4_4_24
theorem c10_15_4_4_24 : ∀ e ∈ d10_15_4_4_24, e.Ok 4 9 4 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_4_24

def b12_23_11_5_0 : Bool := Fast.all (Fast.refute 4 12) 11 5 m12_23_11 d12_23_11_5_0
checked k12_23_11_5_0 : b12_23_11_5_0
theorem c12_23_11_5_0 : ∀ e ∈ d12_23_11_5_0, e.Ok 4 11 5 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_5_0

def b12_23_11_5_3 : Bool := Fast.all (Fast.refute 4 12) 11 5 m12_23_11 d12_23_11_5_3
checked k12_23_11_5_3 : b12_23_11_5_3
theorem c12_23_11_5_3 : ∀ e ∈ d12_23_11_5_3, e.Ok 4 11 5 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_5_3

def b12_23_11_4_2 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_2
checked k12_23_11_4_2 : b12_23_11_4_2
theorem c12_23_11_4_2 : ∀ e ∈ d12_23_11_4_2, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_2

def b12_23_11_4_5 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_5
checked k12_23_11_4_5 : b12_23_11_4_5
theorem c12_23_11_4_5 : ∀ e ∈ d12_23_11_4_5, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_5

def b12_23_11_4_8 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_8
checked k12_23_11_4_8 : b12_23_11_4_8
theorem c12_23_11_4_8 : ∀ e ∈ d12_23_11_4_8, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_8

def b12_23_11_4_11 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_11
checked k12_23_11_4_11 : b12_23_11_4_11
theorem c12_23_11_4_11 : ∀ e ∈ d12_23_11_4_11, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_11

def b12_23_11_4_14 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_14
checked k12_23_11_4_14 : b12_23_11_4_14
theorem c12_23_11_4_14 : ∀ e ∈ d12_23_11_4_14, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_14

def b12_23_11_4_17 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_17
checked k12_23_11_4_17 : b12_23_11_4_17
theorem c12_23_11_4_17 : ∀ e ∈ d12_23_11_4_17, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_17

def b12_23_11_4_20 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_20
checked k12_23_11_4_20 : b12_23_11_4_20
theorem c12_23_11_4_20 : ∀ e ∈ d12_23_11_4_20, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_20

def b12_23_11_4_23 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_23
checked k12_23_11_4_23 : b12_23_11_4_23
theorem c12_23_11_4_23 : ∀ e ∈ d12_23_11_4_23, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_23

def b9_10_3_3_0 : Bool := Fast.all (Fast.refute 4 9) 8 3 m9_10_3 d9_10_3_3_0
checked k9_10_3_3_0 : b9_10_3_3_0
theorem c9_10_3_3_0 : ∀ e ∈ d9_10_3_3_0, e.Ok 4 8 3 m9_10_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_10_3_3_0

def b11_18_5_5_1 : Bool := Fast.all (Fast.refute 4 11) 10 5 m11_18_5 d11_18_5_5_1
checked k11_18_5_5_1 : b11_18_5_5_1
theorem c11_18_5_5_1 : ∀ e ∈ d11_18_5_5_1, e.Ok 4 10 5 m11_18_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 11) k11_18_5_5_1

def b8_9_3_3_0 : Bool := Fast.all (Fast.refute 4 8) 7 3 m8_9_3 d8_9_3_3_0
checked k8_9_3_3_0 : b8_9_3_3_0
theorem c8_9_3_3_0 : ∀ e ∈ d8_9_3_3_0, e.Ok 4 7 3 m8_9_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_9_3_3_0

def e9_12_3 : Bool := kills4 9 q9_12_3.flatten && parts4 m9_12_3.flatten l9_12_3.flatten q9_12_3.flatten
checked f9_12_3 : e9_12_3

def b10_14_4_4_4 : Bool := Fast.all (Fast.refute 4 10) 9 4 m10_14_4 d10_14_4_4_4
checked k10_14_4_4_4 : b10_14_4_4_4
theorem c10_14_4_4_4 : ∀ e ∈ d10_14_4_4_4, e.Ok 4 9 4 m10_14_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_14_4_4_4

def b12_23_11_4_24 : Bool := Fast.all (Fast.refute 4 12) 11 4 m12_23_11 d12_23_11_4_24
checked k12_23_11_4_24 : b12_23_11_4_24
theorem c12_23_11_4_24 : ∀ e ∈ d12_23_11_4_24, e.Ok 4 11 4 m12_23_11.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 12) k12_23_11_4_24

def b8_8_3_3_0 : Bool := Fast.all (Fast.refute 4 8) 7 3 m8_8_3 d8_8_3_3_0
checked k8_8_3_3_0 : b8_8_3_3_0
theorem c8_8_3_3_0 : ∀ e ∈ d8_8_3_3_0, e.Ok 4 7 3 m8_8_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_8_3_3_0

def e7_6_2 : Bool := kills4 7 q7_6_2.flatten && parts4 m7_6_2.flatten l7_6_2.flatten q7_6_2.flatten
checked f7_6_2 : e7_6_2

def e8_5_4 : Bool := kills4 8 q8_5_4.flatten && parts4 m8_5_4.flatten l8_5_4.flatten q8_5_4.flatten
checked f8_5_4 : e8_5_4

def e9_8_5 : Bool := kills4 9 q9_8_5.flatten && parts4 m9_8_5.flatten l9_8_5.flatten q9_8_5.flatten
checked f9_8_5 : e9_8_5

def b9_9_4_3_0 : Bool := Fast.all (Fast.refute 4 9) 8 3 m9_9_4 d9_9_4_3_0
checked k9_9_4_3_0 : b9_9_4_3_0
theorem c9_9_4_3_0 : ∀ e ∈ d9_9_4_3_0, e.Ok 4 8 3 m9_9_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_9_4_3_0

def b8_7_4_3_0 : Bool := Fast.all (Fast.refute 4 8) 7 3 m8_7_4 d8_7_4_3_0
checked k8_7_4_3_0 : b8_7_4_3_0
theorem c8_7_4_3_0 : ∀ e ∈ d8_7_4_3_0, e.Ok 4 7 3 m8_7_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_7_4_3_0

def a10_15_4_3 : Bool := Fast.names d10_15_4_3 l9_12_3.flatten
checked h10_15_4_3 : a10_15_4_3
theorem n10_15_4_3 : d10_15_4_3.map Entry.graph = l9_12_3.flatten := Fast.names_sound h10_15_4_3

def b10_15_4_3_3 : Bool := Fast.all (Fast.refute 4 10) 9 3 m10_15_4 d10_15_4_3_3
checked k10_15_4_3_3 : b10_15_4_3_3
theorem c10_15_4_3_3 : ∀ e ∈ d10_15_4_3_3, e.Ok 4 9 3 m10_15_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 10) k10_15_4_3_3

def a10_14_4_4 : Bool := Fast.names d10_14_4_4 l9_10_4.flatten
checked h10_14_4_4 : a10_14_4_4
theorem n10_14_4_4 : d10_14_4_4.map Entry.graph = l9_10_4.flatten := Fast.names_sound h10_14_4_4

def b8_7_2_2_0 : Bool := Fast.all (Fast.refute 4 8) 7 2 m8_7_2 d8_7_2_2_0
checked k8_7_2_2_0 : b8_7_2_2_0
theorem c8_7_2_2_0 : ∀ e ∈ d8_7_2_2_0, e.Ok 4 7 2 m8_7_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_7_2_2_0

def a9_11_4_4 : Bool := Fast.names d9_11_4_4 l8_7_4.flatten
checked h9_11_4_4 : a9_11_4_4
theorem n9_11_4_4 : d9_11_4_4.map Entry.graph = l8_7_4.flatten := Fast.names_sound h9_11_4_4

def b8_6_4_2_0 : Bool := Fast.all (Fast.refute 4 8) 7 2 m8_6_4 d8_6_4_2_0
checked k8_6_4_2_0 : b8_6_4_2_0
theorem c8_6_4_2_0 : ∀ e ∈ d8_6_4_2_0, e.Ok 4 7 2 m8_6_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_6_4_2_0

def b8_6_2_2_0 : Bool := Fast.all (Fast.refute 4 8) 7 2 m8_6_2 d8_6_2_2_0
checked k8_6_2_2_0 : b8_6_2_2_0
theorem c8_6_2_2_0 : ∀ e ∈ d8_6_2_2_0, e.Ok 4 7 2 m8_6_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_6_2_2_0

def b7_6_2_2_0 : Bool := Fast.all (Fast.refute 4 7) 6 2 m7_6_2 d7_6_2_2_0
checked k7_6_2_2_0 : b7_6_2_2_0
theorem c7_6_2_2_0 : ∀ e ∈ d7_6_2_2_0, e.Ok 4 6 2 m7_6_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_6_2_2_0

def b8_6_4_3_0 : Bool := Fast.all (Fast.refute 4 8) 7 3 m8_6_4 d8_6_4_3_0
checked k8_6_4_3_0 : b8_6_4_3_0
theorem c8_6_4_3_0 : ∀ e ∈ d8_6_4_3_0, e.Ok 4 7 3 m8_6_4.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_6_4_3_0

def b9_8_5_4_0 : Bool := Fast.all (Fast.refute 4 9) 8 4 m9_8_5 d9_8_5_4_0
checked k9_8_5_4_0 : b9_8_5_4_0
theorem c9_8_5_4_0 : ∀ e ∈ d9_8_5_4_0, e.Ok 4 8 4 m9_8_5.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 9) k9_8_5_4_0

def a8_8_3_3 : Bool := Fast.names d8_8_3_3 m7_5_3.flatten
checked h8_8_3_3 : a8_8_3_3
theorem n8_8_3_3 : d8_8_3_3.map Entry.graph = m7_5_3.flatten := Fast.names_sound h8_8_3_3

def b8_5_3_2_0 : Bool := Fast.all (Fast.refute 4 8) 7 2 m8_5_3 d8_5_3_2_0
checked k8_5_3_2_0 : b8_5_3_2_0
theorem c8_5_3_2_0 : ∀ e ∈ d8_5_3_2_0, e.Ok 4 7 2 m8_5_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 8) k8_5_3_2_0

def a11_18_5_5 : Bool := Fast.names d11_18_5_5 l10_13_5.flatten
checked h11_18_5_5 : a11_18_5_5
theorem n11_18_5_5 : d11_18_5_5.map Entry.graph = l10_13_5.flatten := Fast.names_sound h11_18_5_5

def b7_4_2_2_0 : Bool := Fast.all (Fast.refute 4 7) 6 2 m7_4_2 d7_4_2_2_0
checked k7_4_2_2_0 : b7_4_2_2_0
theorem c7_4_2_2_0 : ∀ e ∈ d7_4_2_2_0, e.Ok 4 6 2 m7_4_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_4_2_2_0

def a8_7_4_2 : Bool := Fast.names d8_7_4_2 m7_5_2.flatten
checked h8_7_4_2 : a8_7_4_2
theorem n8_7_4_2 : d8_7_4_2.map Entry.graph = m7_5_2.flatten := Fast.names_sound h8_7_4_2

def a7_6_2_2 : Bool := Fast.names d7_6_2_2 m6_4_2.flatten
checked h7_6_2_2 : a7_6_2_2
theorem n7_6_2_2 : d7_6_2_2.map Entry.graph = m6_4_2.flatten := Fast.names_sound h7_6_2_2

def a8_8_3_2 : Bool := Fast.names d8_8_3_2 l7_6_2.flatten
checked h8_8_3_2 : a8_8_3_2
theorem n8_8_3_2 : d8_8_3_2.map Entry.graph = l7_6_2.flatten := Fast.names_sound h8_8_3_2

def a7_5_3_2 : Bool := Fast.names d7_5_3_2 m6_3_2.flatten
checked h7_5_3_2 : a7_5_3_2
theorem n7_5_3_2 : d7_5_3_2.map Entry.graph = m6_3_2.flatten := Fast.names_sound h7_5_3_2

def a8_6_3_2 : Bool := Fast.names d8_6_3_2 m7_4_2.flatten
checked h8_6_3_2 : a8_6_3_2
theorem n8_6_3_2 : d8_6_3_2.map Entry.graph = m7_4_2.flatten := Fast.names_sound h8_6_3_2

def b6_4_2_2_0 : Bool := Fast.all (Fast.refute 4 6) 5 2 m6_4_2 d6_4_2_2_0
checked k6_4_2_2_0 : b6_4_2_2_0
theorem c6_4_2_2_0 : ∀ e ∈ d6_4_2_2_0, e.Ok 4 5 2 m6_4_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_4_2_2_0

def a9_9_4_2 : Bool := Fast.names d9_9_4_2 l8_7_2.flatten
checked h9_9_4_2 : a9_9_4_2
theorem n9_9_4_2 : d9_9_4_2.map Entry.graph = l8_7_2.flatten := Fast.names_sound h9_9_4_2

def a8_6_4_3 : Bool := Fast.names d8_6_4_3 m7_3_3.flatten
checked h8_6_4_3 : a8_6_4_3
theorem n8_6_4_3 : d8_6_4_3.map Entry.graph = m7_3_3.flatten := Fast.names_sound h8_6_4_3

def a8_5_4_2 : Bool := Fast.names d8_5_4_2 m7_3_2.flatten
checked h8_5_4_2 : a8_5_4_2
theorem n8_5_4_2 : d8_5_4_2.map Entry.graph = m7_3_2.flatten := Fast.names_sound h8_5_4_2

def b7_3_3_2_0 : Bool := Fast.all (Fast.refute 4 7) 6 2 m7_3_3 d7_3_3_2_0
checked k7_3_3_2_0 : b7_3_3_2_0
theorem c7_3_3_2_0 : ∀ e ∈ d7_3_3_2_0, e.Ok 4 6 2 m7_3_3.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_3_2_0

def a5_2_2_1 : Bool := Fast.names d5_2_2_1 m4_1_1.flatten
checked h5_2_2_1 : a5_2_2_1
theorem n5_2_2_1 : d5_2_2_1.map Entry.graph = m4_1_1.flatten := Fast.names_sound h5_2_2_1

def a5_2_1_1 : Bool := Fast.names d5_2_1_1 m4_1_1.flatten
checked h5_2_1_1 : a5_2_1_1
theorem n5_2_1_1 : d5_2_1_1.map Entry.graph = m4_1_1.flatten := Fast.names_sound h5_2_1_1

def a6_3_2_2 : Bool := Fast.names d6_3_2_2 m5_1_1.flatten
checked h6_3_2_2 : a6_3_2_2
theorem n6_3_2_2 : d6_3_2_2.map Entry.graph = m5_1_1.flatten := Fast.names_sound h6_3_2_2

def a6_1_1_1 : Bool := Fast.names d6_1_1_1 m5_0_0.flatten
checked h6_1_1_1 : a6_1_1_1
theorem n6_1_1_1 : d6_1_1_1.map Entry.graph = m5_0_0.flatten := Fast.names_sound h6_1_1_1

def a7_3_3_1 : Bool := Fast.names d7_3_3_1 m6_2_1.flatten
checked h7_3_3_1 : a7_3_3_1
theorem n7_3_3_1 : d7_3_3_1.map Entry.graph = m6_2_1.flatten := Fast.names_sound h7_3_3_1

def a6_3_3_2 : Bool := Fast.names d6_3_3_2 m5_1_1.flatten
checked h6_3_3_2 : a6_3_3_2
theorem n6_3_3_2 : d6_3_3_2.map Entry.graph = m5_1_1.flatten := Fast.names_sound h6_3_3_2

def a7_3_2_2 : Bool := Fast.names d7_3_2_2 m6_1_1.flatten
checked h7_3_2_2 : a7_3_2_2
theorem n7_3_2_2 : d7_3_2_2.map Entry.graph = m6_1_1.flatten := Fast.names_sound h7_3_2_2

def a9_8_5_4 : Bool := Fast.names d9_8_5_4 m8_4_4.flatten
checked h9_8_5_4 : a9_8_5_4
theorem n9_8_5_4 : d9_8_5_4.map Entry.graph = m8_4_4.flatten := Fast.names_sound h9_8_5_4

def b6_2_2_2_0 : Bool := Fast.all (Fast.refute 4 6) 5 2 m6_2_2 d6_2_2_2_0
checked k6_2_2_2_0 : b6_2_2_2_0
theorem c6_2_2_2_0 : ∀ e ∈ d6_2_2_2_0, e.Ok 4 5 2 m6_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_2_2_2_0

def a9_9_4_4 : Bool := Fast.names d9_9_4_4 l8_5_4.flatten
checked h9_9_4_4 : a9_9_4_4
theorem n9_9_4_4 : d9_9_4_4.map Entry.graph = l8_5_4.flatten := Fast.names_sound h9_9_4_4

def b5_2_2_2_0 : Bool := Fast.all (Fast.refute 4 5) 4 2 m5_2_2 d5_2_2_2_0
checked k5_2_2_2_0 : b5_2_2_2_0
theorem c5_2_2_2_0 : ∀ e ∈ d5_2_2_2_0, e.Ok 4 4 2 m5_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 5) k5_2_2_2_0

def b7_3_2_1_0 : Bool := Fast.all (Fast.refute 4 7) 6 1 m7_3_2 d7_3_2_1_0
checked k7_3_2_1_0 : b7_3_2_1_0
theorem c7_3_2_1_0 : ∀ e ∈ d7_3_2_1_0, e.Ok 4 6 1 m7_3_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 7) k7_3_2_1_0

def b6_1_1_1_0 : Bool := Fast.all (Fast.refute 4 6) 5 1 m6_1_1 d6_1_1_1_0
checked k6_1_1_1_0 : b6_1_1_1_0
theorem c6_1_1_1_0 : ∀ e ∈ d6_1_1_1_0, e.Ok 4 5 1 m6_1_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 6) k6_1_1_1_0

def b5_2_2_1_0 : Bool := Fast.all (Fast.refute 4 5) 4 1 m5_2_2 d5_2_2_1_0
checked k5_2_2_1_0 : b5_2_2_1_0
theorem c5_2_2_1_0 : ∀ e ∈ d5_2_2_1_0, e.Ok 4 4 1 m5_2_2.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 5) k5_2_2_1_0

def b5_1_1_1_0 : Bool := Fast.all (Fast.refute 4 5) 4 1 m5_1_1 d5_1_1_1_0
checked k5_1_1_1_0 : b5_1_1_1_0
theorem c5_1_1_1_0 : ∀ e ∈ d5_1_1_1_0, e.Ok 4 4 1 m5_1_1.flatten :=
  Fast.all_sound (Fast.refute_sound (by decide) 5) k5_1_1_1_0


end ContactProofs.Enum.S4_12
