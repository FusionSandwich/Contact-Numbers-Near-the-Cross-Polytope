/- SPDX-License-Identifier: LicenseRef-MITNC-1.0 -/
import ContactProofs.Search.Kill
import ContactProofs.Search.Data.S6

/-! # The graphs with thirteen labels are not realized -/

set_option maxRecDepth 20000
namespace ContactProofs.Search

def plan0 : Plan := ⟨5,[0,1,2,4,8,3,5,6,7,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0 181818
  (.pair 2 0) (.cut 3 0 181818 (.pair 3 0) (.cut 4 0 181818 (.pair 4 2) (.cut 5 0 181818 (.pair 5
  3) (.cut 6 0 181818 (.pair 6 3) (.cut 7 0 181818 (.pair 7 3) (.cut 1 3 583472 (.cut 2 2 583472
  (.cut 3 1 583472 (.cut 4 4 583472 (.cut 4 5 583472 (.cut 5 3 583472 (.cut 5 5 583472 (.cut 6 2
  583472 (.cut 6 5 583472 (.cut 7 2 583472 (.cut 7 3 583472 (.cut 7 4 583472 (.cut 7 5 583472
  (.cut 0 4 600001 (.cut 0 0 181818 (.pair 1 0) (.cut 7 0 640909 (.cut 3 0 312056 (.pair 7 3)
  (.cut 0 0 640911 (.cut 1 0 640911 (.cut 2 0 640911 (.cut 4 0 640911 (.cut 5 0 640911 (.cut 6 0
  640911 (.cut 1 3 394616 (.site 1) (.cut 2 2 394616 (.site 2) (.cut 0 4 394616 (.site 0) (.cut 1
  0 312055 (.pair 1 0) (.cut 3 0 640913 (.cut 3 1 394615 (.site 3) (.cut 0 0 312055 (.pair 1 0)
  (.cut 2 0 312055 (.pair 2 0) (.cut 4 0 312055 (.pair 4 2) (.cut 7 0 312054 (.pair 7 3) (.cut 5 0
  312054 (.pair 5 3) (.cut 6 0 312054 (.pair 6 3) (.cut 4 4 260055 (.cut 5 3 260056 (.cut 6 2
  260056 (.cut 7 4 260056 (.cut 7 3 260056 (.cut 7 2 260056 (.cut 4 5 181853 (.site 4) (.cut 5 5
  181852 (.site 5) (.cut 5 0 534937 (.cut 4 0 534939 (.cut 2 0 373874 (.pair 4 2) (.cut 3 0 534940
  (.cut 0 0 534940 (.cut 1 0 534940 (.cut 6 0 534940 (.cut 7 0 534940 (.cut 5 0 373873 (.pair 5 3)
  (.cut 4 0 446488 (.cut 2 0 534942 (.cut 2 0 447940 (.pair 4 2) (.cut 5 0 446489 (.cut 7 5 291736
  (.cut 3 0 447939 (.pair 5 3) (.pair 3 2)) (.cut 7 0 393041 (.cut 3 0 508852 (.pair 7 3) (.pair 3
  2)) (.pair 7 5))) (.pair 5 2))) (.pair 5 2)) (.pair 5 4))) (.pair 7 2)) (.pair 6 2)) (.pair 2
  1)) (.pair 2 0)) (.pair 3 2))) (.pair 5 4)) (.pair 5 4)))) (.pair 7 2)) (.pair 7 1)) (.pair 7
  0)) (.pair 6 2)) (.pair 5 1)) (.pair 4 0))))))))) (.pair 3 1)))))) (.pair 6 3)) (.pair 5 3))
  (.pair 4 3)) (.pair 3 2)) (.pair 3 1)) (.pair 3 0))) (.cut 0 0 312057 (.cut 1 0 312057 (.pair 1
  0) (.pair 7 1)) (.pair 7 0)))) (.site 0)) (.site 7)) (.site 7)) (.site 7)) (.site 7)) (.site 6))
  (.site 6)) (.site 5)) (.site 5)) (.site 4)) (.site 4)) (.site 3)) (.site 2)) (.site 1))))))))⟩
def plan1 : Plan := ⟨5,[1,2,3,5,8,0,4,6,7,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0 181818
  (.pair 2 0) (.cut 3 0 181818 (.pair 3 1) (.cut 4 0 181818 (.pair 4 0) (.cut 5 0 181818 (.pair 5
  0) (.cut 6 0 181818 (.pair 6 0) (.cut 7 0 181818 (.pair 7 3) (.cut 1 4 583472 (.cut 2 3 583472
  (.cut 3 1 583472 (.cut 3 2 583472 (.cut 4 4 583472 (.cut 4 5 583472 (.cut 5 2 583472 (.cut 5 5
  583472 (.cut 6 2 583472 (.cut 6 3 583472 (.cut 6 4 583472 (.cut 6 5 583472 (.cut 7 3 583472
  (.cut 7 5 583472 (.cut 0 1 600001 (.cut 0 0 181818 (.pair 1 0) (.cut 7 0 640909 (.cut 3 0 312056
  (.pair 7 3) (.cut 0 0 640911 (.cut 1 0 640911 (.cut 2 0 640911 (.cut 4 0 640911 (.cut 1 4 394616
  (.site 1) (.cut 2 3 394616 (.site 2) (.cut 1 0 312055 (.pair 1 0) (.cut 3 0 640913 (.cut 2 0
  312055 (.pair 2 0) (.cut 4 0 312055 (.pair 4 0) (.cut 7 0 312054 (.pair 7 3) (.cut 4 4 260055
  (.cut 7 3 260056 (.cut 7 5 181854 (.site 7) (.cut 4 5 181853 (.site 4) (.cut 4 0 534938 (.cut 0
  0 373875 (.pair 4 0) (.cut 3 0 534939 (.cut 7 0 373874 (.pair 7 3) (.cut 4 0 446486 (.cut 0 0
  447942 (.pair 4 0) (.cut 7 0 446487 (.cut 3 0 447941 (.pair 7 3) (.pair 3 0)) (.pair 7 0)))
  (.pair 7 4))) (.pair 3 0))) (.pair 7 4)))) (.pair 7 2)) (.pair 4 1))))) (.pair 3 1))))) (.pair 4
  3)) (.pair 3 2)) (.pair 3 1)) (.pair 3 0))) (.cut 0 0 312057 (.cut 1 0 312057 (.pair 1 0) (.pair
  7 1)) (.pair 7 0)))) (.site 0)) (.site 7)) (.site 7)) (.site 6)) (.site 6)) (.site 6)) (.site
  6)) (.site 5)) (.site 5)) (.site 4)) (.site 4)) (.site 3)) (.site 3)) (.site 2)) (.site
  1))))))))⟩
def plan2 : Plan := ⟨5,[0,2,4,6,8,1,3,5,7,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0 181818
  (.pair 2 0) (.cut 3 0 181818 (.pair 3 1) (.cut 4 0 181818 (.pair 4 0) (.cut 5 0 181818 (.pair 5
  0) (.cut 6 0 181818 (.pair 6 3) (.cut 7 0 181818 (.pair 7 3) (.cut 1 3 583472 (.cut 2 2 583472
  (.cut 3 1 583472 (.cut 4 3 583472 (.cut 4 5 583472 (.cut 5 2 583472 (.cut 5 5 583472 (.cut 6 4
  583472 (.cut 6 5 583472 (.cut 7 2 583472 (.cut 7 3 583472 (.cut 7 4 583472 (.cut 7 5 583472
  (.cut 0 1 600001 (.cut 0 4 600001 (.cut 0 0 181818 (.pair 1 0) (.cut 7 0 640909 (.cut 3 0 312056
  (.pair 7 3) (.cut 0 0 640911 (.cut 1 0 640911 (.cut 2 0 640911 (.cut 4 0 640911 (.cut 5 0 640911
  (.cut 6 0 640911 (.cut 1 3 394616 (.site 1) (.cut 2 2 394616 (.site 2) (.cut 1 0 312055 (.pair 1
  0) (.cut 3 0 640913 (.cut 3 1 394615 (.site 3) (.cut 0 0 312055 (.pair 1 0) (.cut 2 0 312055
  (.pair 2 0) (.cut 4 0 312055 (.pair 4 0) (.cut 5 0 312055 (.pair 5 0) (.cut 7 0 312054 (.pair 7
  3) (.cut 6 0 312054 (.pair 6 3) (.cut 0 1 260055 (.cut 4 3 260055 (.cut 5 2 260055 (.cut 7 3
  260056 (.cut 7 2 260056 (.cut 4 5 181853 (.site 4) (.cut 5 5 181853 (.site 5) (.cut 5 0 534937
  (.cut 4 0 534937 (.cut 0 0 373875 (.pair 4 0) (.cut 3 0 534939 (.cut 1 0 534939 (.cut 2 0 534939
  (.cut 6 0 534939 (.cut 7 0 534939 (.cut 6 0 373874 (.pair 6 3) (.cut 0 0 534940 (.cut 7 0 373874
  (.pair 7 3) (.cut 2 0 373874 (.pair 2 1) (.cut 1 0 373874 (.pair 2 1) (.cut 4 0 373873 (.pair 4
  0) (.cut 5 0 446488 (.cut 0 4 300000 (.cut 0 0 485719 (.site 0) (.cut 1 0 411761 (.cut 3 0
  485718 (.pair 3 1) (.pair 3 0)) (.pair 1 0))) (.cut 0 0 447940 (.pair 5 0) (.cut 1 0 446489
  (.cut 3 0 447939 (.pair 3 1) (.pair 3 0)) (.pair 1 0)))) (.pair 5 4)))))) (.pair 6 0))) (.pair 7
  0)) (.pair 6 0)) (.pair 2 0)) (.pair 1 0)) (.pair 3 0))) (.pair 5 4)) (.pair 5 4)))) (.pair 7
  2)) (.pair 7 1)) (.pair 5 2)) (.pair 4 1)) (.pair 3 0))))))))) (.pair 3 1))))) (.pair 6 3))
  (.pair 5 3)) (.pair 4 3)) (.pair 3 2)) (.pair 3 1)) (.pair 3 0))) (.cut 0 0 312057 (.cut 1 0
  312057 (.pair 1 0) (.pair 7 1)) (.pair 7 0)))) (.site 0)) (.site 0)) (.site 7)) (.site 7))
  (.site 7)) (.site 7)) (.site 6)) (.site 6)) (.site 5)) (.site 5)) (.site 4)) (.site 4)) (.site
  3)) (.site 2)) (.site 1))))))))⟩
def plan3 : Plan := ⟨5,[0,1,2,3,8,4,5,6,7,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0 181818
  (.pair 2 0) (.cut 3 0 181818 (.pair 3 0) (.cut 4 0 181818 (.pair 4 2) (.cut 5 0 181818 (.pair 5
  3) (.cut 6 0 181818 (.pair 6 3) (.cut 7 0 181818 (.pair 7 2) (.cut 1 3 583472 (.cut 2 2 583472
  (.cut 3 1 583472 (.cut 3 2 583472 (.cut 4 5 583472 (.cut 5 4 583472 (.cut 5 5 583472 (.cut 6 3
  583472 (.cut 6 5 583472 (.cut 7 1 583472 (.cut 7 3 583472 (.cut 7 4 583472 (.cut 7 5 583472
  (.cut 0 4 600001 (.cut 0 0 181818 (.pair 1 0) (.cut 7 0 640909 (.cut 2 0 312056 (.pair 7 2)
  (.cut 0 0 640911 (.cut 1 0 640911 (.cut 3 0 640911 (.cut 4 0 640911 (.cut 4 5 394616 (.site 4)
  (.cut 0 4 394616 (.site 0) (.cut 1 0 312055 (.pair 1 0) (.cut 2 0 640913 (.cut 0 0 312055 (.pair
  1 0) (.cut 5 0 312055 (.pair 5 3) (.cut 4 0 312054 (.pair 4 2) (.cut 5 4 260055 (.cut 5 5 260056
  (.cut 5 0 543171 (.site 5) (.cut 2 0 368209 (.cut 0 0 368209 (.pair 2 0) (.pair 5 0)) (.pair 5
  2))) (.pair 5 4)) (.pair 5 0))))) (.pair 2 1))))) (.pair 4 2)) (.pair 3 2)) (.pair 2 1)) (.pair
  2 0))) (.cut 0 0 312057 (.cut 1 0 312057 (.pair 1 0) (.pair 7 1)) (.pair 7 0)))) (.site 0))
  (.site 7)) (.site 7)) (.site 7)) (.site 7)) (.site 6)) (.site 6)) (.site 5)) (.site 5)) (.site
  4)) (.site 3)) (.site 3)) (.site 2)) (.site 1))))))))⟩
def plan4 : Plan := ⟨6,[0,1,2,3,4,5,6,7,8,9,10,11,12],.cut 1 2 583334 (.cut 1 6 583334 (.cut 0 6
  285713 (.pair 1 0) (.cut 2 2 285713 (.pair 2 1) (.cut 2 4 416668 (.cut 0 4 399998 (.pair 2 0)
  (.cut 0 3 37886 (.pair 3 0) (.site 0))) (.site 2)))) (.site 1)) (.site 1)⟩
def plan5 : Plan := ⟨5,[0,1,2,3,8,4,5,6,7,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0 181818
  (.pair 2 0) (.cut 3 0 181818 (.pair 3 0) (.cut 4 0 181818 (.pair 4 2) (.cut 5 0 181818 (.pair 5
  3) (.cut 6 0 181818 (.pair 6 3) (.cut 7 0 181818 (.pair 7 2) (.cut 1 3 583472 (.cut 2 2 583472
  (.cut 3 1 583472 (.cut 4 5 583472 (.cut 5 4 583472 (.cut 5 5 583472 (.cut 6 2 583472 (.cut 6 3
  583472 (.cut 6 5 583472 (.cut 7 1 583472 (.cut 7 3 583472 (.cut 7 4 583472 (.cut 7 5 583472
  (.cut 0 4 600001 (.cut 0 0 181818 (.pair 1 0) (.cut 7 0 640909 (.cut 2 0 312056 (.pair 7 2)
  (.cut 0 0 640911 (.cut 1 0 640911 (.cut 3 0 640911 (.cut 4 0 640911 (.cut 4 5 394616 (.site 4)
  (.cut 0 4 394616 (.site 0) (.cut 1 0 312055 (.pair 1 0) (.cut 2 0 640913 (.cut 0 0 312055 (.pair
  1 0) (.cut 5 0 312055 (.pair 5 3) (.cut 4 0 312054 (.pair 4 2) (.cut 5 4 260055 (.cut 5 5 260056
  (.cut 5 0 543171 (.site 5) (.cut 2 0 368209 (.cut 0 0 368209 (.pair 2 0) (.pair 5 0)) (.pair 5
  2))) (.pair 5 4)) (.pair 5 0))))) (.pair 2 1))))) (.pair 4 2)) (.pair 3 2)) (.pair 2 1)) (.pair
  2 0))) (.cut 0 0 312057 (.cut 1 0 312057 (.pair 1 0) (.pair 7 1)) (.pair 7 0)))) (.site 0))
  (.site 7)) (.site 7)) (.site 7)) (.site 7)) (.site 6)) (.site 6)) (.site 6)) (.site 5)) (.site
  5)) (.site 4)) (.site 3)) (.site 2)) (.site 1))))))))⟩
def plan6 : Plan := ⟨5,[0,1,2,6,8,3,4,5,7,9,10,11,12],.cut 2 0 181818 (.pair 2 0) (.cut 3 0 181818
  (.pair 3 0) (.cut 4 0 181818 (.pair 4 0) (.cut 5 0 181818 (.pair 5 0) (.cut 1 0 181818 (.pair 5
  1) (.cut 6 0 181818 (.pair 6 0) (.cut 7 0 181818 (.pair 7 0) (.cut 1 5 583472 (.cut 2 4 583472
  (.cut 2 5 583472 (.cut 3 4 583472 (.cut 4 3 583472 (.cut 4 4 583472 (.cut 4 5 583472 (.cut 5 3
  583472 (.cut 6 2 583472 (.cut 6 4 583472 (.cut 6 5 583472 (.cut 7 2 583472 (.cut 0 1 600001
  (.cut 0 0 181818 (.pair 2 0) (.cut 7 0 640909 (.cut 0 0 312056 (.pair 7 0) (.cut 1 0 640911
  (.cut 3 0 640911 (.cut 1 5 394616 (.site 1) (.cut 3 4 394616 (.site 3) (.cut 1 0 312056 (.pair 7
  1) (.cut 0 0 640911 (.cut 2 0 312055 (.pair 2 0) (.cut 3 0 312055 (.pair 3 0) (.cut 2 5 260054
  (.cut 2 4 260055 (.cut 2 0 543174 (.site 2) (.cut 0 0 368207 (.cut 5 0 368207 (.pair 5 0) (.pair
  5 2)) (.pair 2 0))) (.pair 3 2)) (.pair 2 1)))) (.pair 1 0))))) (.pair 3 0)) (.pair 1 0))) (.cut
  0 0 312057 (.cut 2 0 312057 (.pair 2 0) (.pair 7 2)) (.pair 7 0)))) (.site 0)) (.site 7)) (.site
  6)) (.site 6)) (.site 6)) (.site 5)) (.site 4)) (.site 4)) (.site 4)) (.site 3)) (.site 2))
  (.site 2)) (.site 1))))))))⟩
def plan7 : Plan := ⟨5,[0,1,2,3,5,4,6,7,8,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0 181818
  (.pair 2 0) (.cut 3 0 181818 (.pair 3 0) (.cut 4 0 181818 (.pair 4 0) (.cut 5 0 181818 (.pair 5
  0) (.cut 7 0 181818 (.pair 7 2) (.cut 6 0 181818 (.pair 7 6) (.cut 1 5 583472 (.cut 2 4 583472
  (.cut 3 4 583472 (.cut 3 5 583472 (.cut 4 3 583472 (.cut 5 2 583472 (.cut 5 5 583472 (.cut 6 3
  583472 (.cut 6 5 583472 (.cut 7 2 583472 (.cut 0 1 600001 (.cut 0 0 181818 (.pair 1 0) (.cut 7 0
  640909 (.cut 2 0 312056 (.pair 7 2) (.cut 0 0 640911 (.cut 1 0 640911 (.cut 4 0 640911 (.cut 1 5
  394616 (.site 1) (.cut 4 3 394616 (.site 4) (.cut 4 0 312056 (.pair 7 4) (.cut 6 0 312056 (.pair
  7 6) (.cut 1 0 312055 (.pair 1 0) (.cut 6 3 260053 (.cut 6 5 260054 (.cut 6 0 543177 (.site 6)
  (.cut 2 0 368205 (.cut 4 0 368205 (.pair 4 2) (.pair 6 4)) (.pair 6 2))) (.pair 6 1)) (.pair 6
  4))))))) (.pair 4 2)) (.pair 2 1)) (.pair 2 0))) (.cut 0 0 312057 (.cut 1 0 312057 (.pair 1 0)
  (.pair 7 1)) (.pair 7 0)))) (.site 0)) (.site 7)) (.site 6)) (.site 6)) (.site 5)) (.site 5))
  (.site 4)) (.site 3)) (.site 3)) (.site 2)) (.site 1))))))))⟩
def plan8 : Plan := ⟨5,[0,1,2,3,5,4,6,7,8,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0 181818
  (.pair 2 0) (.cut 3 0 181818 (.pair 3 0) (.cut 4 0 181818 (.pair 4 0) (.cut 5 0 181818 (.pair 5
  0) (.cut 7 0 181818 (.pair 7 2) (.cut 6 0 181818 (.pair 7 6) (.cut 1 5 583472 (.cut 2 3 583472
  (.cut 3 3 583472 (.cut 3 5 583472 (.cut 4 2 583472 (.cut 5 1 583472 (.cut 5 5 583472 (.cut 6 2
  583472 (.cut 6 5 583472 (.cut 7 1 583472 (.cut 7 4 583472 (.cut 0 4 600001 (.cut 0 0 181818
  (.pair 1 0) (.cut 7 0 640909 (.cut 2 0 312056 (.pair 7 2) (.cut 0 0 640911 (.cut 1 0 640911
  (.cut 4 0 640911 (.cut 1 5 394616 (.site 1) (.cut 4 2 394616 (.site 4) (.cut 4 0 312056 (.pair 7
  4) (.cut 6 0 312056 (.pair 7 6) (.cut 1 0 312055 (.pair 1 0) (.cut 6 2 260053 (.cut 6 5 260054
  (.cut 6 0 543177 (.site 6) (.cut 2 0 368205 (.cut 4 0 368205 (.pair 4 2) (.pair 6 4)) (.pair 6
  2))) (.pair 6 1)) (.pair 6 4))))))) (.pair 4 2)) (.pair 2 1)) (.pair 2 0))) (.cut 0 0 312057
  (.cut 1 0 312057 (.pair 1 0) (.pair 7 1)) (.pair 7 0)))) (.site 0)) (.site 7)) (.site 7)) (.site
  6)) (.site 6)) (.site 5)) (.site 5)) (.site 4)) (.site 3)) (.site 3)) (.site 2)) (.site
  1))))))))⟩
def plan9 : Plan := ⟨5,[0,1,2,3,6,4,5,7,8,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 4 0 181818
  (.pair 4 0) (.cut 5 0 181818 (.pair 5 0) (.cut 3 0 181818 (.pair 5 3) (.cut 2 0 181818 (.pair 3
  2) (.cut 6 0 181818 (.pair 6 0) (.cut 7 0 181818 (.pair 7 0) (.cut 1 5 583472 (.cut 2 4 583472
  (.cut 2 5 583472 (.cut 3 3 583472 (.cut 4 2 583472 (.cut 4 5 583472 (.cut 5 2 583472 (.cut 6 1
  583472 (.cut 6 5 583472 (.cut 7 1 583472 (.cut 0 3 600001 (.cut 0 4 600001 (.cut 0 0 181818
  (.pair 1 0) (.cut 7 0 640909 (.cut 0 0 312056 (.pair 7 0) (.cut 1 0 640911 (.cut 5 0 640911
  (.cut 1 5 394616 (.site 1) (.cut 5 2 394616 (.site 5) (.cut 3 0 312056 (.pair 7 3) (.cut 0 0
  640911 (.cut 5 0 312056 (.pair 7 5) (.cut 1 0 312055 (.pair 1 0) (.cut 4 0 312055 (.pair 4 0)
  (.cut 4 2 260054 (.cut 4 5 260055 (.cut 4 0 543174 (.site 4) (.cut 0 0 368207 (.cut 5 0 368207
  (.pair 5 0) (.pair 5 4)) (.pair 4 0))) (.pair 4 1)) (.pair 5 4))))) (.pair 3 0))))) (.pair 5 0))
  (.pair 1 0))) (.cut 0 0 312057 (.cut 1 0 312057 (.pair 1 0) (.pair 7 1)) (.pair 7 0)))) (.site
  0)) (.site 0)) (.site 7)) (.site 6)) (.site 6)) (.site 5)) (.site 4)) (.site 4)) (.site 3))
  (.site 2)) (.site 2)) (.site 1))))))))⟩
def plan10 : Plan := ⟨5,[0,1,2,3,5,4,6,7,8,9,10,11,12],.cut 2 0 181818 (.pair 2 0) (.cut 3 0
  181818 (.pair 3 0) (.cut 4 0 181818 (.pair 4 0) (.cut 5 0 181818 (.pair 5 0) (.cut 6 0 181818
  (.pair 6 0) (.cut 7 0 181818 (.pair 7 2) (.cut 1 0 181818 (.pair 7 1) (.cut 1 5 583472 (.cut 2 3
  583472 (.cut 3 2 583472 (.cut 4 3 583472 (.cut 4 5 583472 (.cut 5 2 583472 (.cut 5 5 583472
  (.cut 6 1 583472 (.cut 6 5 583472 (.cut 7 1 583472 (.cut 7 4 583472 (.cut 0 4 600001 (.cut 0 0
  181818 (.pair 2 0) (.cut 7 0 640909 (.cut 1 0 312056 (.pair 7 1) (.cut 0 0 640911 (.cut 2 0
  640911 (.cut 2 3 394616 (.site 2) (.cut 2 0 312056 (.pair 7 2) (.cut 1 0 640911 (.cut 1 5 394616
  (.site 1) (.cut 4 0 312055 (.pair 4 0) (.cut 4 5 260054 (.cut 4 3 260054 (.cut 4 0 543175 (.site
  4) (.cut 2 0 368206 (.cut 3 0 368206 (.pair 3 2) (.pair 4 3)) (.pair 4 2))) (.pair 4 2)) (.pair
  4 1)))) (.pair 2 1)))) (.pair 2 1)) (.pair 1 0))) (.cut 0 0 312057 (.cut 2 0 312057 (.pair 2 0)
  (.pair 7 2)) (.pair 7 0)))) (.site 0)) (.site 7)) (.site 7)) (.site 6)) (.site 6)) (.site 5))
  (.site 5)) (.site 4)) (.site 4)) (.site 3)) (.site 2)) (.site 1))))))))⟩
def plan11 : Plan := ⟨6,[0,2,3,6,11,12,1,4,5,7,8,9,10],.cut 0 6 583334 (.cut 1 6 583334 (.cut 1 6
  285713 (.pair 1 0) (.cut 0 6 285713 (.pair 1 0) (.cut 0 5 416668 (.cut 2 5 399998 (.pair 2 0)
  (.cut 2 4 305558 (.cut 1 4 545450 (.pair 2 1) (.site 1)) (.site 2))) (.site 0)))) (.site 1))
  (.site 0)⟩
def plan12 : Plan := ⟨5,[0,2,3,4,6,1,5,7,8,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0
  181818 (.pair 2 0) (.cut 3 0 181818 (.pair 3 0) (.cut 4 0 181818 (.pair 4 0) (.cut 5 0 181818
  (.pair 5 0) (.cut 6 0 181818 (.pair 6 0) (.cut 7 0 181818 (.pair 7 0) (.cut 1 5 583472 (.cut 2 4
  583472 (.cut 2 5 583472 (.cut 3 3 583472 (.cut 3 5 583472 (.cut 4 2 583472 (.cut 4 5 583472
  (.cut 5 4 583472 (.cut 6 3 583472 (.cut 7 2 583472 (.cut 0 1 600001 (.cut 0 0 181818 (.pair 1 0)
  (.cut 7 0 640909 (.cut 0 0 312056 (.pair 7 0) (.cut 1 0 640911 (.cut 5 0 640911 (.cut 1 5 394616
  (.site 1) (.cut 5 4 394616 (.site 5) (.cut 5 0 312056 (.pair 7 5) (.cut 0 0 640911 (.cut 1 0
  312055 (.pair 1 0) (.cut 2 0 312055 (.pair 2 0) (.cut 2 4 260054 (.cut 2 5 260055 (.cut 2 0
  543174 (.site 2) (.cut 0 0 368207 (.cut 5 0 368207 (.pair 5 0) (.pair 5 2)) (.pair 2 0))) (.pair
  2 1)) (.pair 5 2)))) (.pair 5 0))))) (.pair 5 0)) (.pair 1 0))) (.cut 0 0 312057 (.cut 1 0
  312057 (.pair 1 0) (.pair 7 1)) (.pair 7 0)))) (.site 0)) (.site 7)) (.site 6)) (.site 5))
  (.site 4)) (.site 4)) (.site 3)) (.site 3)) (.site 2)) (.site 2)) (.site 1))))))))⟩
def plan13 : Plan := ⟨5,[0,2,3,4,7,1,5,6,8,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0
  181818 (.pair 2 0) (.cut 3 0 181818 (.pair 3 0) (.cut 4 0 181818 (.pair 4 0) (.cut 5 0 181818
  (.pair 5 0) (.cut 6 0 181818 (.pair 6 0) (.cut 7 0 181818 (.pair 7 1) (.cut 1 4 583472 (.cut 2 3
  583472 (.cut 3 5 583472 (.cut 4 3 583472 (.cut 4 4 583472 (.cut 4 5 583472 (.cut 5 2 583472
  (.cut 5 4 583472 (.cut 5 5 583472 (.cut 6 2 583472 (.cut 6 3 583472 (.cut 6 5 583472 (.cut 7 2
  583472 (.cut 0 1 600001 (.cut 0 0 181818 (.pair 1 0) (.cut 7 0 640909 (.cut 7 2 394617 (.site 7)
  (.cut 1 0 312056 (.pair 7 1) (.cut 0 0 640911 (.cut 2 0 640911 (.cut 3 0 640911 (.cut 4 0 640911
  (.cut 5 0 640911 (.cut 6 0 640911 (.cut 2 3 394616 (.site 2) (.cut 3 5 394616 (.site 3) (.cut 0
  1 394616 (.site 0) (.cut 2 0 312056 (.pair 7 2) (.cut 1 0 640911 (.cut 1 4 394616 (.site 1)
  (.cut 7 0 312055 (.pair 7 1) (.cut 0 0 312055 (.pair 1 0) (.cut 3 0 312055 (.pair 3 0) (.cut 4 0
  312055 (.pair 4 0) (.cut 5 0 312055 (.pair 5 0) (.cut 6 0 312055 (.pair 6 0) (.cut 4 4 260054
  (.cut 4 3 260054 (.cut 5 4 260054 (.cut 6 3 260054 (.cut 5 2 260054 (.cut 6 2 260054 (.cut 4 5
  260055 (.cut 5 5 260055 (.cut 6 5 260055 (.cut 0 1 551311 (.cut 7 2 551311 (.cut 1 4 551311
  (.cut 2 3 551311 (.cut 3 5 551311 (.cut 6 0 476483 (.cut 0 0 419742 (.pair 6 0) (.cut 1 0 476484
  (.cut 2 0 476484 (.cut 2 0 419741 (.pair 2 1) (.cut 0 0 476485 (.cut 1 0 419741 (.pair 2 1)
  (.cut 4 0 476484 (.cut 4 0 419740 (.pair 4 0) (.cut 4 4 60358 (.site 4) (.pair 4 1))) (.pair 4
  0))) (.pair 2 0))) (.pair 2 0)) (.pair 1 0))) (.cut 1 0 419743 (.cut 2 0 419743 (.pair 2 1)
  (.pair 6 2)) (.pair 6 1))) (.site 3)) (.site 2)) (.site 1)) (.site 7)) (.site 0)) (.pair 6 3))
  (.pair 5 3)) (.pair 4 3)) (.pair 7 6)) (.pair 7 5)) (.pair 6 2)) (.pair 5 1)) (.pair 4 2))
  (.pair 4 1))))))))) (.pair 2 1)))))) (.pair 6 1)) (.pair 5 1)) (.pair 4 1)) (.pair 3 1)) (.pair
  2 1)) (.pair 1 0)))) (.cut 0 0 312057 (.cut 1 0 312057 (.pair 1 0) (.pair 7 1)) (.pair 7 0))))
  (.site 0)) (.site 7)) (.site 6)) (.site 6)) (.site 6)) (.site 5)) (.site 5)) (.site 5)) (.site
  4)) (.site 4)) (.site 4)) (.site 3)) (.site 2)) (.site 1))))))))⟩
def plan14 : Plan := ⟨5,[0,1,2,3,7,4,5,6,8,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0
  181818 (.pair 2 0) (.cut 3 0 181818 (.pair 3 2) (.cut 4 0 181818 (.pair 4 2) (.cut 7 0 181818
  (.pair 7 0) (.cut 5 0 181818 (.pair 7 5) (.cut 6 0 181818 (.pair 7 6) (.cut 1 3 583472 (.cut 2 2
  583472 (.cut 3 4 583472 (.cut 3 5 583472 (.cut 4 3 583472 (.cut 4 5 583472 (.cut 5 5 583472
  (.cut 6 2 583472 (.cut 6 3 583472 (.cut 6 4 583472 (.cut 6 5 583472 (.cut 7 1 583472 (.cut 0 4
  600001 (.cut 0 0 181818 (.pair 1 0) (.cut 7 0 640909 (.cut 0 0 312056 (.pair 7 0) (.cut 2 0
  640911 (.cut 5 0 640911 (.cut 5 5 394616 (.site 5) (.cut 1 0 312056 (.pair 7 1) (.cut 0 0 640911
  (.cut 0 4 394616 (.site 0) (.cut 5 0 312056 (.pair 7 5) (.cut 3 0 312055 (.pair 3 2) (.cut 3 4
  260054 (.cut 3 5 260054 (.cut 3 0 543175 (.site 3) (.cut 0 0 368206 (.cut 1 0 368206 (.pair 1 0)
  (.pair 3 1)) (.pair 3 0))) (.pair 5 3)) (.pair 3 0))))) (.pair 1 0)))) (.pair 5 0)) (.pair 2
  0))) (.cut 0 0 312057 (.cut 1 0 312057 (.pair 1 0) (.pair 7 1)) (.pair 7 0)))) (.site 0)) (.site
  7)) (.site 6)) (.site 6)) (.site 6)) (.site 6)) (.site 5)) (.site 4)) (.site 4)) (.site 3))
  (.site 3)) (.site 2)) (.site 1))))))))⟩
def plan15 : Plan := ⟨6,[0,1,7,8,9,10,2,3,4,5,6,11,12],.cut 2 3 583334 (.cut 2 6 583334 (.cut 0 6
  285713 (.pair 2 0) (.cut 0 4 416668 (.cut 3 3 285713 (.pair 3 2) (.cut 3 5 416668 (.cut 1 5
  399998 (.pair 3 1) (.cut 1 4 305558 (.pair 1 0) (.site 1))) (.site 3))) (.site 0))) (.site 2))
  (.site 2)⟩
def plan16 : Plan := ⟨6,[0,1,8,9,10,11,2,3,4,5,6,7,12],.cut 2 3 583334 (.cut 2 6 583334 (.cut 0 6
  285713 (.pair 2 0) (.cut 0 4 416668 (.cut 3 3 285713 (.pair 3 2) (.cut 3 5 416668 (.cut 1 5
  399998 (.pair 3 1) (.cut 1 4 305558 (.pair 1 0) (.site 1))) (.site 3))) (.site 0))) (.site 2))
  (.site 2)⟩
def plan17 : Plan := ⟨5,[0,1,2,5,7,3,4,6,8,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0
  181818 (.pair 2 0) (.cut 3 0 181818 (.pair 3 0) (.cut 4 0 181818 (.pair 4 2) (.cut 5 0 181818
  (.pair 5 2) (.cut 6 0 181818 (.pair 6 3) (.cut 1 2 583472 (.cut 2 4 583472 (.cut 3 4 583472
  (.cut 4 3 583472 (.cut 4 5 583472 (.cut 5 2 583472 (.cut 5 5 583472 (.cut 6 5 583472 (.cut 0 3
  600001 (.cut 7 2 600001 (.cut 7 3 600001 (.cut 7 4 600001 (.cut 7 5 600001 (.cut 0 0 181818
  (.pair 1 0) (.cut 7 0 (-825462) (.pair 7 1) (.cut 7 0 0 (.cut 7 2 342775 (.pair 7 1) (.cut 7 4
  342775 (.pair 7 2) (.cut 7 3 101590 (.pair 7 0) (.site 7)))) (.cut 7 0 550000 (.cut 6 0 640909
  (.cut 3 0 312056 (.pair 6 3) (.cut 0 0 640911 (.cut 2 0 640911 (.cut 2 4 394616 (.site 2) (.cut
  1 0 312055 (.pair 1 0) (.cut 3 0 640913 (.cut 3 4 394615 (.site 3) (.pair 3 2)) (.pair 3 1))))
  (.pair 3 2)) (.pair 3 0))) (.cut 0 0 312057 (.cut 1 0 312057 (.pair 1 0) (.pair 6 1)) (.pair 6
  0))) (.cut 0 0 363637 (.cut 1 0 363637 (.pair 1 0) (.pair 7 1)) (.pair 7 0)))))) (.site 7))
  (.site 7)) (.site 7)) (.site 7)) (.site 0)) (.site 6)) (.site 5)) (.site 5)) (.site 4)) (.site
  4)) (.site 3)) (.site 2)) (.site 1)))))))⟩
def plan18 : Plan := ⟨6,[0,1,7,8,9,10,2,3,4,5,6,11,12],.cut 2 3 583334 (.cut 2 6 583334 (.cut 0 6
  285713 (.pair 2 0) (.cut 0 4 416668 (.cut 3 3 285713 (.pair 3 2) (.cut 3 5 416668 (.cut 1 5
  399998 (.pair 3 1) (.cut 1 4 305558 (.pair 1 0) (.site 1))) (.site 3))) (.site 0))) (.site 2))
  (.site 2)⟩
def plan19 : Plan := ⟨6,[0,1,2,7,8,9,3,4,5,6,10,11,12],.cut 1 6 583334 (.cut 0 6 285713 (.pair 1
  0) (.cut 2 5 583334 (.cut 0 5 285713 (.pair 2 0) (.cut 0 4 218257 (.cut 3 4 763625 (.pair 3 0)
  (.site 3)) (.site 0))) (.site 2))) (.site 1)⟩
def plan20 : Plan := ⟨6,[0,1,2,3,4,8,5,6,7,9,10,11,12],.cut 0 6 583334 (.cut 1 6 285713 (.pair 1
  0) (.cut 2 3 583334 (.cut 3 3 285713 (.pair 3 2) (.cut 1 4 416668 (.cut 3 4 399998 (.pair 3 1)
  (.cut 3 5 37886 (.pair 3 0) (.site 3))) (.site 1))) (.site 2))) (.site 0)⟩
def plan21 : Plan := ⟨6,[0,2,5,6,10,11,1,3,4,7,8,9,12],.cut 0 6 583334 (.cut 1 6 285713 (.pair 1
  0) (.cut 2 3 583334 (.cut 3 3 285713 (.pair 3 2) (.cut 1 4 416668 (.cut 3 4 399998 (.pair 3 1)
  (.cut 3 5 37886 (.pair 3 0) (.site 3))) (.site 1))) (.site 2))) (.site 0)⟩
def plan22 : Plan := ⟨6,[0,1,4,7,8,12,2,3,5,6,9,10,11],.cut 0 6 583334 (.cut 1 6 285713 (.pair 1
  0) (.cut 2 3 583334 (.cut 3 3 285713 (.pair 3 2) (.cut 1 4 416668 (.cut 3 4 399998 (.pair 3 1)
  (.cut 3 5 37886 (.pair 3 0) (.site 3))) (.site 1))) (.site 2))) (.site 0)⟩
def plan23 : Plan := ⟨6,[0,1,2,3,4,5,6,7,8,9,10,11,12],.cut 1 3 583334 (.cut 1 6 583334 (.cut 0 6
  285713 (.pair 1 0) (.cut 2 3 285713 (.pair 2 1) (.cut 2 5 416668 (.cut 0 5 399998 (.pair 2 0)
  (.cut 0 4 37886 (.pair 3 0) (.site 0))) (.site 2)))) (.site 1)) (.site 1)⟩
def plan24 : Plan := ⟨6,[0,5,6,7,11,12,1,2,3,4,8,9,10],.cut 0 6 583334 (.cut 1 6 285713 (.pair 1
  0) (.cut 2 3 583334 (.cut 4 3 285713 (.pair 4 2) (.cut 1 4 416668 (.cut 4 4 399998 (.pair 4 1)
  (.cut 4 5 37886 (.pair 4 0) (.site 4))) (.site 1))) (.site 2))) (.site 0)⟩
def plan25 : Plan := ⟨6,[0,1,2,3,5,8,4,6,7,9,10,11,12],.cut 0 6 583334 (.cut 1 6 583334 (.cut 1 6
  285713 (.pair 1 0) (.cut 0 6 285713 (.pair 1 0) (.cut 0 5 416668 (.cut 3 5 399998 (.pair 3 0)
  (.cut 3 4 305558 (.cut 1 4 545450 (.pair 3 1) (.site 1)) (.site 3))) (.site 0)))) (.site 1))
  (.site 0)⟩
def plan26 : Plan := ⟨6,[0,1,2,3,5,7,4,6,8,9,10,11,12],.cut 0 6 583334 (.cut 1 6 583334 (.cut 1 6
  285713 (.pair 1 0) (.cut 0 6 285713 (.pair 1 0) (.cut 0 5 416668 (.cut 2 5 399998 (.pair 2 0)
  (.cut 2 4 305558 (.cut 1 4 545450 (.pair 2 1) (.site 1)) (.site 2))) (.site 0)))) (.site 1))
  (.site 0)⟩
def plan27 : Plan := ⟨6,[0,1,2,3,5,7,4,6,8,9,10,11,12],.cut 0 6 583334 (.cut 1 6 583334 (.cut 1 6
  285713 (.pair 1 0) (.cut 0 6 285713 (.pair 1 0) (.cut 0 5 416668 (.cut 2 5 399998 (.pair 2 0)
  (.cut 2 4 305558 (.cut 1 4 545450 (.pair 2 1) (.site 1)) (.site 2))) (.site 0)))) (.site 1))
  (.site 0)⟩
def plan28 : Plan := ⟨6,[0,1,2,3,5,8,4,6,7,9,10,11,12],.cut 0 6 583334 (.cut 1 6 583334 (.cut 1 6
  285713 (.pair 1 0) (.cut 0 6 285713 (.pair 1 0) (.cut 0 5 416668 (.cut 3 5 399998 (.pair 3 0)
  (.cut 3 4 305558 (.cut 1 4 545450 (.pair 3 1) (.site 1)) (.site 3))) (.site 0)))) (.site 1))
  (.site 0)⟩
def plan29 : Plan := ⟨6,[0,1,2,3,4,8,5,6,7,9,10,11,12],.cut 0 6 583334 (.cut 1 6 583334 (.cut 1 6
  285713 (.pair 1 0) (.cut 0 6 285713 (.pair 1 0) (.cut 0 5 416668 (.cut 3 5 399998 (.pair 3 0)
  (.cut 3 4 305558 (.cut 1 4 545450 (.pair 3 1) (.site 1)) (.site 3))) (.site 0)))) (.site 1))
  (.site 0)⟩
def plan30 : Plan := ⟨6,[0,1,2,3,4,8,5,6,7,9,10,11,12],.cut 0 6 583334 (.cut 1 6 583334 (.cut 0 6
  285713 (.pair 1 0) (.cut 2 6 285713 (.pair 2 0) (.cut 0 5 416668 (.cut 3 5 399998 (.pair 3 0)
  (.cut 3 3 305558 (.cut 2 3 545450 (.pair 3 2) (.site 2)) (.site 3))) (.site 0)))) (.site 1))
  (.site 0)⟩
def plan31 : Plan := ⟨6,[0,1,2,3,5,6,4,7,8,9,10,11,12],.cut 0 6 583334 (.cut 1 6 583334 (.cut 1 6
  285713 (.pair 1 0) (.cut 0 6 285713 (.pair 1 0) (.cut 0 5 416668 (.cut 4 5 399998 (.pair 4 0)
  (.cut 4 4 305558 (.cut 1 4 545450 (.pair 4 1) (.site 1)) (.site 4))) (.site 0)))) (.site 1))
  (.site 0)⟩
def plan32 : Plan := ⟨6,[0,1,2,3,4,8,5,6,7,9,10,11,12],.cut 0 6 583334 (.cut 1 6 583334 (.cut 0 6
  285713 (.pair 1 0) (.cut 2 6 285713 (.pair 2 0) (.cut 0 5 416668 (.cut 3 5 399998 (.pair 3 0)
  (.cut 3 3 305558 (.cut 2 3 545450 (.pair 3 2) (.site 2)) (.site 3))) (.site 0)))) (.site 1))
  (.site 0)⟩
def plan33 : Plan := ⟨6,[0,1,2,3,4,9,5,6,7,8,10,11,12],.cut 0 6 583334 (.cut 1 6 583334 (.cut 0 6
  285713 (.pair 1 0) (.cut 3 6 285713 (.pair 3 0) (.cut 0 5 416668 (.cut 4 5 399998 (.pair 4 0)
  (.cut 4 2 305558 (.cut 3 2 545450 (.pair 4 3) (.site 3)) (.site 4))) (.site 0)))) (.site 1))
  (.site 0)⟩
def plan34 : Plan := ⟨5,[0,1,2,4,6,3,5,7,8,9,10,11,12],.cut 5 0 181818 (.pair 5 0) (.cut 6 0
  181818 (.pair 6 0) (.cut 7 0 181818 (.pair 7 0) (.cut 5 3 583472 (.cut 6 2 583472 (.cut 7 1
  583472 (.cut 0 4 600001 (.cut 0 5 600001 (.cut 1 4 600001 (.cut 2 3 600001 (.cut 2 5 600001
  (.cut 3 2 600001 (.cut 3 5 600001 (.cut 4 1 600001 (.cut 4 5 600001 (.cut 0 0 181818 (.pair 5 0)
  (.cut 2 0 (-825462) (.pair 5 2) (.cut 3 0 (-825462) (.pair 6 3) (.cut 4 0 (-825462) (.pair 7 4)
  (.cut 2 0 0 (.cut 1 0 (-242288) (.cut 1 4 406753 (.pair 1 0) (.cut 1 0 (-621687) (.site 1) (.cut
  2 0 (-321705) (.cut 5 0 466527 (.cut 0 0 428699 (.pair 5 0) (.cut 2 0 (-373226) (.pair 2 0)
  (.cut 1 0 (-535868) (.pair 1 0) (.pair 2 1)))) (.pair 5 2)) (.pair 2 1)))) (.pair 2 1)) (.cut 1
  0 181818 (.pair 2 1) (.cut 3 0 181818 (.pair 3 1) (.cut 4 0 181818 (.pair 4 1) (.cut 2 0 181818
  (.pair 2 1) (.cut 7 0 640909 (.cut 0 0 312056 (.pair 7 0) (.cut 1 0 640911 (.cut 2 0 640911
  (.cut 5 0 640911 (.cut 5 3 394616 (.site 5) (.cut 1 4 394616 (.site 1) (.cut 5 0 312056 (.pair 7
  5) (.cut 0 0 640911 (.cut 2 0 312055 (.pair 2 1) (.cut 1 0 312055 (.pair 2 1) (.cut 0 4 260054
  (.cut 2 3 260054 (.cut 0 5 181854 (.site 0) (.cut 2 5 181854 (.site 2) (.cut 0 0 534935 (.cut 7
  0 373877 (.pair 7 0) (.cut 1 0 534936 (.cut 2 0 373876 (.pair 2 1) (.cut 0 0 446483 (.cut 5 0
  447945 (.pair 5 0) (.cut 6 0 447945 (.pair 6 0) (.pair 6 5))) (.pair 2 0))) (.pair 7 1))) (.pair
  2 0)))) (.pair 5 2)) (.pair 1 0)))) (.pair 5 0))))) (.pair 5 0)) (.pair 2 0)) (.pair 1 0)))
  (.cut 1 0 312057 (.cut 2 0 312057 (.pair 2 1) (.pair 7 2)) (.pair 7 1)))))))))))) (.site 4))
  (.site 4)) (.site 3)) (.site 3)) (.site 2)) (.site 2)) (.site 1)) (.site 0)) (.site 0)) (.site
  7)) (.site 6)) (.site 5))))⟩
def plan35 : Plan := ⟨6,[1,2,5,6,10,12,0,3,4,7,8,9,11],.cut 0 6 583334 (.cut 1 6 285713 (.pair 1
  0) (.cut 3 2 583334 (.cut 4 2 285713 (.pair 4 3) (.cut 1 4 416668 (.cut 4 4 399998 (.pair 4 1)
  (.cut 4 5 37886 (.pair 4 0) (.site 4))) (.site 1))) (.site 3))) (.site 0)⟩
def plan36 : Plan := ⟨5,[0,1,2,3,8,4,5,6,7,9,10,11,12],.cut 3 0 181818 (.pair 3 0) (.cut 1 0
  181818 (.pair 3 1) (.cut 6 0 181818 (.pair 6 3) (.cut 7 0 181818 (.pair 7 3) (.cut 1 3 583472
  (.cut 1 5 583472 (.cut 3 2 583472 (.cut 6 1 583472 (.cut 6 5 583472 (.cut 7 1 583472 (.cut 7 3
  583472 (.cut 7 4 583472 (.cut 0 4 600001 (.cut 0 5 600001 (.cut 2 2 600001 (.cut 2 5 600001
  (.cut 4 4 600001 (.cut 5 3 600001 (.cut 0 0 181818 (.pair 3 0) (.cut 2 0 (-825462) (.pair 2 1)
  (.cut 5 0 (-825462) (.pair 5 1) (.cut 4 0 (-825462) (.pair 7 4) (.cut 2 0 0 (.cut 4 0 (-242288)
  (.cut 5 0 (-242288) (.cut 7 4 406753 (.pair 7 4) (.cut 7 3 406753 (.pair 7 5) (.site 7))) (.pair
  5 2)) (.pair 4 2)) (.cut 4 0 181818 (.pair 4 2) (.cut 5 0 181818 (.pair 5 2) (.cut 2 0 181818
  (.pair 4 2) (.cut 7 0 640909 (.cut 3 0 312056 (.pair 7 3) (.cut 1 0 640911 (.cut 2 0 640911
  (.cut 4 0 640911 (.cut 5 0 640911 (.cut 5 3 394616 (.site 5) (.cut 4 0 312055 (.pair 4 2) (.cut
  3 0 640913 (.cut 3 2 394615 (.site 3) (.cut 2 0 312055 (.pair 4 2) (.cut 5 0 312055 (.pair 5 2)
  (.cut 1 0 312054 (.pair 3 1) (.cut 2 2 260055 (.cut 1 3 260056 (.cut 1 5 181852 (.site 1) (.cut
  2 5 181853 (.site 2) (.cut 2 0 534939 (.cut 4 0 373874 (.pair 4 2) (.cut 3 0 534940 (.cut 1 0
  373873 (.pair 3 1) (.cut 2 0 446488 (.cut 5 0 447940 (.pair 5 2) (.cut 4 0 446489 (.pair 4 2)
  (.pair 5 4))) (.pair 2 1))) (.pair 4 3))) (.pair 2 1)))) (.pair 5 1)) (.pair 3 2)))))) (.pair 4
  3)))) (.pair 5 3)) (.pair 4 3)) (.pair 3 2)) (.pair 3 1))) (.cut 0 0 312057 (.cut 3 0 312057
  (.pair 3 0) (.pair 7 3)) (.pair 7 0))))))))))) (.site 5)) (.site 4)) (.site 2)) (.site 2))
  (.site 0)) (.site 0)) (.site 7)) (.site 7)) (.site 7)) (.site 6)) (.site 6)) (.site 3)) (.site
  1)) (.site 1)))))⟩
def plan37 : Plan := ⟨5,[0,1,2,4,11,3,5,6,7,8,9,10,12],.cut 4 0 181818 (.pair 4 0) (.cut 1 0
  181818 (.pair 4 1) (.cut 2 0 181818 (.pair 4 2) (.cut 7 0 181818 (.pair 7 4) (.cut 1 3 583472
  (.cut 1 5 583472 (.cut 2 2 583472 (.cut 2 5 583472 (.cut 4 1 583472 (.cut 7 2 583472 (.cut 7 3
  583472 (.cut 7 4 583472 (.cut 0 4 600001 (.cut 0 5 600001 (.cut 3 1 600001 (.cut 3 5 600001
  (.cut 5 4 600001 (.cut 6 2 600001 (.cut 6 3 600001 (.cut 0 0 181818 (.pair 4 0) (.cut 3 0
  (-825462) (.pair 3 1) (.cut 6 0 (-825462) (.pair 6 1) (.cut 5 0 (-825462) (.pair 7 5) (.cut 5 0
  0 (.cut 3 0 (-242288) (.cut 4 0 619444 (.cut 1 5 406753 (.pair 3 1) (.cut 2 5 406753 (.pair 3 2)
  (.cut 2 0 190037 (.pair 4 2) (.pair 2 1)))) (.pair 4 3)) (.pair 5 3)) (.cut 3 0 181818 (.pair 5
  3) (.cut 6 0 181818 (.pair 6 3) (.cut 5 0 181818 (.pair 5 3) (.cut 7 0 640909 (.cut 4 0 312056
  (.pair 7 4) (.cut 0 0 640911 (.cut 3 0 640911 (.cut 5 0 640911 (.cut 5 4 394616 (.site 5) (.cut
  5 0 312055 (.pair 5 3) (.cut 4 0 640913 (.cut 4 1 394615 (.site 4) (.cut 3 0 312055 (.pair 5 3)
  (.cut 0 0 312054 (.pair 4 0) (.cut 3 1 260055 (.cut 0 4 260056 (.cut 3 5 181853 (.site 3) (.cut
  0 5 181852 (.site 0) (.cut 3 0 534939 (.cut 5 0 373874 (.pair 5 3) (.cut 4 0 534940 (.cut 0 0
  373873 (.pair 4 0) (.cut 3 0 446488 (.cut 6 0 447940 (.pair 6 3) (.cut 5 0 446489 (.pair 5 3)
  (.pair 6 5))) (.pair 3 0))) (.pair 5 4))) (.pair 3 0)))) (.pair 5 0)) (.pair 4 3))))) (.pair 5
  4)))) (.pair 5 4)) (.pair 4 3)) (.pair 4 0))) (.cut 0 0 312057 (.cut 4 0 312057 (.pair 4 0)
  (.pair 7 4)) (.pair 7 0))))))))))) (.site 6)) (.site 6)) (.site 5)) (.site 3)) (.site 3)) (.site
  0)) (.site 0)) (.site 7)) (.site 7)) (.site 7)) (.site 4)) (.site 2)) (.site 2)) (.site 1))
  (.site 1)))))⟩
def plan38 : Plan := ⟨6,[0,4,5,6,8,12,1,2,3,7,9,10,11],.cut 1 3 583334 (.cut 1 6 583334 (.cut 0 6
  285713 (.pair 1 0) (.cut 4 3 285713 (.pair 4 1) (.cut 0 4 416668 (.cut 4 4 399998 (.pair 4 0)
  (.cut 4 5 37886 (.pair 4 3) (.site 4))) (.site 0)))) (.site 1)) (.site 1)⟩
def plan39 : Plan := ⟨6,[0,1,2,3,4,9,5,6,7,8,10,11,12],.cut 0 6 583334 (.cut 1 6 285713 (.pair 1
  0) (.cut 3 2 583334 (.cut 4 2 285713 (.pair 4 3) (.cut 1 4 416668 (.cut 4 4 399998 (.pair 4 1)
  (.cut 4 5 37886 (.pair 4 0) (.site 4))) (.site 1))) (.site 3))) (.site 0)⟩
def plan40 : Plan := ⟨5,[0,2,5,6,11,1,3,4,7,8,9,10,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0
  181818 (.pair 2 0) (.cut 3 0 181818 (.pair 3 0) (.cut 1 4 583472 (.cut 2 3 583472 (.cut 3 2
  583472 (.cut 0 1 600001 (.cut 0 5 600001 (.cut 4 4 600001 (.cut 4 5 600001 (.cut 5 3 600001
  (.cut 5 5 600001 (.cut 6 2 600001 (.cut 6 3 600001 (.cut 6 4 600001 (.cut 6 5 600001 (.cut 7 1
  600001 (.cut 7 2 600001 (.cut 0 0 181818 (.pair 1 0) (.cut 4 0 (-825462) (.pair 4 1) (.cut 5 0
  (-825462) (.pair 5 2) (.cut 6 0 (-825462) (.pair 6 1) (.cut 7 0 (-825462) (.pair 7 3) (.cut 6 0
  0 (.cut 6 4 342775 (.pair 6 1) (.cut 6 3 342775 (.pair 6 2) (.cut 6 2 101590 (.pair 6 3) (.site
  6)))) (.cut 7 0 0 (.cut 4 0 (-242288) (.cut 4 4 418275 (.pair 4 1) (.cut 4 0 (-602869) (.site 4)
  (.cut 7 0 (-331747) (.cut 3 0 452405 (.cut 1 0 442081 (.pair 3 1) (.cut 4 0 (-339494) (.pair 4
  1) (.cut 2 0 452406 (.cut 3 0 442080 (.pair 3 2) (.cut 7 0 (-339495) (.pair 7 3) (.pair 7 4)))
  (.pair 2 1)))) (.pair 7 3)) (.pair 7 4)))) (.pair 7 4)) (.cut 4 0 181818 (.pair 7 4) (.cut 5 0
  181818 (.pair 7 5) (.cut 7 0 181818 (.pair 7 4) (.cut 6 0 550000 (.cut 7 0 640909 (.cut 4 0
  312056 (.pair 7 4) (.cut 0 0 640911 (.cut 1 0 640911 (.cut 2 0 640911 (.cut 5 0 640911 (.cut 1 4
  394616 (.site 1) (.cut 2 3 394616 (.site 2) (.cut 5 0 312056 (.pair 7 5) (.cut 4 0 640911 (.cut
  1 0 312055 (.pair 1 0) (.cut 2 0 312055 (.pair 2 0) (.cut 4 4 260054 (.cut 5 3 260054 (.cut 4 5
  181854 (.site 4) (.cut 5 5 181854 (.site 5) (.cut 4 0 534934 (.cut 7 0 373877 (.pair 7 4) (.cut
  0 0 534936 (.cut 1 0 373876 (.pair 1 0) (.cut 7 0 534937 (.cut 4 0 373875 (.pair 7 4) (.cut 5 0
  446484 (.cut 7 0 447944 (.pair 7 5) (.cut 0 0 446485 (.cut 1 0 446485 (.pair 1 0) (.pair 7 1))
  (.pair 7 0))) (.pair 5 4))) (.pair 7 1))) (.pair 7 0))) (.pair 5 4)))) (.pair 5 2)) (.pair 4
  1)))) (.pair 5 4))))) (.pair 5 4)) (.pair 4 2)) (.pair 4 1)) (.pair 4 0))) (.cut 0 0 312057
  (.cut 1 0 312057 (.pair 1 0) (.pair 7 1)) (.pair 7 0))) (.cut 0 0 363637 (.cut 1 0 363637 (.pair
  1 0) (.pair 6 1)) (.pair 6 0))))))))))))) (.site 7)) (.site 7)) (.site 6)) (.site 6)) (.site 6))
  (.site 6)) (.site 5)) (.site 5)) (.site 4)) (.site 4)) (.site 0)) (.site 0)) (.site 3)) (.site
  2)) (.site 1))))⟩
def plan41 : Plan := ⟨5,[1,2,4,7,8,0,3,5,6,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0
  181818 (.pair 2 0) (.cut 3 0 181818 (.pair 3 0) (.cut 1 3 583472 (.cut 2 2 583472 (.cut 3 1
  583472 (.cut 0 4 600001 (.cut 0 5 600001 (.cut 4 3 600001 (.cut 4 5 600001 (.cut 5 2 600001
  (.cut 5 5 600001 (.cut 6 1 600001 (.cut 6 4 600001 (.cut 7 1 600001 (.cut 7 2 600001 (.cut 7 3
  600001 (.cut 7 4 600001 (.cut 0 0 181818 (.pair 1 0) (.cut 4 0 (-825462) (.pair 4 1) (.cut 5 0
  (-825462) (.pair 5 2) (.cut 6 0 (-825462) (.pair 6 3) (.cut 7 0 (-825462) (.pair 7 1) (.cut 7 0
  0 (.cut 7 3 342775 (.pair 7 1) (.cut 7 2 342775 (.pair 7 2) (.cut 7 1 101590 (.pair 7 3) (.site
  7)))) (.cut 6 0 0 (.cut 4 0 (-242288) (.cut 4 3 418275 (.pair 4 1) (.cut 4 0 (-602869) (.site 4)
  (.cut 6 0 (-331747) (.cut 3 0 452405 (.cut 1 0 442081 (.pair 3 1) (.cut 4 0 (-339494) (.pair 4
  1) (.cut 2 0 452406 (.cut 3 0 442080 (.pair 3 2) (.cut 6 0 (-339495) (.pair 6 3) (.pair 6 4)))
  (.pair 2 1)))) (.pair 6 3)) (.pair 6 4)))) (.pair 6 4)) (.cut 4 0 181818 (.pair 6 4) (.cut 5 0
  181818 (.pair 6 5) (.cut 6 0 181818 (.pair 6 4) (.cut 7 0 550000 (.cut 6 0 640909 (.cut 4 0
  312056 (.pair 6 4) (.cut 0 0 640911 (.cut 1 0 640911 (.cut 2 0 640911 (.cut 5 0 640911 (.cut 1 3
  394616 (.site 1) (.cut 2 2 394616 (.site 2) (.cut 5 0 312056 (.pair 6 5) (.cut 4 0 640911 (.cut
  1 0 312055 (.pair 1 0) (.cut 2 0 312055 (.pair 2 0) (.cut 4 3 260054 (.cut 5 2 260054 (.cut 4 5
  181854 (.site 4) (.cut 5 5 181854 (.site 5) (.cut 4 0 534934 (.cut 6 0 373877 (.pair 6 4) (.cut
  0 0 534936 (.cut 1 0 373876 (.pair 1 0) (.cut 6 0 534937 (.cut 4 0 373875 (.pair 6 4) (.cut 5 0
  446484 (.cut 6 0 447944 (.pair 6 5) (.cut 0 0 446485 (.cut 1 0 446485 (.pair 1 0) (.pair 6 1))
  (.pair 6 0))) (.pair 5 4))) (.pair 6 1))) (.pair 6 0))) (.pair 5 4)))) (.pair 5 2)) (.pair 4
  1)))) (.pair 5 4))))) (.pair 5 4)) (.pair 4 2)) (.pair 4 1)) (.pair 4 0))) (.cut 0 0 312057
  (.cut 1 0 312057 (.pair 1 0) (.pair 6 1)) (.pair 6 0))) (.cut 0 0 363637 (.cut 1 0 363637 (.pair
  1 0) (.pair 7 1)) (.pair 7 0))))))))))))) (.site 7)) (.site 7)) (.site 7)) (.site 7)) (.site 6))
  (.site 6)) (.site 5)) (.site 5)) (.site 4)) (.site 4)) (.site 0)) (.site 0)) (.site 3)) (.site
  2)) (.site 1))))⟩
def plan42 : Plan := ⟨5,[0,2,3,4,8,1,5,6,7,9,10,11,12],.cut 1 0 181818 (.pair 1 0) (.cut 2 0
  181818 (.pair 2 0) (.cut 3 0 181818 (.pair 3 0) (.cut 4 0 181818 (.pair 4 0) (.cut 5 0 181818
  (.pair 5 0) (.cut 6 0 181818 (.pair 6 0) (.cut 7 0 181818 (.pair 7 0) (.cut 1 4 583472 (.cut 2 3
  583472 (.cut 3 2 583472 (.cut 4 5 583472 (.cut 5 3 583472 (.cut 5 4 583472 (.cut 5 5 583472
  (.cut 6 2 583472 (.cut 6 4 583472 (.cut 6 5 583472 (.cut 7 2 583472 (.cut 7 3 583472 (.cut 7 5
  583472 (.cut 0 1 600001 (.cut 0 0 181818 (.pair 1 0) (.cut 7 0 640909 (.cut 0 0 312056 (.pair 7
  0) (.cut 1 0 640911 (.cut 2 0 640911 (.cut 3 0 640911 (.cut 4 0 640911 (.cut 5 0 640911 (.cut 6
  0 640911 (.cut 1 4 394616 (.site 1) (.cut 2 3 394616 (.site 2) (.cut 3 2 394616 (.site 3) (.cut
  4 5 394616 (.site 4) (.cut 2 0 312055 (.pair 2 1) (.cut 0 0 640913 (.cut 0 1 394615 (.site 0)
  (.cut 1 0 312055 (.pair 2 1) (.cut 3 0 312055 (.pair 3 1) (.cut 7 0 312054 (.pair 7 0) (.cut 4 0
  312054 (.pair 4 0) (.cut 5 0 312054 (.pair 5 0) (.cut 6 0 312054 (.pair 6 0) (.cut 5 4 260056
  (.cut 5 3 260056 (.cut 6 4 260056 (.cut 6 2 260056 (.cut 7 3 260056 (.cut 7 2 260056 (.cut 5 5
  260057 (.cut 6 5 260057 (.cut 7 5 260057 (.cut 0 1 551311 (.cut 1 4 551311 (.cut 2 3 551311
  (.cut 3 2 551311 (.cut 4 5 551312 (.cut 6 0 476482 (.cut 0 0 419743 (.pair 6 0) (.cut 1 0 476483
  (.cut 2 0 476483 (.cut 2 0 419742 (.pair 2 1) (.cut 0 0 476484 (.cut 1 0 419742 (.pair 2 1)
  (.cut 5 0 476483 (.cut 5 0 419741 (.pair 5 0) (.cut 5 4 60356 (.site 5) (.pair 5 1))) (.pair 5
  0))) (.pair 2 0))) (.pair 2 0)) (.pair 1 0))) (.cut 0 0 419744 (.cut 1 0 419744 (.pair 1 0)
  (.pair 6 1)) (.pair 6 0))) (.site 4)) (.site 3)) (.site 2)) (.site 1)) (.site 0)) (.pair 7 4))
  (.pair 6 4)) (.pair 5 4)) (.pair 7 3)) (.pair 7 2)) (.pair 6 3)) (.pair 6 1)) (.pair 5 2))
  (.pair 5 1))))))))) (.pair 2 0))))))) (.pair 6 0)) (.pair 5 0)) (.pair 4 0)) (.pair 3 0)) (.pair
  2 0)) (.pair 1 0))) (.cut 0 0 312057 (.cut 1 0 312057 (.pair 1 0) (.pair 7 1)) (.pair 7 0))))
  (.site 0)) (.site 7)) (.site 7)) (.site 7)) (.site 6)) (.site 6)) (.site 6)) (.site 5)) (.site
  5)) (.site 5)) (.site 4)) (.site 3)) (.site 2)) (.site 1))))))))⟩
def plan43 : Plan := ⟨6,[0,3,5,7,8,11,1,2,4,6,9,10,12],.cut 0 6 583334 (.cut 1 6 285713 (.pair 1
  0) (.cut 2 3 583334 (.cut 4 3 285713 (.pair 4 2) (.cut 1 4 416668 (.cut 4 4 399998 (.pair 4 1)
  (.cut 4 5 37886 (.pair 4 0) (.site 4))) (.site 1))) (.site 2))) (.site 0)⟩
def plan44 : Plan := ⟨5,[0,1,2,5,6,3,4,7,8,9,10,11,12],.cut 2 0 181818 (.pair 2 0) (.cut 1 0
  181818 (.pair 2 1) (.cut 3 0 181818 (.pair 3 0) (.cut 4 0 181818 (.pair 4 0) (.cut 5 0 181818
  (.pair 5 0) (.cut 6 0 181818 (.pair 6 0) (.cut 7 0 181818 (.pair 7 0) (.cut 1 3 583472 (.cut 2 4
  583472 (.cut 2 5 583472 (.cut 3 4 583472 (.cut 3 5 583472 (.cut 4 2 583472 (.cut 5 2 583472
  (.cut 5 4 583472 (.cut 5 5 583472 (.cut 6 1 583472 (.cut 7 1 583472 (.cut 7 4 583472 (.cut 7 5
  583472 (.cut 0 3 600001 (.cut 0 0 181818 (.pair 2 0) (.cut 7 0 640909 (.cut 0 0 312056 (.pair 7
  0) (.cut 1 0 640911 (.cut 1 3 394616 (.site 1) (.cut 1 0 312056 (.pair 7 1) (.cut 0 0 640911
  (.cut 0 3 394616 (.site 0) (.pair 1 0)) (.pair 1 0)))) (.pair 1 0))) (.cut 0 0 312057 (.cut 2 0
  312057 (.pair 2 0) (.pair 7 2)) (.pair 7 0)))) (.site 0)) (.site 7)) (.site 7)) (.site 7))
  (.site 6)) (.site 5)) (.site 5)) (.site 5)) (.site 4)) (.site 3)) (.site 3)) (.site 2)) (.site
  2)) (.site 1))))))))⟩
def plan45 : Plan := ⟨5,[0,1,2,3,9,4,5,6,7,8,10,11,12],.cut 0 3 600001 (.cut 0 4 600001 (.cut 0 5
  600001 (.cut 1 2 600001 (.cut 1 4 600001 (.cut 2 2 600001 (.cut 2 3 600001 (.cut 3 5 600001
  (.cut 4 5 600001 (.cut 5 4 600001 (.cut 6 3 600001 (.cut 7 2 600001 (.cut 7 5 600001 (.cut 5 0 0
  (.cut 2 0 (-181818) (.cut 4 0 (-181818) (.cut 0 3 333332 (.pair 2 0) (.cut 0 5 333332 (.pair 4
  0) (.cut 0 4 133338 (.pair 5 0) (.site 0)))) (.pair 4 2)) (.pair 5 2)) (.cut 2 0 181818 (.pair 5
  2) (.cut 4 0 181818 (.pair 4 2) (.cut 5 0 181818 (.pair 5 2) (.cut 3 0 0 (.cut 1 0 (-181818)
  (.cut 1 2 388428 (.pair 2 1) (.cut 1 4 388428 (.pair 5 1) (.site 1))) (.pair 3 1)) (.cut 1 0
  181818 (.pair 3 1) (.cut 6 0 181818 (.pair 6 1) (.cut 3 0 181818 (.pair 3 1) (.cut 7 0 0 (.cut 7
  5 333332 (.pair 7 0) (.cut 7 2 400002 (.cut 1 2 499997 (.pair 7 1) (.cut 2 2 499997 (.pair 7 2)
  (.pair 2 1))) (.site 7))) (.cut 7 0 550000 (.cut 0 0 550000 (.cut 6 0 640909 (.cut 1 0 312056
  (.pair 6 1) (.cut 2 0 640911 (.cut 3 0 640911 (.cut 4 0 640911 (.cut 3 5 394616 (.site 3) (.cut
  4 5 394616 (.site 4) (.cut 4 0 243531 (.pair 4 2) (.pair 4 3)))) (.pair 4 1)) (.pair 3 1))
  (.pair 2 1))) (.cut 1 0 312057 (.cut 3 0 312057 (.pair 3 1) (.pair 6 3)) (.pair 6 1))) (.cut 1 0
  363637 (.cut 3 0 363637 (.pair 3 1) (.pair 3 0)) (.pair 1 0))) (.cut 1 0 363637 (.cut 3 0 363637
  (.pair 3 1) (.pair 7 3)) (.pair 7 1)))))))))))) (.site 7)) (.site 7)) (.site 6)) (.site 5))
  (.site 4)) (.site 3)) (.site 2)) (.site 2)) (.site 1)) (.site 1)) (.site 0)) (.site 0)) (.site
  0)⟩

theorem planned0 : plan0.ok (S13.get 0) = true := by decide +kernel
theorem planned1 : plan1.ok (S13.get 1) = true := by decide +kernel
theorem planned2 : plan2.ok (S13.get 2) = true := by decide +kernel
theorem planned3 : plan3.ok (S13.get 3) = true := by decide +kernel
theorem planned4 : plan4.ok (S13.get 4) = true := by decide +kernel
theorem planned5 : plan5.ok (S13.get 5) = true := by decide +kernel
theorem planned6 : plan6.ok (S13.get 6) = true := by decide +kernel
theorem planned7 : plan7.ok (S13.get 7) = true := by decide +kernel
theorem planned8 : plan8.ok (S13.get 8) = true := by decide +kernel
theorem planned9 : plan9.ok (S13.get 9) = true := by decide +kernel
theorem planned10 : plan10.ok (S13.get 10) = true := by decide +kernel
theorem planned11 : plan11.ok (S13.get 11) = true := by decide +kernel
theorem planned12 : plan12.ok (S13.get 12) = true := by decide +kernel
theorem planned13 : plan13.ok (S13.get 13) = true := by decide +kernel
theorem planned14 : plan14.ok (S13.get 14) = true := by decide +kernel
theorem planned15 : plan15.ok (S13.get 15) = true := by decide +kernel
theorem planned16 : plan16.ok (S13.get 16) = true := by decide +kernel
theorem planned17 : plan17.ok (S13.get 17) = true := by decide +kernel
theorem planned18 : plan18.ok (S13.get 18) = true := by decide +kernel
theorem planned19 : plan19.ok (S13.get 19) = true := by decide +kernel
theorem planned20 : plan20.ok (S13.get 20) = true := by decide +kernel
theorem planned21 : plan21.ok (S13.get 21) = true := by decide +kernel
theorem planned22 : plan22.ok (S13.get 22) = true := by decide +kernel
theorem planned23 : plan23.ok (S13.get 23) = true := by decide +kernel
theorem planned24 : plan24.ok (S13.get 24) = true := by decide +kernel
theorem planned25 : plan25.ok (S13.get 25) = true := by decide +kernel
theorem planned26 : plan26.ok (S13.get 26) = true := by decide +kernel
theorem planned27 : plan27.ok (S13.get 27) = true := by decide +kernel
theorem planned28 : plan28.ok (S13.get 28) = true := by decide +kernel
theorem planned29 : plan29.ok (S13.get 29) = true := by decide +kernel
theorem planned30 : plan30.ok (S13.get 30) = true := by decide +kernel
theorem planned31 : plan31.ok (S13.get 31) = true := by decide +kernel
theorem planned32 : plan32.ok (S13.get 32) = true := by decide +kernel
theorem planned33 : plan33.ok (S13.get 33) = true := by decide +kernel
theorem planned34 : plan34.ok (S13.get 34) = true := by decide +kernel
theorem planned35 : plan35.ok (S13.get 35) = true := by decide +kernel
theorem planned36 : plan36.ok (S13.get 36) = true := by decide +kernel
theorem planned37 : plan37.ok (S13.get 37) = true := by decide +kernel
theorem planned38 : plan38.ok (S13.get 38) = true := by decide +kernel
theorem planned39 : plan39.ok (S13.get 39) = true := by decide +kernel
theorem planned40 : plan40.ok (S13.get 40) = true := by decide +kernel
theorem planned41 : plan41.ok (S13.get 41) = true := by decide +kernel
theorem planned42 : plan42.ok (S13.get 42) = true := by decide +kernel
theorem planned43 : plan43.ok (S13.get 43) = true := by decide +kernel
theorem planned44 : plan44.ok (S13.get 44) = true := by decide +kernel
theorem planned45 : plan45.ok (S13.get 45) = true := by decide +kernel

theorem planned : ∀ k < 46, ∃ p : Plan, p.ok (S13.get k) = true := by
  intro k hk
  interval_cases k
  · exact ⟨_,planned0⟩
  · exact ⟨_,planned1⟩
  · exact ⟨_,planned2⟩
  · exact ⟨_,planned3⟩
  · exact ⟨_,planned4⟩
  · exact ⟨_,planned5⟩
  · exact ⟨_,planned6⟩
  · exact ⟨_,planned7⟩
  · exact ⟨_,planned8⟩
  · exact ⟨_,planned9⟩
  · exact ⟨_,planned10⟩
  · exact ⟨_,planned11⟩
  · exact ⟨_,planned12⟩
  · exact ⟨_,planned13⟩
  · exact ⟨_,planned14⟩
  · exact ⟨_,planned15⟩
  · exact ⟨_,planned16⟩
  · exact ⟨_,planned17⟩
  · exact ⟨_,planned18⟩
  · exact ⟨_,planned19⟩
  · exact ⟨_,planned20⟩
  · exact ⟨_,planned21⟩
  · exact ⟨_,planned22⟩
  · exact ⟨_,planned23⟩
  · exact ⟨_,planned24⟩
  · exact ⟨_,planned25⟩
  · exact ⟨_,planned26⟩
  · exact ⟨_,planned27⟩
  · exact ⟨_,planned28⟩
  · exact ⟨_,planned29⟩
  · exact ⟨_,planned30⟩
  · exact ⟨_,planned31⟩
  · exact ⟨_,planned32⟩
  · exact ⟨_,planned33⟩
  · exact ⟨_,planned34⟩
  · exact ⟨_,planned35⟩
  · exact ⟨_,planned36⟩
  · exact ⟨_,planned37⟩
  · exact ⟨_,planned38⟩
  · exact ⟨_,planned39⟩
  · exact ⟨_,planned40⟩
  · exact ⟨_,planned41⟩
  · exact ⟨_,planned42⟩
  · exact ⟨_,planned43⟩
  · exact ⟨_,planned44⟩
  · exact ⟨_,planned45⟩

end ContactProofs.Search
