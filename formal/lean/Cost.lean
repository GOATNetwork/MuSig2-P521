import Driver
namespace Audit
open Plan
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
-- Maximum-cost schedules. Rows are grouped by handler. Independent
-- invocations are batched: no data or cache order is asserted by batching.
infixr:65 " ;; " => Plan.seq
def row (i j : Nat) := block i j
def one (i : Nat) := row i i
def counted (i n : Nat) (body : Plan) :=
 (one i ;; one i) ;; loop n (one i ;; one i ;; body)
def init (d : Nat) :=
 row 1 3 ;; counted 4 d (one 5) ;; row 6 8
def driver (q d : Nat) :=
 loop q (row 8 36 ;; counted 37 d (one 38) ;; one 39)
-- Two intern calls per input; the shared streaming traversal is batched.
def intern (q words : Nat) :=
 loop (2*q) (one 40 ;; one 41 ;; one 41 ;; one 43) ;;
 loop words (one 41 ;; one 41 ;; one 42)
def lists (l m p : Nat) :=
 loop l (row 48 50 ;; one 51 ;; one 51 ;; one 53 ;; one 54 ;; one 54 ;; one 61) ;;
 loop m (one 51 ;; one 51 ;; one 52 ;; one 54 ;; one 54 ;; row 55 58 ;;
      counted 59 p (one 60))
def bindings (b p : Nat) :=
 loop b (row 66 70 ;; counted 71 p (one 72) ;; one 73)
def trie (n w : Nat) :=
 loop n (one 74 ;; counted 75 4 (counted 76 w (row 77 79)) ;; one 80)
def solve (p : Nat) :=
 counted 81 2 (
  counted 82 p (counted 83 p (one 84)) ;; one 85 ;;
  counted 86 p (one 87 ;; loop p (one 88) ;; row 89 90 ;;
     counted 91 p (one 92) ;; one 93 ;; counted 94 p (one 95) ;;
     counted 96 p (row 97 98 ;; counted 99 p (one 100))) ;;
  row 101 102 ;; counted 103 p (row 104 105)) ;;
 counted 106 p (one 107) ;; one 108

def body (u : Budget) (e : Work) :=
 init u.d ;; driver e.x.q u.d ;; intern e.x.q e.x.stream ;;
 lists e.x.lists e.keys u.p ;; loop e.weights (row 44 47) ;;
 loop e.chals (row 62 65) ;; bindings e.x.binds u.p ;; trie e.paths u.w ;; solve u.p

-- Static prices are reduced by the kernel against the literal source.
-- generated
@[simp] theorem cost1_3 : sum 1 3 = 54 := by decide +kernel
@[simp] theorem cost1_108 : sum 1 108 = 1462 := by decide +kernel
@[simp] theorem cost4_4 : sum 4 4 = 8 := by decide +kernel
@[simp] theorem cost5_5 : sum 5 5 = 22 := by decide +kernel
@[simp] theorem cost6_8 : sum 6 8 = 17 := by decide +kernel
@[simp] theorem cost8_36 : sum 8 36 = 517 := by decide +kernel
@[simp] theorem cost37_37 : sum 37 37 = 8 := by decide +kernel
@[simp] theorem cost38_38 : sum 38 38 = 22 := by decide +kernel
@[simp] theorem cost39_39 : sum 39 39 = 28 := by decide +kernel
@[simp] theorem cost40_40 : sum 40 40 = 7 := by decide +kernel
@[simp] theorem cost41_41 : sum 41 41 = 10 := by decide +kernel
@[simp] theorem cost42_42 : sum 42 42 = 11 := by decide +kernel
@[simp] theorem cost43_43 : sum 43 43 = 2 := by decide +kernel
@[simp] theorem cost44_47 : sum 44 47 = 41 := by decide +kernel
@[simp] theorem cost48_50 : sum 48 50 = 28 := by decide +kernel
@[simp] theorem cost51_51 : sum 51 51 = 10 := by decide +kernel
@[simp] theorem cost52_52 : sum 52 52 = 16 := by decide +kernel
@[simp] theorem cost53_53 : sum 53 53 = 8 := by decide +kernel
@[simp] theorem cost54_54 : sum 54 54 = 10 := by decide +kernel
@[simp] theorem cost55_58 : sum 55 58 = 65 := by decide +kernel
@[simp] theorem cost59_59 : sum 59 59 = 8 := by decide +kernel
@[simp] theorem cost60_60 : sum 60 60 = 20 := by decide +kernel
@[simp] theorem cost61_61 : sum 61 61 = 2 := by decide +kernel
@[simp] theorem cost62_65 : sum 62 65 = 51 := by decide +kernel
@[simp] theorem cost66_70 : sum 66 70 = 71 := by decide +kernel
@[simp] theorem cost71_71 : sum 71 71 = 8 := by decide +kernel
@[simp] theorem cost72_72 : sum 72 72 = 20 := by decide +kernel
@[simp] theorem cost73_73 : sum 73 73 = 27 := by decide +kernel
@[simp] theorem cost74_74 : sum 74 74 = 13 := by decide +kernel
@[simp] theorem cost75_75 : sum 75 75 = 8 := by decide +kernel
@[simp] theorem cost76_76 : sum 76 76 = 8 := by decide +kernel
@[simp] theorem cost77_79 : sum 77 79 = 40 := by decide +kernel
@[simp] theorem cost80_80 : sum 80 80 = 2 := by decide +kernel
@[simp] theorem cost81_81 : sum 81 81 = 8 := by decide +kernel
@[simp] theorem cost82_82 : sum 82 82 = 8 := by decide +kernel
@[simp] theorem cost83_83 : sum 83 83 = 8 := by decide +kernel
@[simp] theorem cost84_84 : sum 84 84 = 13 := by decide +kernel
@[simp] theorem cost85_85 : sum 85 85 = 3 := by decide +kernel
@[simp] theorem cost86_86 : sum 86 86 = 8 := by decide +kernel
@[simp] theorem cost87_87 : sum 87 87 = 5 := by decide +kernel
@[simp] theorem cost88_88 : sum 88 88 = 21 := by decide +kernel
@[simp] theorem cost89_90 : sum 89 90 = 20 := by decide +kernel
@[simp] theorem cost91_91 : sum 91 91 = 8 := by decide +kernel
@[simp] theorem cost92_92 : sum 92 92 = 31 := by decide +kernel
@[simp] theorem cost93_93 : sum 93 93 = 11 := by decide +kernel
@[simp] theorem cost94_94 : sum 94 94 = 8 := by decide +kernel
@[simp] theorem cost95_95 : sum 95 95 = 15 := by decide +kernel
@[simp] theorem cost96_96 : sum 96 96 = 8 := by decide +kernel
@[simp] theorem cost97_98 : sum 97 98 = 15 := by decide +kernel
@[simp] theorem cost99_99 : sum 99 99 = 8 := by decide +kernel
@[simp] theorem cost100_100 : sum 100 100 = 22 := by decide +kernel
@[simp] theorem cost101_102 : sum 101 102 = 13 := by decide +kernel
@[simp] theorem cost103_103 : sum 103 103 = 8 := by decide +kernel
@[simp] theorem cost104_105 : sum 104 105 = 43 := by decide +kernel
@[simp] theorem cost106_106 : sum 106 106 = 8 := by decide +kernel
@[simp] theorem cost107_107 : sum 107 107 = 9 := by decide +kernel
@[simp] theorem cost108_108 : sum 108 108 = 1 := by decide +kernel
end Audit
