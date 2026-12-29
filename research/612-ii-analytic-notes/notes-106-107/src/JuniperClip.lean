import JuniperLimit
namespace E612.Juniper
open Large HalfCore Quoin Cedar
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r t d x y z a b c i j k l p q m n R u v h : Int}
variable {A B C X Y Z U V : Pt}
variable {W F : Cost} {P : Price}
def trim (W : Cost) (P : Price) (h a x n : Int) :=
  max (W a x-h) (min (P a x n) (W a x+h))

theorem capStep (s : 0≤h) (v : p≤a) (w : b≤q) (l : p-q≤c) (d : a-b≤c+h) :
    max (a-h) (min p (a+h)) - max (b-h) (min q (b+h))≤c := by omega

theorem trimLaw (H : Range r t) (w : fits r t W) (s : Beach.smooth W)
    (l : Law r t W P) (g : cover r t h) (z : 0≤h) : Law r t W (trim W P h) := by
  constructor
  · intro a x m n e
    have :=l.up a x m n e;unfold trim;omega
  · intro a x v k
    have :=l.base a x v k;unfold trim;omega
  intro a X b i j k
  have x : width r t X.a :=⟨k.good.1,k.good.2.1⟩
  have e:=l.base _ _ k.lw x
  have f:=l.base _ _ x k.rw;have :=middle r t
  have z1:=l.step _ _ _ _ _ k
  by_cases u : X.k≤r
  · have :=easy k.lhs u;have :=easy k.rhs u
    have :=l.up a X.a (mid r t) (limit r t-load r t X a i) (by omega)
    have :=l.up X.a b (load r t X b j) (mid r t) (by omega)
    unfold trim;omega
  have m : r<X.k := by omega
  have :=big k.lhs m;have :=big k.rhs m
  have :=l.up a X.a (limit r t-load r t X a i) (mid r t) (by omega)
  have :=l.up X.a b (mid r t) (load r t X b j) (by omega)
  have :=debt H w s k m;have :=g _ _ _ _ _ k m
  exact capStep z (by omega) (by omega) z1 (by omega)

structure Band (r t h : Int) (W : Cost) (P : Price) : Prop where
  base : fence r t W
  soft : Beach.smooth W
  price : Law r t W P
  radius : ∀ a x n, W a x-h≤P a x n ∧ P a x n≤W a x+h

theorem narrow (H : Range r t) (q : Slim r t) (u : ¬Counter r t) (g : cover r t h)
    (z : 0≤h) : ∃ W P, Band r t h W P := by
  obtain ⟨W,f,s,w⟩:=choose H u
  obtain ⟨P,l⟩:=extend H q u w f
  refine ⟨W,trim W P h,w,s,trimLaw H f s l g z,?_⟩
  intro a x n;unfold trim;omega
end E612.Juniper
