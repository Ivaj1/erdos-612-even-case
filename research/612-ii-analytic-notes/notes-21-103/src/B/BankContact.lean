import BankPrice
namespace E612.Bank
open Bridge Harbor Link Hill Reef
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int} {i n k : Nat} {a u : Harbor.Seq}

def near (r x y p q : Int) := ∃ i, (i-1)*p<x ∧ x≤i*p ∧ i≤2*r ∧
   x+max 0 (y-(2*r-i)*q)≤i*p

structure Window (r L x y z R p q w : Int) : Prop extends Step r L x y z R p q w where
  a : near r x y p q
  b : ∃ j, HalfCore.Contact r x y z p q w j
  c : near r z y w q

theorem invert (s : Window r L x y z R p q w) : Window r R z y x L w q p := by
  obtain ⟨m,e,t,f,j⟩:=s.b
  exact ⟨flip s.toStep,s.c,⟨m,e,t,f,by omega⟩,s.a⟩

theorem full (s : Word 9 r a u) (cc : HalfCore.Checks r a u)
    (v : edge (chooseMark r a) i) :
    Window r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))
      (u (i+1)) (u (i+2)) (u (i+3)) := by
  have g := cc (i+1)
  have f := cc (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at g f
  refine ⟨make s v,?_,g,?_⟩
  · obtain ⟨m,e,t,l,j⟩:=cc i
    exact ⟨m,e,t,l,by omega⟩
  obtain ⟨m,e,t,l,j⟩:=f
  exact ⟨m,e,t,l,by omega⟩
end E612.Bank
