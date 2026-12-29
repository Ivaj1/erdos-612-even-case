import SpruceCycle
namespace E612.Spruce
open HalfCore
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r d t M p q h f g s z k D X B A E J : Int} {a u v w : Seq} {i j n : Nat}

theorem tall (c : Scalar r d n a u) (b : Law r a u v n)
    (x : 0<hole v i) :
    0<v (i+1) ∧ u i+u (i+2)<u (i+1) := by
  rw [simpleHole] at x
  have e : cash v i + cash v (i+2)<v (i+1) := by omega
  have pos : 0<v (i+1) := by unfold cash at *;omega
  have z:=b.near i
  have w:=b.near (i+1)
  rw [show i+1+1=i+2 by omega] at w
  have y:=Int.mul_lt_mul_of_pos_left e (c.hu (i+1))
  have m:=Int.mul_le_mul_of_nonneg_left
    (show -v i-v (i+2)≤cash v i+cash v (i+2) by unfold cash;omega)
    (Int.le_of_lt (c.hu (i+1)))
  refine ⟨pos,?_⟩
  by_cases q : u (i+1)≤u i+u (i+2)
  · have :=Int.mul_le_mul_of_nonneg_right q (Int.le_of_lt pos);grind
  omega

theorem separate (c : Briar.Field r d M n a u w) (b : Law r a u v n)
    (x : 0<hole v i) :
    hole v (i+1)=0 ∧ hole v (i+2)=0 := by
  obtain ⟨x1,x2⟩:=tall c.toScalar b x
  have m :=warming c b x1
  constructor
  · have :=(small v (i+1)).2.2.2.2.2.1
    by_cases j : 0<hole v (i+1)
    · have :=warming c b (tall c.toScalar b j).1
      have h:=c.adj (i+1)
      omega
    omega
  have :=(small v (i+2)).2.2.2.2.2.1
  by_cases j : 0<hole v (i+2)
  · obtain ⟨p,q⟩:=tall c.toScalar b j
    rw [show i+2+1=i+3 by omega] at p q
    have f : Briar.Fit r d (oddAt u i) (evenAt u i) (oddAt a i) (evenAt a i) 2 :=
      Briar.fieldFit c (by decide) (by
        intro z e
        rcases (show z=0 ∨ z=1 by omega) with rfl|rfl
        · simpa using m
        · exact warming c b p)
    have y:=apart f.toChain (i:=0) (by decide)
    simp only [peak,oddAt,evenAt,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero,Nat.add_assoc] at y
    rw [show i+2+2=i+4 by omega] at q
    omega
  omega

def score (v z : Seq) (i : Nat) :=
  z i*need v (i+1)-max (z i) (z (i+2))*cash v (i+2)
def pick (v : Seq) (i : Nat) := if 0<hole v i then (1:Int) else 0

theorem selected (c : Briar.Field r d M n a u w) (b : Law r a u v n)
    (i : Nat) : score v (pick v) i=hole v i+
      pick v i*cash v i-pick v (i+2)*cash v (i+2) := by
  have s:=separate c b (i:=i)
  have :=(small v i).2.2.2.2.2.1
  unfold score pick
  by_cases z : 0<hole v i
  · rw [ite_eq_left z,ite_eq_right (show ¬0<hole v (i+2) by omega),Int.one_mul,Int.one_mul,Int.zero_mul, show max (1:Int) 0=1 by decide,Int.one_mul]
    unfold hole due at *
    omega
  rw [ite_eq_right z]
  have h : hole v i=0 := by omega
  rw [h,Int.zero_mul,Int.zero_mul]
  split <;> simp [show max (0:Int) 1=1 by decide]

end E612.Spruce
