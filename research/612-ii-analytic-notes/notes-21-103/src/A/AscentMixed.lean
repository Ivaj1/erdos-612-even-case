import AscentPrice
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

theorem compare (h : 16≤r) (g : 1≤x) (l : 1≤L) :
    208*(x-L)-167*r≤price r (x-L) ∧ price r (x-L)≤208*(x-L)+167*r ∧
    364*(x-L)-84*(x+L-2)≤2*price r (x-L) ∧
    2*price r (x-L)≤364*(x-L)+84*(x+L-2) := by
  unfold price tail;omega

theorem signs (s : Word r a u) (neg : net r a i n<0)
    (l : small r a i) (f : small r a (i+n)) :
    728*(Excursion.E r a i n+a i+a (i+n+1))<8758*r+10712 ∧
    728*(2*Excursion.E r a i n+a i+a (i+n+1))<7258*r+9431 ∧
    728*Excursion.E r a i n<208*(D a i-D a (i+n))+334*r ∧
    2184*(Excursion.E r a i n+a i+a (i+n+1))<27002*r-53872 ∧
    2184*(2*Excursion.E r a i n+a i+a (i+n+1))<22400*r-45808 := by
  have :=compare s.hr (s.ha (i+1)) (s.ha i)
  have :=compare s.hr (s.ha (i+n+1)) (s.ha (i+n))
  have :=s.ha (i+1);have :=s.ha (i+n);have :=s.hr
  unfold small S at l f;unfold net D at neg
  unfold D;omega

theorem zeroGap (s : Word r a u) (neg : net r a i (3*k)<0)
    (l : small r a i) (f : small r a (i+3*k)) :
    6530*r-17264<5824*(k:Int) := by
  obtain ⟨p,_,t,_⟩:=signs s neg l f
  have d : ¬ ∀ h, h<k → 120*r+8<13*a (i+3*h+2) :=
    fun z=> (Int.not_le_of_gt neg) (through s z)
  simp only [Classical.not_forall,Int.not_lt] at d
  obtain ⟨j,b,c⟩:=d
  have e:=transitLow (k:=k) (i:=i) s ⟨j,b,c⟩
  have a0:=Excursion.run (j:=i) s (h:=j) (k:=k) (by omega)
  have :=s.triple (i+3*j);have :=s.hu (i+3*j);have :=s.hr
  unfold cut D S at e;unfold small S at l f;unfold D at t;unfold S at a0;omega

theorem oneGap (s : Word r a u) (neg : net r a i (3*k+1)<0)
    (l : small r a i) (f : small r a (i+(3*k+1))) :
    4346*r-16536<5824*(k:Int) ∧ 12310*r+36400<17472*(k:Int) := by
  have :=signs s neg l f
  have :=s.hu i
  have :=shiftOne s i k;omega

theorem twoGap (s : Word r a u) (neg : net r a i (3*k+2)<0)
    (l : small r a i) (f : small r a (i+(3*k+2))) :
    5802*r-23088<5824*(k:Int) ∧ 16678*r+10864<17472*(k:Int) := by
  have z:=signs s neg l f
  have :=s.hu i;have h : 1≤u (i+2):=s.hu (i+1);have :=s.hr
  by_cases e : ∀ h, h≤k → a (i+3+3*h)≤11*r-9
  · have :=bill s e
    obtain ⟨v,w⟩:=ends s i k
    omega
  simp only [Classical.not_forall,Int.not_le] at e
  obtain ⟨m,e,w⟩:=e
  have :=middle (j:=i) s e;omega
end E612.Ascent
