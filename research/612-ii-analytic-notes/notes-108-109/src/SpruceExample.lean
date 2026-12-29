import SprucePrice
namespace E612.Spruce
open HalfCore
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r d t M p q h f g s z k D X B A E J : Int} {a u v w : Seq} {i j n : Nat}

def ringA (r : Int) (i : Nat) : Int :=
  match i%9 with
  | 0 => 4*r
  | 1 => 22*r+7
  | 2 => r
  | 3 => 4*r-14
  | 4 => 22*r+8
  | 5 => r+30
  | 6 => 27*r-9
  | 7 => 27*r-9
  | _ => r-8
def ringU (r : Int) (i : Nat) : Int :=
  match i%9 with
  | 0 => 8
  | 1 => 16
  | 2 => 2
  | 3 => 3
  | 4 => 33
  | 5 => 23*r+38
  | 6 => 28*r+21
  | 7 => 28*r-17
  | _ => 5*r-8
def ringK (r : Int) (i : Nat) : Int :=
  match i%9 with
  | 0 => (4*r+7)/8
  | 1 => (22*r+22)/16
  | 2 => (r+1)/2
  | 3 => (4*r-12)/3
  | 4 => (22*r+40)/33
  | _ => 1

theorem ringBound (e : 16≤r) (i : Nat) :
    1≤ringA r i ∧ ringA r i≤2*(9*(3*r-1)) ∧ 0<ringU r i ∧
    (ringK r i-1)*ringU r i<ringA r i ∧ ringA r i≤ringK r i*ringU r i ∧
    1≤ringK r i := by
  have z:=Nat.mod_lt i (show 0<9 by decide)
  unfold ringA ringK ringU
  generalize i%9=j at *
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp <;> omega
  | _+9 => omega

theorem ringJoin (e : 16≤r) (i : Nat) :
    ringK r i+ringK r (i+1)≤2*r ∧
    ringA r i+ringA r (i+1)+ringA r (i+2)=9*(3*r-1)+ringU r (i+1) := by
  have z:=Nat.mod_lt i (show 0<9 by decide)
  unfold ringA ringK ringU
  rw [Nat.add_mod i 1 9,Nat.add_mod i 2 9]
  generalize i%9=j at *
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => simp <;> omega
  | _+9 => omega

theorem ringRules (e : 16≤r) : Checks r (ringA r) (ringU r) := by
  intro i
  obtain ⟨_,_,g,_,p,_⟩:=ringBound e i
  obtain ⟨_,_,_,h,k,_⟩:=ringBound e (i+1)
  obtain ⟨_,_,u,_,v,m⟩:=ringBound e (i+2)
  have b:=(ringJoin e i).1
  have d:=(ringJoin e (i+1)).1
  rw [show i+1+1=i+2 by omega] at d
  have :=Int.mul_le_mul_of_nonneg_right
    (show ringK r i≤2*r-ringK r (i+1) by omega) (Int.le_of_lt g)
  have :=Int.mul_le_mul_of_nonneg_right
    (show ringK r (i+2)≤2*r-ringK r (i+1) by omega) (Int.le_of_lt u)
  exact ⟨_,h,k,by omega,by omega⟩

theorem family (e : 16≤r) :
    ∃ M w,Briar.Field r (9*(3*r-1)) M 9 (ringA r) (ringU r) w := by
  have pa : per 9 (ringA r) := by intro i;unfold ringA;rw [Nat.add_mod_right]
  have pu : per 9 (ringU r) := by intro i;unfold ringU;rw [Nat.add_mod_right]
  exact Briar.setUp (by omega) (by decide) pa pu (fun i=>(ringBound e i).1)
    (fun i=>(ringBound e i).2.2.1) (fun i=>(ringJoin e i).2) (ringRules e)

theorem necessary (e : 16≤r) :
    let v:=bal r (ringA r) (ringU r)
    hole v 0=r+7 ∧ send v 0=r ∧ send v 2=0 ∧ last v 0=r-14 ∧ 0<last v 0 ∧
    rest v 0=10*r+6 := by
  obtain ⟨_,_,c⟩:=family e
  let v:=bal r (ringA r) (ringU r)
  have m : v 5≤0 := by
    change r+30-r*(23*r+38)≤0
    have :=Int.mul_nonneg (show 0≤r by omega) (show 0≤23*r by omega);grind
  have j : due v 4=0 := by
    have :=(small v 4).2.2.2.2.2.2
    unfold due need at *
    rw [show 4+1=(5:Nat) by decide] at this ⊢
    omega
  have z : rest v 0=max 0 (cash v 4-last v 0) := by
    rw [spare c (origin c.toScalar),j,Int.sub_zero]
  change hole v 0=r+7 ∧ send v 0=r ∧ send v 2=0 ∧ last v 0=r-14 ∧ 0<last v 0 ∧
    rest v 0=10*r+6
  rw [z]
  simp only [last,send,hole,due,need,cash,v,bal,ringA,ringU,
    Nat.reduceAdd,Nat.reduceMod]
  omega

end E612.Spruce
