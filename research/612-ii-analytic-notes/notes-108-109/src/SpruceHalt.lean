import SprucePush
namespace E612.Spruce
open HalfCore
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r d t M p q h f g s z k D X B A E J : Int} {a u v w : Seq} {i j n : Nat}

theorem fall (hr : 2≤r) (a : r*(f-p)≤h-q-2) (b : 0<q-p+f-h) :
    f<p := by
  by_cases v : p≤f
  · have :=Int.mul_nonneg (show 0≤r-1 by omega) (show 0≤f-p by omega);grind
  omega

theorem halt (c : Briar.Field r d M n a u w) (b : Law r a u v n)
    (x : 0<send v i) (y : 0<last v i) :
    due v (i+4)+last v i≤cash v (i+4) := by
  by_cases h : cash v (i+4)<due v (i+4)+last v i
  · obtain ⟨j,k,m,l⟩:=relay c.toScalar b x y
    obtain ⟨j',m',_⟩:=push c.toScalar b (room c b i) (Int.le_of_lt m) l
      (show 0<1 by decide) (by omega)
    have f : Briar.Fit r d (oddAt u i) (evenAt u i) (oddAt a i) (evenAt a i) 3 :=
      Briar.fieldFit c (by decide) (by
        intro z e
        rcases (show z=0 ∨ z=1 ∨ z=2 by omega) with rfl|rfl|rfl
        · simpa using warming c b j
        · exact warming c b k
        · exact warming c b j')
    have R:=Briar.read f (i:=0) (by decide)
    have S:=Briar.reserve R
    simp only [oddAt,evenAt,Nat.reduceMul,Nat.reduceAdd,Nat.add_zero,Nat.add_assoc] at R S
    have a1:=R.l;have a2:=R.a;have a3:=R.b
    have x1:=R.xlo;have x2:=R.uhi
    have e:=fall c.hr (r:=r) (f:=u (i+3)) (p:=u i) (h:=u (i+2)) (q:=u (i+1))
      (by rw [Int.mul_sub];omega) m
    rw [show i+4+1=i+5 by omega] at m'
    omega
  omega

theorem fixed (c : Briar.Field r d M n a u w) (b : Law r a u v n)
    (i : Nat) :
    last v (i+2)=max 0 (due v (i+4)-cash v (i+4)+last v i) := by
  have j : last v (i+2)=max 0 (due v (i+4)-cash v (i+4)+send v (i+2)) := by
    unfold last;rw [show i+2+2=i+4 by omega]
  rw [j]
  have lo : send v (i+2)≤last v i:=by
    have :=(small v i).1
    unfold last; unfold send; unfold send at this;omega
  by_cases x : 0<send v i
  · by_cases y : 0<last v i
    · have :=halt c b x y;omega
    have :=(small v (i+2)).1;omega
  have :=(small v i).1
  unfold last; unfold send at *;omega

theorem spare (c : Briar.Field r d M n a u w) (b : Law r a u v n)
    (i : Nat) :
    rest v i=max 0 (cash v (i+4)-last v i-due v (i+4)) := by
  unfold rest first
  rw [fixed c b,show i+2+2=i+4 by omega];omega

theorem account (v : Seq) (i : Nat) :
    v (i+4)=hole v (i+3)-rest v i+
      (last v (i+1)-first v (i+2))-(last v i-first v (i+1)) := by
  simp only [hole,rest,first,Nat.add_assoc,Nat.reduceAdd]
  have m : need v (i+4)-cash v (i+4)=v (i+4) := by unfold need cash;omega
  omega

end E612.Spruce
