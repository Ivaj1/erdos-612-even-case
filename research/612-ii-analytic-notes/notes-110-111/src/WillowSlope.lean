import Std
namespace E612.Willow
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
set_option linter.unusedVariables false
variable {r N E X Y Z B D L u v f g h q j i n m : Int}

/-- All coordinates are scaled by the same positive integer. -/
structure Site (N E B : Int) where
  X : Int
  Y : Int
  Z : Int
  D : Int
  sum : X+Y+Z=27*N
  low : X≤N-B+E
  scale : 10^8*E≤N
  pos : 0≤E
  mass : 0<N

def pair (s : Site N E B) (q h : Int) :=
  h*s.Y + q*s.Z ≤ h*q*(2*N+B)+h*E

def inside (s : Site N E B) (l q h Q W : Int) :=
  s.Z≤l*s.D+E ∧ pair s q h ∧
  (Q-W)*s.D-(Q-2)*B≤(2*Q-25)*N+E

def band (i : Int) :=
  let l := (i+2)/2
  let q := 13-i/4
  let d := 26-2*q
  let h := if i=2*d then (10:Int)^12 else (q*i+i-2*d-1)/(i-2*d)
  let Q := max 15 ((52-i+2)/3)
  let W := (Q*(i+1)+4*Q-52+i)/(4*Q-52+i+1)
  (l,q,h,Q,W)

def active (s : Site N E B) (i : Int) :=
  let (l,q,h,Q,W):=band i
  inside s l q h Q W

def margin (i : Int) :=
  let (l,q,h,Q,W):=band i
  10000*((Q-W)*(26-2*q)*h-l*(h-q)*(2*Q-25)) /
    ((Q-W)*(q-1)*h+l*(h-q)*(Q-2)) - 1

theorem core (s : Site N E B) (lo : 4≤i) (hi : i≤11)
    (m : active s i) : margin i*N≤10000*B := by
  have w:=s.sum;have x:=s.low;have y:=s.scale;have e:=s.pos;have n:=s.mass
  rcases (show i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 ∨ i=11 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show margin 4= 60 by decide]
    change inside s 3 12 1000000000000 16 5 at m
    unfold inside pair at m;omega
  · rw [show margin 5= 221 by decide]
    change inside s 3 12 60 16 6 at m
    unfold inside pair at m;omega
  · rw [show margin 6= 89 by decide]
    change inside s 4 12 36 16 6 at m
    unfold inside pair at m;omega
  · rw [show margin 7= 239 by decide]
    change inside s 4 12 28 15 8 at m
    unfold inside pair at m;omega
  · rw [show margin 8= 221 by decide]
    change inside s 5 11 1000000000000 15 8 at m
    unfold inside pair at m;omega
  · rw [show margin 9= 149 by decide]
    change inside s 5 11 99 15 9 at m
    unfold inside pair at m;omega
  · rw [show margin 10= -1 by decide]
    change inside s 6 11 55 15 9 at m
    unfold inside pair at m;omega
  · rw [show margin 11= 174 by decide]
    change inside s 6 11 41 15 9 at m
    unfold inside pair at m;omega

theorem gain : 1150≤margin 4+margin 5+margin 6+margin 7+margin 8+margin 9+margin 10+margin 11 := by
  decide

end E612.Willow
