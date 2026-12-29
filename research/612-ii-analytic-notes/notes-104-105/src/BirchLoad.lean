import BeachLift
namespace E612.Birch
open Large HalfCore Quoin Beach
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t p q w x y z k e : Int} {i n j m : Nat}
variable {A B C X Y Z J K S : Pt}
variable {v u : Nat → Pt} {a b : Seq}

def alone (r : Int) (X Y : Pt) := X.a+Large.tax r X Y≤X.k*X.u
structure Edge (r : Int) (X Y : Pt) : Prop where
  cap : X.k+Y.k≤2*r+1
  fst : alone r X Y
  snd : alone r Y X

theorem Edge.rev (h : Edge r X Y) : Edge r Y X := ⟨by have :=h.cap;omega,h.snd,h.fst⟩

structure Local (r t : Int) (X Y Z : Pt) : Prop where
  gX : Good r t X
  gY : Good r t Y
  gZ : Good r t Z
  eq : X.a+Y.a+Z.a=t*(3*r-1)+Y.u
  l : Edge r X Y
  f : Edge r Y Z

def err (r : Int) (X Y Z : Pt) :=
  X.a+Z.a-(2*r-Y.k)*(X.u+Z.u)-(Y.k*Y.u-Y.a)

theorem expand : err r X Y Z = X.a-(2*r-Y.k)*X.u+(Z.a-(2*r-Y.k)*Z.u)-(Y.k*Y.u-Y.a) := by
  unfold err;grind

theorem testAt (h : Local r t X Y Z) : Check r t X Y Z ↔ err r X Y Z≤0 := by
  have l:=h.l.snd;have f:=h.f.fst;have j:=h.gY.2.2.2.2.2.2
  rw [expand]
  unfold alone Large.tax at l f
  constructor
  · intro c
    have :=c.2.2;unfold Large.tax at this;omega
  intro g;exact ⟨h.gY,h.eq,by unfold Large.tax;omega⟩

def part (r : Int) (X Y : Pt) := X.a-(2*r-Y.k)*X.u
def room (Y : Pt) := Y.k*Y.u-Y.a
def rem (Y : Pt) := Y.a-(Y.k-1)*Y.u

theorem carry (h : Good r t X) (a₁ : Edge r X Y) (c : 0<part r X Y) :
    part r X Y+rem Y≤X.u := by
  have l : X.k+Y.k=2*r+1 := by
    by_cases b : X.k+Y.k≤2*r
    · have z:=Good.zero (X:=Y) h (by omega)
      unfold part at c;unfold Large.tax at z;omega
    have :=a₁.cap;omega
  have b:=a₁.fst
  unfold alone Large.tax at b
  have f : X.a+Y.a-(2*r-X.k)*Y.u≤X.k*X.u:=by omega
  rw [show 2*r-X.k=Y.k-1 by omega,show X.k=2*r-Y.k+1 by omega] at f
  unfold part rem;grind

theorem shortage (h : Local r t X Y Z) (b : 0<err r X Y Z) :
    err r X Y Z≤room Y ∧ Y.u+err r X Y Z+1≤X.u+Z.u := by
  have l:=h.l.snd;have f:=h.f.fst
  unfold alone Large.tax at l f
  have a: 1≤rem Y:=by unfold rem;have :=h.gY.2.2.2.2.2.1;omega
  rw [expand] at b ⊢
  have m:=carry h.gX h.l (by unfold part;omega)
  have j:=carry h.gZ h.f.rev (by unfold part;omega)
  have y: room Y+rem Y=Y.u := by unfold room rem;grind
  unfold room part at *
  omega
end E612.Birch
