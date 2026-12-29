import BriarPressure
namespace E612.Briar
open HalfCore Large
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {r d t M : Int} {a u g : Seq} {i k n j m : Nat}

def unit (g : Seq) (i : Nat) := max (g i) 0
def unused (g : Seq) (i : Nat) :=
  max (-g (i+1)) 0 - max (unit g i) (unit g (i+2))

def pass (u g : Seq) (i : Nat) :=
  2*(u (i+2)*unit g (i+1)-u (i+1)*unit g (i+2))
  -(u (i+3)-u (i+1)+u (i+2))*min (unit g (i+1)) (unit g (i+3))
  +(u i-u (i+2)+u (i+1))*min (unit g i) (unit g (i+2))

def send (y p q h f l v w : Int) :=
  2*(q-p-h)*v+(y-q+p)*min v l+(f-q+h)*min v w

def bill (u g : Seq) (i : Nat) :=
  send (u i) (u (i+1)) (u (i+2)) (u (i+3)) (u (i+4))
      (unit g i) (unit g (i+2)) (unit g (i+4)) -
    2*u (i+2)*unused g (i+1)

theorem available (a₀ : ∀ j, g j+g (j+1)≤0) (i : Nat) :
    0≤unused g i := by
  have :=a₀ i;have z:=a₀ (i+1)
  rw [show i+1+1=i+2 by omega] at z
  unfold unused unit;omega

theorem divergence (u g : Seq) (i : Nat) :
    2*u (i+2)*g (i+2)=bill u g i+pass u g (i+1)-pass u g i := by
  have m : max (unit g (i+1)) (unit g (i+3))=
      unit g (i+1)+unit g (i+3)-min (unit g (i+1)) (unit g (i+3)) := by omega
  have b : max (-g (i+2)) 0=unit g (i+2)-g (i+2) := by unfold unit;omega
  simp only [bill,send,unused,pass,Nat.add_assoc,Nat.reduceAdd,m,b,
    show min (unit g (i+2)) (unit g i)=min (unit g i) (unit g (i+2)) by omega]
  grind only

theorem chainSum (f : Field r d M n a u g) (i k : Nat) :
    2*M*total (bal r a u) (i+2) k =
    total (bill u g) i k + pass u g (i+k) - pass u g i := by
  induction k generalizing i with
  | zero => simp [total]
  | succ k ih =>
    have h:=ih (i+1)
    rw [show i+1+2=i+2+1 by omega,show i+1+k=i+(k+1) by omega] at h
    rw [total,total,Int.mul_add,h]
    have v:=divergence u g i
    have b:=f.prod (i+2)
    unfold bal
    grind

theorem cycle (f : Field r d M n a u g) (hd : d=t*(3*r-1)) :
    total (bill u g) 0 n = 2*M*((3*r-1)*(r*t*n-total a 0 n)) := by
  have p : per n (bal r a u) := by intro j;unfold bal;rw [f.pa,f.pu]
  have v:=chainSum f 0 n
  rw [around p (0+2),calcTotal f.toScalar hd,Nat.zero_add] at v
  have e : pass u g n=pass u g 0 := by
    simp only [pass,unit, Nat.zero_add,show n+1=1+n by omega,show n+2=2+n by omega,
      show n+3=3+n by omega, f.pg 1, f.pg 2, f.pg 3, f.pu 1, f.pu 2, f.pu 3,show u n=u 0 by simpa using f.pu 0,
      show g n=g 0 by simpa using f.pg 0]
  omega
end E612.Briar
