import HalfCore
namespace E612.Slate
open HalfCore
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r t m c h x y z p q w L R e D F G K H B : Int}
variable {a u v : Seq} {i j k n : Nat}

def law (r t : Int) (a u : Seq) :=
  ∀ i, a i+a (i+1)+a (i+2)=t*(3*r-1)+u (i+1)

def face (a : Seq) (i : Nat) := a (i+1)-a i
def tax (r t m : Int) (a u : Seq) (i : Nat) :=
  a (i+1)-m*u (i+1)-(r-m)*t
def phase (m c x : Int) := (m*x+c)%(3*m-1)
def fold (m c x : Int) := (m*x+c)/(3*m-1)

theorem one (m : Int) (g : law r t a u) (i : Nat) :
    tax r t m a u i=(3*m-1)*(r*t-a (i+1))+m*(face a i-face a (i+1)) := by
  have :=congrArg (fun z=>m*z) (g i)
  unfold tax face;grind

theorem triple (m : Int) (g : law r t a u) (i : Nat) :
    total (tax r t m a u) i 3=u (i+2)-t+m*(3*t-u (i+1)-u (i+2)-u (i+3)) := by
  have :=g (i+1)
  simp only [total,tax];grind

theorem book (m : Int) (g : law r t a u) (i n : Nat) :
    total (tax r t m a u) i n =
      (3*m-1)*(r*t*n-total a (i+1) n)+m*(face a i-face a (i+n)) := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    rw [total,one m g i,ih,total,Int.natCast_succ,show i+1+n=i+(n+1) by omega]
    grind

theorem scaled (m : Int) (g : law r t a u) (p : per n a) (i : Nat) :
    total (tax r t m a u) i n=(3*m-1)*(r*t*n-total a 0 n) := by
  rw [book m g,around p];unfold face
  rw [show i+n+1=i+1+n by omega,p,p];grind

theorem correct (m c x : Int) : phase m c x+(3*m-1)*fold m c x=m*x+c :=
  Int.emod_add_mul_ediv _ _

theorem shift (m c : Int) (g : law r t a u) (i n : Nat) :
    total (tax r t m a u) i n - phase m c (face a i) + phase m c (face a (i+n)) =
      (3*m-1)*(r*t*n-total a (i+1) n+fold m c (face a i)-fold m c (face a (i+n))) := by
  have :=correct m c (face a i);have :=correct m c (face a (i+n))
  rw [book m g];grind
end E612.Slate
