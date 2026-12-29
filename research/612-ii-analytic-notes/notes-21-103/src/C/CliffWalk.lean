import CliffUnit
import CliffMix
namespace E612.Cliff
set_option maxHeartbeats 3200000
set_option linter.unusedVariables false
variable {r x y b p q w m u v k f g l a j z h d s t e i n o : Int}

theorem stepRate (v : Shift r b) (c : Rate r b x p q w) (a : 0<2*q-p-w) :
    (fee r b (x+1)-fee r b x)*(2*q-p-w)≤1000*(51*(p+q+w-27)-2*(q-w)+13*(q-p)) ∧
    51000*(27-p-q-w)≤(mass r b (x+1)-mass r b x)*(2*q-p-w) := by
  refine ⟨(leftUnit v c.1 (by omega)).1,?_⟩
  have f:=rightUnit (x:=x) v
  by_cases e : p+q+w≤26
  · obtain ⟨i,u⟩:=c.2 e
    rcases u with ⟨o,j⟩ | ⟨o,j⟩
    · rw [f.2.2.1 j];omega
    have := Int.mul_le_mul_of_nonneg_right (f.2.2.2 j) (show 0≤2*q-p-w by omega)
    omega
  have :=Int.mul_nonneg f.1 (show 0≤2*q-p-w by omega)
  omega

theorem cumulative (F : Int → Int) (a : d≤x) (i : ∀ j, d≤j → j<x → (F (j+1)-F j)*s≤t) :
    (F x-F d)*s≤(x-d)*t := by
  suffices v : ∀ n : Nat, d+(n:Int)≤x → (F (d+n)-F d)*s≤(n:Int)*t by
    have u:=v (x-d).toNat (by omega)
    rwa [show ((x-d).toNat:Int)=x-d by omega,show d+(x-d)=x by omega] at u
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    have :=ih (by omega)
    have :=i (d+n) (by omega) (by omega)
    rw [Int.natCast_succ,←Int.add_assoc];grind

def Carry (r b x h d l v : Int) :=
  v+1000*(h-l)≤fee r b d-fee r b x ∧ v≤mass r b x-mass r b d

theorem transit (u : Fit r b x y p q w) (o : Fit r b d z p q w)
    (a : d≤x) (e : x-d=k*(2*q-p-w)) (f : z-y=k*(q-p)) :
    Carry r b x (2*x+15*y) d (2*d+15*z) (51000*k*(27-p-q-w)) := by
  have h:=u.hq;have :=u.first;have :=u.top
  have g : 0<2*q-p-w :=by omega
  have j (i : Int) (m : d≤i) (n : i<x) :=stepRate u.phase (between u o m n) g
  have t:=cumulative (fee r b) (s:=2*q-p-w)
    (t:=1000*(51*(p+q+w-27)-2*(q-w)+13*(q-p))) a (fun i m n=>(j i m n).1)
  have w0:=cumulative (mass r b) (s:=-(2*q-p-w))
    (t:= -(51000*(27-p-q-w))) a (by
      intro i m n
      rw [Int.mul_neg];have :=(j i m n).2;omega)
  rw [e] at t w0
  have ft : fee r b x-fee r b d≤1000*k*(51*(p+q+w-27)-2*(q-w)+13*(q-p)) := by
    by_cases q0 : fee r b x-fee r b d≤1000*k*(51*(p+q+w-27)-2*(q-w)+13*(q-p))
    · exact q0
    have :=Int.mul_pos (show 0<fee r b x-fee r b d-1000*k*(51*(p+q+w-27)-2*(q-w)+13*(q-p)) by omega) g
    grind
  have mg : 51000*k*(27-p-q-w)≤mass r b x-mass r b d := by
    by_cases q0 : 51000*k*(27-p-q-w)≤mass r b x-mass r b d
    · exact q0
    have :=Int.mul_pos (show 0<51000*k*(27-p-q-w)-(mass r b x-mass r b d) by omega) g
    grind
  unfold Carry
  grind

theorem limits (v : Shift r b) (a : d≤x) :
    0≤fee r b x-fee r b d ∧ fee r b x-fee r b d≤2420*(x-d) ∧
    0≤mass r b x-mass r b d ∧ mass r b x-mass r b d≤2685*(x-d) := by
  have g (i : Int) := (leftUnit (x:=i) v (plain (by decide : (0:Int)<1) (by decide : (2420:Int)*1≤2420)) (by decide)).2
  have := cumulative (fee r b) (s:=1) (t:=2420) a (by intro i _ _;have :=g i;omega)
  have := cumulative (fee r b) (s:= -1) (t:=0) a (by intro i _ _;have :=g i;omega)
  have := cumulative (mass r b) (s:=1) (t:=2685) a (by intro i _ _;have :=rightUnit (x:=i) v;omega)
  have := cumulative (mass r b) (s:= -1) (t:=0) a (by intro i _ _;have :=rightUnit (x:=i) v;omega)
  omega
end E612.Cliff
