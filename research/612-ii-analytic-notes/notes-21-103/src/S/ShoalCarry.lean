import ShoalChoice
namespace E612.Shoal
open Sea Hill Bank Bridge Lake Beam Reef Port
set_option maxHeartbeats 16000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}
variable {e f g i j l o θ ρ ξ η α β κ δ μ ν σ τ φ ψ ω ι ϵ κ₀ ζ π σ₀ ψ₀ ι₀ ν₀ δ₀ ξ₀ η₀ : Rat}


def bandSum (r x h : Int) :=
     2*Lake.fee (12*r) x h+7*Lake.fee (36*r) x h+17*Lake.fee (66*r) x h+
     58*Lake.fee (90*r) x h+80*Lake.fee (108*r) x h+60*Lake.fee (135*r) x h
def debit (r x h : Int) :=
    624*(2*(x+2*r)*h+h*h)+26*r*bandSum r x h
def account (r x L h : Int) := 12*potential r x L-debit r x h

theorem transfer (hr : 16≤r) (i : 0≤h) (j : m≤h) (l : R≤x+m) :
    bandSum r R (h-m)≤bandSum r x h-12*(bandCost r x*m) := by
  have :=Lake.shift i j l (12*r)
  have :=Lake.shift i j l (36*r)
  have :=Lake.shift i j l (66*r)
  have :=Lake.shift i j l (90*r)
  have :=Lake.shift i j l (108*r)
  have :=Lake.shift i j l (135*r)
  unfold bandSum bandCost
  (repeat' split) <;> omega

theorem moveCost (hr : 16≤r) (i : 0≤h) (j : m≤h) (l : R≤x+m) :
    debit r R (h-m)+12*tax r x*m+624*(m*m)+1248*(h-m)*(x+m-R)≤debit r x h := by
  have :=Int.mul_le_mul_of_nonneg_left (transfer hr i j l) (by omega : 0≤26*r)
  unfold debit tax;grind

def interest (x R h m : Int) := 624*(m*m)+1248*(h-m)*(x+m-R)

theorem stepFund (s : Step r L x y z R p q w) (g : z≤R) (e : L≤x) (i : 0≤h) (j : p+q+w-27≤h) :
    account r x L h+interest x R h (p+q+w-27)≤account r R z (h-(p+q+w-27)) ∧
    624*((p+q+w-27)*(p+q+w-27))+2496*(h-(p+q+w-27))≤interest x R h (p+q+w-27) := by
  have :=s.right;have :=Lake.horizontal s e
  have :=terrain s g e
  have :=moveCost s.hr i j (by omega : R≤x+(p+q+w-27))
  have :=Int.mul_nonneg (by omega : 0≤h-(p+q+w-27)) (by omega : 0≤x+(p+q+w-27)-R-2)
  unfold account interest;constructor <;> grind

theorem hold (t : Below r A B X Y M N h) :
    account r A B h+624*(M+2*N)≤account r X Y (h-M) := by
  induction t with
  | stop => simp
  | @move L x y z R p q w X Y M N h a b s t ih =>
    have g : z≤R:=(Bank.ends (Lake.forget t)).1
    have :=(Lake.roof t).1
    have :=stepFund s.toStep g a b (by omega)
    rw [show h-(p+q+w-27+M)=h-(p+q+w-27)-M by omega]
    generalize hm : p+q+w-27=m at *
    rw [show 27-p-q-w= -m by omega]
    have f : m+2*max 0 (-m)≤m*m := by
      by_cases c : 0≤m
      · by_cases d : 1≤m
        · have :=Int.mul_nonneg c (by omega : 0≤m-1);rw [Int.max_eq_left (by omega : -m≤0)];grind
        rw [show m=0 by omega];decide
      have :=Int.mul_nonneg (by omega : 0≤ -m) (by omega : 0≤ -m-1)
      rw [Int.max_eq_right (by omega : 0≤ -m)];grind
    omega

theorem arrival (t : Below r A B X Y h N h) :
    12*potential r A B+624*(h+2*N) ≤12*potential r X Y+debit r A h := by
  have g : debit r X 0=0 := by simp [debit,bandSum,Lake.fee]
  have k:=hold t;unfold account at k
  rw [Int.sub_self,g] at k;omega
end E612.Shoal
