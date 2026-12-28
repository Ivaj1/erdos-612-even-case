import External
/-! The exact split for each ordinary high only needs two preceding pairs.
The fact is uniform in the length of a component. -/
namespace E612.Discharge
open HalfCore
set_option maxHeartbeats 3100000
set_option linter.unusedVariables false
variable {r d : Int} {H L A X D R : Seq} {k i : Nat}

theorem shortAll (u : Exact r d H L A X k) (len : i+3≤k) :
    Short (req H L) (avail k H L) i := by
  by_cases b : peak H L (i+1)
  · have t := halves u (i:=i) (n:=1) (by omega)
    simp only [gain] at t
    unfold Short
    rw [show req H L (i+1)=0 from ite_eq_left b]
    omega
  by_cases c : peak H L (i+2)
  · have t := halves u (i:=i) (n:=2) (by omega)
    simp only [gain,Nat.add_assoc,Nat.reduceAdd] at t
    unfold Short
    rw [show req H L (i+2)=0 from ite_eq_left c]
    omega
  by_cases a : peak H L i
  · have t := leak u (i:=i+1) (by omega) b c (.inl ⟨by omega,by simpa using a⟩)
    have := avail_nn u (i:=i) (by omega)
    have := avail_nn u (i:=i+1) (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd] at t
    unfold Short
    rw [show req H L i=0 from ite_eq_left a]
    omega
  exact short u len a b c

def lastTwo (D R : Seq) (i : Nat) :=
  max 0 (max (D (i+1)-R (i+1)) (D i+D (i+1)-R i-R (i+1)))

theorem update (h : Short D R i) :
    lastTwo D R (i+1)=max 0 (lastTwo D R i+D (i+2)-R (i+2)) := by
  unfold Short at h
  unfold lastTwo
  rw [show i+1+1=i+2 by omega]
  omega

theorem memory (u : Exact r d H L A X k) (e : i+2≤k) :
    carry (req H L) (avail k H L) (i+2)=lastTwo (req H L) (avail k H L) i := by
  induction i with
  | zero => rw [carry,carry,carry]; unfold lastTwo; simp only [Nat.reduceAdd]; omega
  | succ i ih =>
    rw [update (shortAll u (i:=i) (by omega)),carry,ih (by omega)]

-- Exact charge identity for a periodic alternating component.
-- D is in half units, g is the price of the following ordinary high.
def service (D C g : Seq) (i : Nat) :=
    C (i+1)*g i+(D (i+1)-C (i+2))*g (i+1)

theorem accounting (D C g : Seq) (i n : Nat) :
    total (service D C g) i n =
      total (wt D g) (i+1) n + C (i+1)*g i-C (i+n+1)*g (i+n) := by
  induction n generalizing i with
  | zero => simp [total]
  | succ n ih =>
    rw [total,total,ih,show i+1+n=i+(n+1) by omega]
    unfold service wt
    grind

theorem cyclicService (D C g : Seq) (n : Nat) (pd : per n D) (pc : per n C) (pg : per n g) :
    total (service D C g) 0 n=total (wt D g) 0 n := by
  have w := accounting D C g 0 n
  rw [around (show per n (wt D g) by intro i; unfold wt; rw [pd,pg]),
    show 0+n+1=1+n by omega,pc 1,pg 0,Nat.zero_add] at w
  omega
end E612.Discharge
