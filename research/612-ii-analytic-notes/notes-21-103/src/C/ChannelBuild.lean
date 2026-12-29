import ChannelRows
namespace E612.Channel
open Mid (Window flip enough)
set_option maxHeartbeats 6500000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
variable {t r L x y z R p q w m u N : Int} {c b A B j : Rat}

open HalfCore (per Checks)
open Boxes (Forms)
variable {i n : Nat} {h k C D K a0 b0 : Int}

variable {f : Nat → Row}

theorem layout {u v : Int} (coin : Coin (r-188-14*u-18*v)) :
    ∃ C D K : Int, C=r-8+12*D ∧ r+4≤2*D ∧ 2*D≤r+5 ∧
      C+u≤9*K ∧ 7*K≤5*r+(D-v) := by
  obtain ⟨a,b,e,h,j,l,z,t⟩ := make coin
  let D := (r+4+e)/2
  have hD : 2*D=r+4+e := by unfold D;omega
  let C := r-8+12*D
  let K := (C+u+a)/9
  have := show 9*K=C+u+a by unfold K C;omega
  refine ⟨C,D,K,rfl,by omega,by omega,by omega,?_⟩
  unfold C at *;omega

structure Plan (r : Int) (n : Nat) (C D K : Int) : Prop where
  hr : 338+336*(n:Int)≤r
  c : C=r-8+12*D
  low : r+4≤2*D
  high : 2*D≤r+5
  kc : C+12+15*(n:Int)≤9*K
  kh : 7*K≤5*r+(D+1-7*(n:Int))

def xx (C : Int) (n i : Nat) := C+12+15*((n:Int)-i)
def ll (D : Int) (n i : Nat) := D+1-7*((n:Int)-i)
def front (C D : Int) (n i : Nat) := if i=0 then ll D n 0+xx C n 0 else 1
def run (r C D : Int) (n i : Nat) :=
  if i<n then drop r (ll D n i) (xx C n i) (front C D n i)
  else if i=n then lift r D C (front C D n i) else endRow r D C (ll D n 0)

theorem first (v : Plan r n C D K) (a : i≤n) :
    1≤ll D n i ∧ 2*ll D n i≤r+7 ∧ 6*r≤xx C n i ∧ xx C n i≤9*r ∧
    1≤front C D n i ∧ xx C n i≤9*K ∧ 7*K≤5*r+ll D n i := by
  rcases v with ⟨_,_,_,_,_,_⟩
  unfold front ll xx;split <;> omega

theorem view (a : i≤n) :
    (run r C D n i).l=ll D n i ∧ (run r C D n i).x=xx C n i ∧
    (run r C D n i).v=front C D n i ∧ 9≤(run r C D n i).p := by
  unfold run
  split
  · simp [drop]
  next b =>
    have j : i=n := by omega
    subst i
    simp [lift,ll,xx]

theorem lay (v : Plan r n C D K) (a : i+1<n+2) :
    Joined r (run r C D n i) (run r C D n (i+1)) := by
  have hr := v.hr;have hl:=v.low;have hu:=v.high;have hc:=v.c
  have g := first v (show i≤n by omega)
  by_cases b : i<n
  · rw [show run r C D n i=drop r (ll D n i) (xx C n i) (front C D n i) by simp [run,b]]
    have j := view (r:=r) (C:=C) (D:=D) (show i+1≤n by omega)
    have g1 := first v (show i+1≤n by omega)
    refine dropJoin (K:=K) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      (by omega) (by omega) ?_
    · unfold ll;omega
    refine ⟨?_,?_,?_,j.2.2.2,by omega⟩
    · unfold ll at *;omega
    · unfold xx at *;omega
    rw [j.2.2.1];simp [front]
  have := show i=n by omega
  subst i
  simp only [run, Nat.lt_irrefl,ite_false,ite_true, Nat.not_lt.mpr (Nat.le_succ n),
    Nat.succ_ne_self, Nat.add_one]
  exact liftJoin (by omega) (by omega) hc hl hu
    ⟨rfl,rfl,rfl,by simp only [endRow];omega,by omega⟩

theorem repeatWord (v : Plan r n C D K) :
    Word r (3*(n+2)) (seq (repeatRows (n+2) (run r C D n)))
      (inc (repeatRows (n+2) (run r C D n))) := by
  have hr := v.hr;have hl:=v.low;have hu:=v.high;have hc:=v.c
  refine circle (by omega) (by omega) (fun _ => lay v) ?_
  rw [show run r C D n (n+2-1)=endRow r D C (ll D n 0) by simp [run];intro;omega]
  have j := view (r:=r) (C:=C) (D:=D) (show 0≤n by omega)
  have g := first v (show 0≤n by omega)
  rw [←j.1]
  have e : (run r C D n 0).v=(run r C D n 0).l+(run r C D n 0).x := by
    rw [j.2.2.1,j.1,j.2.1];simp [front]
  apply turn (by omega) (by omega) (by omega) (by omega) (by omega) e j.2.2.2
  unfold degree;omega
end E612.Channel
