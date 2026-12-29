import SweepFace
import ArcShoulder
namespace E612.Sweep
open Seams
set_option maxHeartbeats 2600000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F : Int}

def reach (N : Int) := min (3*N/4) (max 0 (N-65))
def roof (N : Int) := min (38*N) (max 0 (48*N-650))
def low (N v : Int) := min (min (24*v) (20*v+3*N)) (roof N)
def high (N v : Int) := min (reach N) (max 0 (v-6*N+reach N))
def toll (N v : Int) := low N v+10*high N v
def price (r A B : Int) := toll (r-1) A-toll (r-1) B

theorem firm {x y N : Int} :
    toll N x-toll N y ≤ 34*max 0 (x-y) := by
  have low0 : low N x-low N y≤24*max 0 (x-y) := by unfold low;omega
  have high0 : high N x-high N y≤max 0 (x-y) := by unfold high;omega
  unfold toll
  omega

theorem nonred (s : Step r L x y z R p q w) (d : 27≤p+q+w) :
    price r R z-price r x L ≤ 102*(p+q+w-27) := by
  have e : max 0 (R-x)+max 0 (L-z)≤3*(p+q+w-27) := by
    by_cases t : 28≤p+q+w
    · exact returns s t
    have := (minimum_cap s).1 (by omega); have := s.left; have := s.right
    have := s.hp;have := s.hw
    omega
  have := firm (N:=r-1) (x:=R) (y:=x)
  have := firm (N:=r-1) (x:=L) (y:=z)
  unfold price;omega

theorem reserve (s : Step r L x y z R p q w) (d : p+q+w<27) :
    42700*price r x L ≤ 120*Loop.feeAt r x L := by
  have hr := s.hr; have hl := s.hL;have hw := s.hw
  have v := Slice.width s d
  have g := peak s d;have h := s.left
  have w0 : 42700*10*reach (r-1)≤120*Loop.feeAt r x L := by
    have c := Loop.highStage s (by omega)
    unfold Loop.feeAt Loop.basePay
    rw [c]
    unfold Loop.crown reach;omega
  have h0 : 120*(50*(579*r-428-28*x-182*L)-234850)≤120*Loop.feeAt r x L := by
    have c := Loop.chosen s (by omega)
    unfold Loop.feeAt Loop.dock Loop.curve
    rw [c]
    unfold Loop.slope Loop.tip;omega
  have f0 : 42700*(roof (r-1)+10*reach (r-1)-low (r-1) L)≤120*Loop.feeAt r x L := by
    unfold low
    have v0 : roof (r-1)≤38*(r-1) := by unfold roof;omega
    have v1 : roof (r-1)≤max 0 (48*(r-1)-650) := by unfold roof;omega
    have v2 : reach (r-1)≤max 0 (r-1-65) := by unfold reach;omega
    omega
  have := (show low (r-1) x≤roof (r-1) by unfold low;omega)
  have := (show high (r-1) x≤reach (r-1) by unfold high;omega)
  have := (show 0≤high (r-1) L by unfold high reach;omega)
  unfold price toll;omega

end E612.Sweep
