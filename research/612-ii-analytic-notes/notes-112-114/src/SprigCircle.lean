import SprigBand
namespace E612.Sprig
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

set_option linter.unusedSimpArgs false
def hTop (r : Int) := pt (23*r+24) 18
def gap (r : Int) (m : Nat) := pt (2*r-31) (37*(m:Int)+50)
def aux (r : Int) (m : Nat) := pt (west r m 0+32) 2
def bend (r : Int) (m : Nat) := pt (peakY r m-1) 34
def first (r : Int) (m : Nat) := [bend r m,left r m 0]
def last (r : Int) (m : Nat) := [right r m m,hTop r,gap r m,aux r m]
def cycle (r : Int) (m : Nat) := first r m ++ band r m 0 m ++ last r m

theorem circle (hr : 256≤r) (size : 407*(m:Int)+23≤r) (lo : 1≤m) :
    Scan r 9 (aux r m) (bend r m) (cycle r m) (aux r m) (bend r m) := by
  have main:=live hr size (show 0+m≤m by omega)
  rw [Nat.zero_add] at main
  have x:=compare (x:=west r m m) (p:=37*(m:Int)+50)
    (by unfold west;omega) (by unfold west;omega) (by omega) (by unfold west num;omega) hr
  have l:=compare (x:=2*r-31) (p:=37*(m:Int)+50)
    (by omega) (by omega) (by omega) (by unfold num;omega) hr
  have b : Good r 9 (bend r m):=info hr (by unfold peakY;omega) (by unfold peakY;omega)
    (by decide) (by unfold peakY num;omega)
  have v : Good r 9 (aux r m):=info hr (by unfold west;omega) (by unfold west;omega)
    (by decide) (by unfold west num;omega)
  have h : Good r 9 (hTop r):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have g : Good r 9 (left r m m):=info hr (by unfold east;omega) (by unfold east;omega)
    (by decide) (by unfold east num;omega)
  have f : Good r 9 (left r m 0):=(front hr size (show 0<m by omega)).1
  have a : Good r 9 (right r m 0):=by
    simp only [right,show (0=m)=False by simp [show 0≠m by omega],ite_false]
    exact info hr (by unfold west;omega) (by unfold west;omega) (by decide) (by unfold num west;omega)
  have r0 : Good r 9 (right r m m):=by simpa [right] using x.1
  have l0 : Good r 9 (gap r m):=l.1
  have z : Scan r 9 (aux r m) (bend r m) (first r m) (left r m 0) (right r m 0):=by
    refine ⟨rfl,_,exactEdge b v f ?_ ?_ ?_,rfl,_,exactEdge f b a ?_ ?_ ?_,rfl,rfl⟩
    all_goals simp only [aux,bend,peakY,left,right,show (0=m)=False by simp [show 0≠m by omega],
      ite_false,east,west,pt,num];omega
  have y : Scan r 9 (left r m m) (right r m m) (last r m) (aux r m) (bend r m) := by
    have X:=x.2;have L:=l.2
    simp only [west,pt,num] at X L
    refine ⟨rfl,_,exactEdge r0 g h ?_ ?_ ?_,rfl,_,exactEdge h r0 l0 ?_ ?_ ?_,
      rfl,_,exactEdge l0 h v ?_ ?_ ?_,rfl,_,exactEdge v l0 b ?_ ?_ ?_,rfl,rfl⟩
    all_goals simp only [gap,hTop,bend,aux,peakY,left,right,ite_true,east,west,pt,num];omega
  exact (z.cat main).cat y
end E612.Sprig
