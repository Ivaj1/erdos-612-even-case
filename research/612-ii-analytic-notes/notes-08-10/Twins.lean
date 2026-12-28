import Witness
/- Two mirror blocks. State (L,x,u_L) at a cut. Every scalar excess
   uniquely determines the next width. The tests are kernel reductions. -/
namespace E612.Spacing.Twins
open E612.Spine.Examples E612.Obstruction
set_option maxRecDepth 36000
set_option maxHeartbeats 7000000

def reflected (s : List Label) := s.reverse.map (fun (p,q,w) => (w,q,p))
def sideA := center ++ [(4,18,4)] ++ reflected center ++ reflected outer.tail
def sideB := reflected sideA
def unpack (s : List Label) := s.flatMap (fun (p,q,w) => [p,q,w])

def scan (main : Bool) : List Int → Nat → Int → Int → Int → Int → Int → Int → Int → Bool
  | [],_n,L,x,b,X,Y,Z,V => decide (L=X ∧ x=Y ∧ b=Z ∧ V=0) && marked x L
  | p::t,n,L,x,b,X,Y,Z,V =>
    let y := 5391+p-x-L
    decide (0<L ∧ 0<x ∧ 0<b ∧ 0<p ∧ cnt L b+cnt x p≤400) &&
    (marked x L == (if main then n%3==0 else n==0)) &&
    scan main t (n+1) x y p X Y Z (V-(p-9))

def minor : List Int := [1,14,13,1,13,14,1]
def major : List Int := [1,1268,1144,2,1144,1268,1]

theorem first : (unpack sideA).length=687 ∧
    scan true (unpack sideA) 0 125 1429 1 2677 13 13 (-35)=true := by decide +kernel
theorem cheap : scan false minor 0 2677 13 13 13 2677 1 (-6)=true := by decide +kernel
theorem second : (unpack sideB).length=687 ∧
    scan true (unpack sideB) 0 13 2677 1 1429 125 10 (-35)=true := by decide +kernel
theorem rich : scan false major 0 1429 125 10 125 1429 1 4765=true := by decide +kernel

def fr (x : Rat) := -x-475*199*199/(15*199+4*x+8)
theorem budget :
    (fr 1429-fr 125)*2 < 16*245 ∧
    2*E612.Mixed.reserve 200 1429 125>4*(599*391+2*1304) ∧
    -35-6-35+4765=3*(1563:Int) ∧ (687+7)*2=(1388:Nat) := by decide +kernel
end E612.Spacing.Twins
