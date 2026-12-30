import AlderLimit
namespace E612.Sprig
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

def pt (x p : Int) : Pt := ⟨x,p,num x p⟩
def west (r : Int) (m j : Nat) := 2*r+37*((m:Int)-j)+16
def east (r : Int) (j : Nat) := 2*r+37*(j:Int)+16
def peakY (r : Int) (m : Nat) := 23*r-37*(m:Int)-23
def left (r : Int) (m j : Nat) :=
  pt (east r j-15) 2
def right (r : Int) (m j : Nat) :=
  if j=m then pt (west r m m) (37*(m:Int)+50) else pt (west r m j) 3

def row (x y z : Int) :=
  [pt x 3, pt y 18, pt z 3, pt (x-15) 2, pt (y-1) 24, pt (z+22) 2]

def band (r : Int) (m j : Nat) : Nat → List Pt
  | 0 => []
  | l+1 => row (west r m j) (peakY r m) (east r j) ++ band r m (j+1) l

theorem info (h : 256≤r) (j : 1≤x) (l : x≤2*(9*(3*r-1))) (k : 1≤p)
    (b : num x p≤2*r) : Good r 9 (pt x p) := basic j k l b

theorem rowScan {A B : Pt} (hr : 256≤r) (size : 407*(m:Int)+23≤r)
    (hx : 2*r+53≤x) (hy : y=23*r-37*(m:Int)-23) (hz : 2*r+16≤z)
    (s : x+y+z=27*r+9) (a0 : Good r 9 A) (a1 : A.a=z-15)
    (a2 : A.k≤num (z+22) 2) (b0 : Good r 9 B) (b1 : B.a=x-37)
    (b2 : B.k≤num x 3) :
    Scan r 9 A (pt x 3) (row x y z) (pt (z+22) 2) B := by
  have g1 : Good r 9 (pt x 3):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have g2 : Good r 9 (pt y 18):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have g3 : Good r 9 (pt z 3):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have g4 : Good r 9 (pt (x-15) 2):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have g5 : Good r 9 (pt (y-1) 24):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have g6 : Good r 9 (pt (z+22) 2):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have l1 : A.k+num x 3≤2*r:=by unfold num at a2 b2 ⊢;omega
  have l2 : num x 3+num y 18≤2*r:=by unfold num;omega
  have l3 : num y 18+num z 3≤2*r:=by unfold num;omega
  have l4 : num z 3+num (x-15) 2≤2*r:=by unfold num;omega
  have l5 : num (x-15) 2+num (y-1) 24≤2*r:=by unfold num;omega
  have l6 : num (y-1) 24+num (z+22) 2≤2*r:=by unfold num;omega
  have l7 : num (z+22) 2+B.k≤2*r:=by unfold num at a2 b2 ⊢;omega
  refine ⟨rfl,_,exactEdge g1 a0 g2 ?_ l2 ?_,rfl,_,exactEdge g2 g1 g3 ?_ l3 ?_,
    rfl,_,exactEdge g3 g2 g4 ?_ l4 ?_,rfl,_,exactEdge g4 g3 g5 ?_ l5 ?_,
    rfl,_,exactEdge g5 g4 g6 ?_ l6 ?_,rfl,B,exactEdge g6 g5 b0 ?_ l7 ?_,rfl,rfl⟩
  all_goals simp only [pt];omega

def supply (r : Int) (A : Pt) := max 0 (r*A.u-A.a)
def bill (r : Int) (A : Pt) := max 0 (A.a-r*A.u)
theorem rowCost (hr : 256≤r) (size : 407*(m:Int)+23≤r)
    (hx : 2*r+53≤x) (hy : y=23*r-37*(m:Int)-23) (hz : 2*r+16≤z)
    (s : x+y+z=27*r+9) :
    ((row x y z).map (bill r)).sum=5*r+16 ∧
    ((row x y z).map (supply r)).sum=3*r-8 := by
  simp only [row,pt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bill,supply]
  omega
end E612.Sprig
