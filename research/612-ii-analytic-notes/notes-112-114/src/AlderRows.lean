import AlderEquiv
namespace E612.Alder
open HalfCore Large
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r t d x y z h p q b : Int} {i j n k m l : Nat} {a u v : Seq} {w : Nat → Pt}

def pt (x p : Int) : Pt := ⟨x,p,num x p⟩
def west (r : Int) (m j : Nat) := 2*r+35*((m:Int)-j)+13
def east (r : Int) (j : Nat) := 2*r+35*(j:Int)
def peakY (r : Int) (m : Nat) := 23*r-35*(m:Int)-6
def left (r : Int) (m j : Nat) :=
  if j=0 then pt (2*r-12) (2*r-12+west r m 0) else pt (east r j-12) 2
def right (r : Int) (m j : Nat) :=
  if j=m then pt (west r m m) (east r m-12+west r m m) else pt (west r m j) 4

def row (x y z : Int) :=
  [pt x 4, pt y 16, pt z 4, pt (x-12) 2, pt (y-2) 25, pt (z+23) 2]

def band (r : Int) (m j : Nat) : Nat → List Pt
  | 0 => []
  | l+1 => row (west r m j) (peakY r m) (east r j) ++ band r m (j+1) l

theorem info (h : 256≤r) (j : 1≤x) (l : x≤2*(9*(3*r-1))) (k : 1≤p)
    (b : num x p≤2*r) : Good r 9 (pt x p) := basic j k l b

theorem rowScan {A B : Pt} (hr : 256≤r) (size : 256*(m:Int)≤r)
    (hx : 2*r+48≤x) (hy : y=23*r-35*(m:Int)-6) (hz : 2*r≤z)
    (s : x+y+z=27*r+7) (a0 : Good r 9 A) (a1 : A.a=z-12)
    (a2 : A.k≤num (z+23) 2) (b0 : Good r 9 B) (b1 : B.a=x-35)
    (b2 : B.k≤num x 4) :
    Scan r 9 A (pt x 4) (row x y z) (pt (z+23) 2) B := by
  have g1 : Good r 9 (pt x 4):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have g2 : Good r 9 (pt y 16):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have g3 : Good r 9 (pt z 4):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have g4 : Good r 9 (pt (x-12) 2):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have g5 : Good r 9 (pt (y-2) 25):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have g6 : Good r 9 (pt (z+23) 2):=info hr (by omega) (by omega) (by decide) (by unfold num;omega)
  have l1 : A.k+num x 4≤2*r:=by unfold num at a2 b2 ⊢;omega
  have l2 : num x 4+num y 16≤2*r:=by unfold num;omega
  have l3 : num y 16+num z 4≤2*r:=by unfold num;omega
  have l4 : num z 4+num (x-12) 2≤2*r:=by unfold num;omega
  have l5 : num (x-12) 2+num (y-2) 25≤2*r:=by unfold num;omega
  have l6 : num (y-2) 25+num (z+23) 2≤2*r:=by unfold num;omega
  have l7 : num (z+23) 2+B.k≤2*r:=by unfold num at a2 b2 ⊢;omega
  refine ⟨rfl,_,exactEdge g1 a0 g2 ?_ l2 ?_,rfl,_,exactEdge g2 g1 g3 ?_ l3 ?_,
    rfl,_,exactEdge g3 g2 g4 ?_ l4 ?_,rfl,_,exactEdge g4 g3 g5 ?_ l5 ?_,
    rfl,_,exactEdge g5 g4 g6 ?_ l6 ?_,rfl,B,exactEdge g6 g5 b0 ?_ l7 ?_,rfl,rfl⟩
  all_goals simp only [pt];omega

def supply (r : Int) (A : Pt) := max 0 (r*A.u-A.a)
def bill (r : Int) (A : Pt) := max 0 (A.a-r*A.u)
theorem rowCost (hr : 256≤r) (size : 256*(m:Int)≤r)
    (hx : 2*r+48≤x) (hy : y=23*r-35*(m:Int)-6) (hz : 2*r≤z)
    (s : x+y+z=27*r+7) :
    ((row x y z).map (bill r)).sum=7*r+18 ∧
    ((row x y z).map (supply r)).sum=6*r-5 := by
  simp only [row,pt,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,bill,supply]
  omega
end E612.Alder
