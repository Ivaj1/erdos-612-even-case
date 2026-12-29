import BoxArcs
namespace E612.Boxes
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

def w10 : List Large.Pt :=
  piece 10 69 11 [(11,17,2),(9,17,4),(7,17,5),(6,16,8),(3,18,8),(2,17,11)] ++
  piece 10 63 11 [(9,18,2),(8,17,4),(6,17,6),(4,17,8),(2,18,9)]

theorem bad10 : Large.Counter 10 10 :=
  model (z:=217) (ys:=w10) (by decide)

def w11 : List Large.Pt :=
  piece 11 86 12 [(11,17,2),(9,18,3),(7,18,4),(6,17,6),(4,18,7),(3,18,9),(2,17,11)] ++
  piece 11 62 12 [(10,17,2),(8,17,4),(5,18,5),(4,17,8),(2,17,10)]

theorem bad11 : Large.Counter 11 10 :=
  model (z:=230) (ys:=w11) (by decide)

def w13 : List Large.Pt :=
  piece 13 69 15 [(10,17,2),(8,17,3),(5,18,5),(4,18,6),(2,18,8)] ++
  piece 13 102 15 [(13,16,1),(11,17,2),(9,17,3),(7,18,4),(6,17,6),(4,18,7),(3,17,9),(2,17,11),(1,16,13)] ++
  piece 13 64 17 [(8,18,2),(6,18,4),(5,17,6),(3,18,7),(2,17,10)]

theorem bad13 : Large.Counter 13 10 :=
  model (z:=307) (ys:=w13) (by decide)

def w14 : List Large.Pt :=
  piece 14 98 16 [(13,16,1),(10,17,2),(9,17,3),(6,18,4),(4,19,5),(3,19,7),(2,18,9)] ++
  piece 14 100 15 [(13,16,1),(10,17,2),(10,16,3),(8,17,4),(5,18,5),(4,17,7),(4,16,10),(2,17,10),(1,16,13)]

theorem bad14 : Large.Counter 14 10 :=
  model (z:=308) (ys:=w14) (by decide)

def w15 : List Large.Pt :=
  piece 15 127 15 [(13,16,1),(13,16,2),(10,17,2),(8,18,3),(7,18,4),(6,17,6),(5,17,7),(3,19,7),(2,18,9),(2,16,12),(1,16,13)] ++
  piece 15 103 14 [(11,17,2),(11,16,2),(7,19,3),(6,18,4),(4,19,5),(3,18,7),(3,16,11),(2,16,12),(1,17,12)]

theorem bad15 : Large.Counter 15 10 :=
  model (z:=309) (ys:=w15) (by decide)

theorem five {r : Int} (low : 10≤r) (high : r≤15) (a : r≠12) : Large.Counter r 10 := by
  rcases (show r=10 ∨ r=11 ∨ r=13 ∨ r=14 ∨ r=15 by omega) with rfl|rfl|rfl|rfl|rfl
  · exact bad10
  · exact bad11
  · exact bad13
  · exact bad14
  exact bad15
end E612.Boxes
