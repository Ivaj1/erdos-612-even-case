import OakRun
namespace E612.Oak
open Large HalfCore Ash
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {I J K M N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def ask (r t : Int) (I : Node) (x : Int) :=
  ∃ J y b, Due r t J y ∧ Trail r t J I (2*b) ∧ x≤y-b
def room (r t : Int) (I : Node) (x : Int) :=
  ∃ J y z, Due r t J y ∧ pool r t I J z ∧ z-y≤x

theorem stay (h : safe r t I) (e : x≤0) : ask r t I x :=
  ⟨I,0,0,.zero,.stay h,by omega⟩
theorem positive (h : Law r t) (v : room r t I x) : 0≤x := by
  obtain ⟨J,y,z,a,p,k⟩:=v
  have :=h _ _ _ _ a (flip p);omega

theorem cat (a : Trail r t I J b) (u : Trail r t J K c) : Trail r t I K (b+c) := by
  induction u with
  | stay => rw [Int.add_zero];exact a
  | next _ v ih => rw [←Int.add_assoc];exact .next ih v

theorem append (v : ask r t I x) (e : step r t I J (2*b)) : ask r t J (x-b) := by
  obtain ⟨K,y,z,d,p,u⟩:=v
  refine ⟨K,y,z+b,d,?_,by omega⟩
  rw [Int.mul_add];exact .next p e

theorem prepend (v : room r t I x) (e : step r t J I (2*b)) : room r t J (b+x) := by
  obtain ⟨K,y,z,d,⟨U,V,a,c,l,f,g,j,w⟩,u⟩:=v
  have t0 : Trail r t J I (2*b):=by simpa using Trail.next (.stay (stepOk e).1) e
  refine ⟨K,y,b+z,d,⟨U,V,b+a,c,l,?_,g,j,by omega⟩,by omega⟩
  rw [Int.mul_add];exact cat t0 f

theorem give (v : ask r t I x) (e : supply r t I J (2*b)) : room r t J (b-x) := by
  obtain ⟨K,y,z,d,p,u⟩:=v
  exact ⟨K,y,z+b,d,flip ⟨I,J,z,0,b,p,.stay e.2.1,e,by omega⟩,by omega⟩

theorem demand (h : Law r t) (v : room r t I (-x)) (e : need r t I J (2*b)) :
    ask r t J (x+b) := by
  obtain ⟨K,y,z,d,f,u⟩:=v
  have w:=(needOk e).2.2.2
  by_cases l : z-y<b
  · have a:=h _ _ _ _ d (flip f)
    exact ⟨J,_,0,.pass (exchange e) f d a l,.stay w,by omega⟩
  exact stay w (by omega)
end E612.Oak
