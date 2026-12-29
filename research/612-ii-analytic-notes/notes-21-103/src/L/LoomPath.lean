import ReedEnd
namespace E612.Loom
open E612.Large
set_option maxHeartbeats 2800000
variable {r t s f n i j k l b : Int} {H X Y J Z U V : Pt}

def Path (r t : Int) (H X J Z : Pt) (s : Int) :=
  Segment r t H X J Z (3*s+H.a+2*X.a-J.a-2*Z.a)

theorem changeCost (a : Segment r t H X J Z s) (h : s=f) : Segment r t H X J Z f :=
  h ▸ a

theorem cat (a : Path r t H X J Z s) (b : Path r t J Z U V f) : Path r t H X U V (s+f) := by
  unfold Path at *
  apply changeCost (a.join b)
  omega

theorem close (a : Path r t H X H X s) (h : s<0) : Counter r t := by
  apply Failure.counter
  exact Segment.closed a (by omega)

theorem less (a : Good r t X) (p : X.k≤k)
    (l0 : Good r t H) (r0 : Good r t J) (c : H.k+k≤2*r+1) (e : J.k+k≤2*r+1)
    (v : H.a+X.a+J.a=t*(3*r-1)+X.u)
    (m : X.a+max 0 (H.a-(2*r-k)*H.u)+max 0 (J.a-(2*r-k)*J.u)≤k*X.u) :
    Check r t H X J := by
  by_cases z : X.k=k
  · exact ⟨a,v,by unfold tax;rw [z];exact m⟩
  exact exactEdge a l0 r0 (by omega) (by omega) v

theorem clean (h : Good r t H) (x : Good r t X) (z : Good r t J)
    (p : H.k+X.k≤2*r) (q : X.k+J.k≤2*r)
    (v : H.a+X.a+J.a=t*(3*r-1)+X.u) :
    Path r t H X X J ((2*r-1)*t-H.a-X.a+X.u) := by
  have b := Segment.one (exactEdge x h z (by omega) q v)
  unfold Path
  apply changeCost (b)
  grind

theorem three (a : Check r t H X Y) (b : Check r t X Y J) (c : Check r t Y J Z) :
    Path r t H X J Z (J.u-t) := by
  have f := ((Segment.one a).join (.one b)).join (.one c)
  have := a.2.1;have := b.2.1;have := c.2.1
  unfold Path
  apply changeCost (f)
  omega

theorem four (a : Check r t H X U) (b : Check r t X U Y)
    (c : Check r t U Y J) (e : Check r t Y J Z)
    (v : U.a=t*(3*r-1)-s) :
    Path r t H X J Z ((2*r-2)*t-s+J.u) := by
  have f := (((Segment.one a).join (.one b)).join (.one c)).join (.one e)
  have := a.2.1;have := b.2.1;have := c.2.1;have :=e.2.1
  unfold Path
  apply changeCost (f)
  grind

end E612.Loom
