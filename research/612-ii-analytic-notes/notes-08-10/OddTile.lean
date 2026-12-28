import OddMargin
namespace E612.OddGap
open E612.Seams
set_option linter.unusedVariables false
set_option maxHeartbeats 4800000
variable {r L x y z v p q w t h j : Int}
def dark (r t h y z : Int) : Prop :=
  (h+1)*r-t≤y+z ∨ (2*h+1)*r-t≤2*y+z ∨ (2*h+1)*r-t≤y+2*z

theorem low (s : Data r t h) (cap : z≤2*r) (un : dark r t h y z) :
    (h-1)*r-t≤y ∧ (z≤r → h*r-t≤y) ∧ (r<z → (h+1)*r-t≤y+z) := by
  rcases s with ⟨l,b,d⟩
  have := nn (show 0≤r by omega) (show 0≤h-7 by omega)
  rcases un with e|e|e <;> grind

structure Pair (r t h L x y z v p q w : Int) : Prop where
  data : Data r t h
  pv : 1≤v
  pw : 1≤w
  pp : 1≤p
  pq : 1≤q
  cl : L≤2*r
  cr : z≤2*r
  left : dark r t h x L
  right : dark r t h y z
  tr : x+y+z=(2*h+1)*r-t+q
  shift : L+q=z+p
  xp : p*L+v*x≤2*r*v*p
  xy : q*x+p*y≤2*r*p*q
  yz : w*y+q*z≤2*r*q*w

theorem split (s : Pair r t h L x y z v p q w) (oriented : q≤p) :
    2*h≤p+q ∧ (z≤r → 2*h+1≤p+q) ∧ 2*h+2≤p+q+min v w := by
  rcases s with ⟨a,pv,pw,hp,hq,c1,c2,l,g,tr,eq,b1,pair,b2⟩
  have index := a.index; have parity := a.parity; have rank := a.rank
  obtain ⟨j,k,o⟩ := low a c2 g
  have yy := congrArg (fun i:Int => q*i) tr
  have d : 2*h≤p+q := by
    by_cases b : p+q≤2*h-1
    · have u := basic a oriented hp hq b
      have := nn (show 0≤p-q by omega) (show 0≤y-(h-1)*r+t by omega)
      have := nn (show 0≤q by omega) (show 0≤2*r-z by omega)
      grind
    omega
  have f : z≤r → 2*h+1≤p+q := by
    intro sz
    by_cases e : p+q=2*h
    · have u := boundUnit a hq oriented e
      have := nn (show 0≤p-q by omega) (show 0≤y-h*r+t by omega)
      have := nn (show 0≤q by omega) (show 0≤r-z by omega)
      grind
    omega
  refine ⟨d,f,?_⟩
  by_cases e : p+q=2*h
  · have zbig : r<z := by omega
    have yplus := o zbig
    have y1 : 2≤w := by
      by_cases w1 : w=1
      · subst w
        have := nn (show 0≤h-q by omega) (show 0≤2*r-z by omega)
        have := nn (show 0≤h-1 by omega) (show 0≤z-r-1 by omega)
        grind
      omega
    by_cases v1 : v=1
    · subst v
      have cb := (low a c1 l).2.2 (by omega)
      by_cases le : p=q
      · have := nn (show 0≤h-1 by omega) (show 0≤L-r-1 by omega)
        have := nn (show 0≤h-p by omega) (show 0≤2*r-L by omega)
        grind
      have := boundHigh a (by omega : q<p) e
      have := congrArg (fun i:Int => p*i) eq
      have := nn (show 0≤p-q by omega) (show 0≤y+z-(h+1)*r+t by omega)
      grind
    omega
  omega

theorem allOdd (s : Pair r t h L x y z v p q w) :
    3*t-1≤p+q ∧ (L≤r → z≤r → 3*t≤p+q) ∧ 3*t+1≤p+q+min v w := by
  have e := s.data.parity
  by_cases d : q≤p
  · obtain ⟨u,b,c⟩ := split s d
    omega
  rcases s with ⟨a,pv,pw,hp,hq,c1,c2,l,g,tr,eq,b1,pair,b2⟩
  have other : Pair r t h z y x L w q p v :=
    ⟨a,pw,pv,hq,hp,c2,c1,g,l,by omega,by omega,by grind,by grind,by grind⟩
  obtain ⟨u,b,c⟩ := split other (by omega)
  omega
end E612.OddGap
