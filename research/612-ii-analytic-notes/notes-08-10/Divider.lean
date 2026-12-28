import Panel
namespace E612.Spacing
open Seams Ledger Spine
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z p q v w : Int}
variable {a u : Ledger.Seq} {i j k n m : Nat}

structure Tile (r L x y z v p q w : Int) : Prop where
  hr : 16≤r
  hv : 1≤v
  hw : 1≤w
  hp : 1≤p
  hq : 1≤q
  left : L≤2*r
  right : z≤2*r
  bl : ¬lit r x L
  br : ¬lit r y z
  xsum : L+x+y=27*r-9+p
  ysum : x+y+z=27*r-9+q
  lx : p*L+v*x≤2*r*v*p
  xy : q*x+p*y≤2*r*p*q
  yz : w*y+q*z≤2*r*q*w

theorem rev (t : Tile r L x y z v p q w) : Tile r z y x L w q p v := by
  rcases t with ⟨r1,v1,w1,p1,q1,l,h,b,c,g,f,lx,xy,yz⟩
  exact ⟨r1,w1,v1,q1,p1,h,l,c,b,by omega,by omega,by grind,by grind,by grind⟩

theorem oriented (t : Tile r L x y z v p q w) (h : q≤p) :
    26≤p+q ∧ (z≤r → 27≤p+q) ∧ 28≤p+q+min v w := by
  rcases t with ⟨hr,hv,hw,hp,hq,l,k,b,c,g,f,lx,xy,yz⟩
  have j := side hr k c
  have h1 := congrArg (fun s : Int => q*s) f
  have h2 := Seams.nn (show 0≤p-q by omega) (show 0≤y+9-12*r by omega)
  have h3 := Seams.nn (show 0≤q by omega) (show 0≤2*r-z by omega)
  have low : 26≤p+q := by
    by_cases e : p+q≤25
    · exact (noSmall hr hq h e (by grind)).elim
    omega
  have good : z≤r → 27≤p+q := by
    intro zn
    have := Seams.nn (show 0≤p-q by omega) (show 0≤y+9-13*r by omega)
    have := Seams.nn (show 0≤q by omega) (show 0≤r-z by omega)
    by_cases e : p+q=26
    · exact (tight hr h e (by grind)).elim
    omega
  refine ⟨low,good,?_⟩
  by_cases e : p+q=26
  · have a : 2≤w := by
      by_cases one : w=1
      · subst w
        have := smaller hr h e k c (by grind)
        omega
      omega
    by_cases one : v=1
    · subst v
      by_cases lt : q<p
      · exact (larger hr hq lt e l k b c f (by omega) (by grind) xy).elim
      have sm : L≤r := smaller (q:=p) (p:=q) hr (by omega) (by omega) l b (by grind)
      omega
    omega
  omega

theorem tile (t : Tile r L x y z v p q w) :
    26≤p+q ∧ (L≤r → z≤r → 27≤p+q) ∧ 28≤p+q+min v w := by
  by_cases h : q≤p
  · obtain ⟨g,b,c⟩ := oriented t h
    exact ⟨g,fun _ => b,c⟩
  obtain ⟨g,b,c⟩ := oriented (rev t) (by omega)
  omega
end E612.Spacing
