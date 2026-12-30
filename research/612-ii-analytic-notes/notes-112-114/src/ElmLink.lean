import ElmTrack
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

def pt (x p : Int) : Pt := ⟨x,p,num x p⟩
def bound (r t x p i : Int) := 1≤x ∧ x≤2*(t*(3*r-1)) ∧ 1≤p ∧ x≤i*p ∧ i≤2*r
def held (r t : Int) (X : Pt) (i : Int) := Good r t X ∧ X.k≤i

theorem get (f : bound r t x p i) : held r t (pt x p) i := by
  obtain ⟨a,b,c,d,e⟩:=f
  have h : num x p≤i := by
    have m := (ceil_spec a c).2.1
    by_cases g : i<num x p
    · have := Int.mul_le_mul_of_nonneg_right (show i≤num x p-1 by omega) (show 0≤p by omega)
      omega
    omega
  exact ⟨basic a c b (by omega),h⟩

theorem simple (a : held r t L h) (b : held r t X i) (c : held r t Y j)
    (x : h+i≤2*r) (y : i+j≤2*r) (s : L.a+X.a+Y.a=t*(3*r-1)+X.u) :
    Check r t L X Y := by
  have :=a.2;have :=b.2;have :=c.2
  exact exactEdge b.1 a.1 c.1 (by omega) (by omega) s

theorem taxOne (l : held r t L h) (s : held r t X i) (d : held r t Y j)
    (a : h+i≤2*r) (b : i+j=2*r+1) (c : X.a+Y.a≤i*X.u+(2*r-i)*Y.u)
    (link : L.a+X.a+Y.a=t*(3*r-1)+X.u) : Check r t L X Y := by
  have :=l.2;have :=s.2;have :=d.2
  by_cases e : X.k+Y.k≤2*r
  · exact exactEdge s.1 l.1 d.1 (by omega) e link
  have ix : X.k=i := by omega
  have m:=s.1.2.2.2.2.2.2
  refine ⟨s.1,link,?_⟩
  rw [Good.zero l.1 (by omega)]
  unfold tax
  rw [ix] at m ⊢
  omega

def fee (r t A B h m : Int) :=
  2*(t*(3*r-1)+1-A-B-h)+(6*m+1)*(1-t)
def Via (r t A B h m : Int) := ∀ L R : Pt, L.a=A → R.a=B →
    Good r t L → Good r t R → L.k+h≤2*r → R.k+h≤2*r →
    Track r t L (pt h 1) (pt h 1) R (fee r t A B h m) (6*m+1)

theorem center (g : bound r t h 1 h) (s : A+B+h=t*(3*r-1)+1) :
    Via r t A B h 0 := by
  intro L R a b c d e f
  have z:=get g
  have q:=z.2
  have x : Check r t L (pt h 1) R:=exactEdge z.1 c d (by omega) (by omega)
    (by simp only [pt];omega)
  rw [show fee r t A B h 0=(pt h 1).u-t by unfold fee;simp only [pt];grind]
  exact Track.one x

structure Step (r t A B h j i p : Int) : Prop where
  h0 : bound r t h 1 h
  h1 : bound r t j 1 j
  la : bound r t (t*(3*r-1)+1-h-A) p i
  lb : bound r t (t*(3*r-1)+1-h-B) p i
  ra : bound r t (A+p-1) (p+j-h) (2*r+1-i)
  rb : bound r t (B+p-1) (p+j-h) (2*r+1-i)
  li : h+i≤2*r
  ri : j+2*r+1-i≤2*r
  payL : t*(3*r-1)-h+p≤i*p+(2*r-i)*(p+j-h)
  payR : t*(3*r-1)-h+p≤(2*r+1-i)*(p+j-h)+(i-1)*p

theorem trio (s : Step r t A B h j i p) (e : L.a=A) (g : Good r t L)
    (k : L.k+h≤2*r) :
    Track r t L (pt h 1) (pt (A+p-1) (p+j-h)) (pt j 1) (1+p+(p+j-h)-3*t) 3 := by
  have a:=get s.h0;have b:=get s.h1;have x:=get s.la;have y:=get s.ra
  have i0:=simple (show held r t L L.k from ⟨g,Int.le_refl _⟩) a x k s.li
    (by simp only [pt];omega)
  have i1:=taxOne a x y s.li (by omega)
    (by simp only [pt];have :=s.payL;omega) (by simp only [pt];omega)
  have i2:=(taxOne b y x (by have :=s.ri;omega) (by omega)
    (by simp only [pt];have :=s.payR;rw [show 2*r-(2*r+1-i)=i-1 by omega];omega)
    (by simp only [pt];omega)).rev
  have d:=((Track.one i0).join (.one i1)).join (.one i2)
  simp only [pt] at d ⊢
  rw [show 1+p+(p+j-h)-3*t=1-t+(p-t)+(p+j-h-t) by omega];exact d

theorem extend (s : Step r t A B h j i p) (c : Via r t (A+p-1) (B+p-1) j m) :
    Via r t A B h (m+1) := by
  intro L R la rb g f x y
  have revs : Step r t B A h j i p :=
    ⟨s.h0,s.h1,s.lb,s.la,s.rb,s.ra,s.li,s.ri,s.payL,s.payR⟩
  have a:=trio s la g x;have b:=(trio revs rb f y).rev
  have z:=get s.ra;have w:=get s.rb;have h1:=s.ri
  have mid:=c _ _ rfl rfl z.1 w.1 (by have :=z.2;omega) (by have :=w.2;omega)
  have e : fee r t A B h (m+1)=(1+p+(p+j-h)-3*t)+
      fee r t (A+p-1) (B+p-1) j m+(1+p+(p+j-h)-3*t) := by unfold fee;grind
  rw [e,show 6*(m+1)+1=3+(6*m+1)+3 by omega];exact (a.join mid).join b
end E612.Elm
