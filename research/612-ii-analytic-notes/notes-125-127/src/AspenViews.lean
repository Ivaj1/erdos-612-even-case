import AspenRegion
namespace E612.Aspen
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open E612.Myrtle
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z
  D H K M N J F V W C U S I T d s t n o : Int}

def err (p q w : Int) := max 0 (max (p*(8-p)) (p*(8-q)-(q-w)*(q-p)))
def budget (p q w : Int) := 10000*p*(2*q-24)+50*err p q w
def tilt (r j : Int) := if j<14000*r then 13 else if j<28000*r then 10 else 6
def rise (r j : Int) := if j<14000*r then 0 else if j<28000*r then 420 else 1540

theorem kink (hr : 200≤r) (j : Int) :
    bend r (j+1)-bend r j=300*tilt r j ∧
    bend r j=300*(tilt r j*j+100*rise r j*r) ∧
    6≤tilt r j ∧ tilt r j≤13 := by
  unfold bend tilt rise
  by_cases h : j<14000*r
  · simp only [ite_eq_left h];omega
  simp only [ite_eq_right h];split <;> omega

structure View (r h j n Y p q w : Int) : Prop where
  pos : 0<n
  low : 0≤j
  top : j<56000*r
  hp : 0<p
  hw : 0<w
  hq : 10≤q
  steps : p+q+w≤26
  f1 : p+q+w≤25 → 11≤q
  f2 : p+q+w≤24 → 13≤q
  sp : 0<speed p q w
  y0 : 0≤Y
  sum : n*j+2*Y≤120000*r*n
  first : (q-p)*(n*j)+(q-2*p)*Y≤budget p q w*r*n
  second : -w*(n*j)+(q-2*w)*Y≤budget w q p*r*n
  bar : 3000*n*(h-1)≤3000*(n*j+5*Y)+n*bend r j

theorem outside (hr : 200≤r) (g : Gate r L x y z R p q w) :
    (q-p)*width x L+(q-2*p)*(10000*L)≤budget p q w*r ∧
    (q-p)*width R z+(q-2*p)*(10000*z)≤budget p q w*r := by
  have a : (q-p)*x-p*L≤p*((2*q-24)*r+8-p) := by
    have t:=g.t;have e:=g.e;have l:=g.lo
    rw [show (2*q-24)*r+8-p=2*r*q-y-x-L by grind];grind
  have j:=Int.mul_nonneg (show 0≤err p q w by unfold err;omega) (show 0≤r-200 by omega)
  have k : p*(8-p)≤err p q w ∧ p*(8-q)-(q-w)*(q-p)≤err p q w := by unfold err;omega
  have l:=g.lo;have t:=g.hi
  unfold width budget
  rw [show R=x+w-q from t, show z=L+q-p by omega]
  obtain ⟨k1,k2⟩:=k
  grind

theorem interpolation (a : 0<n) (b : 0≤t) (c : t≤10000*n)
    (j0 : A*width x L+B*(10000*L)≤J)
    (j1 : A*width R z+B*(10000*z)≤J)
    (d0 : width x L-j=t) (d1 : width x L-width R z=10000*n)
    (y0 : Y=10000*L*n+(z-L)*t) :
    A*(n*j)+B*Y≤J*n := by
  have a0:=Int.mul_le_mul_of_nonneg_right j0 (show 0≤10000*n-t by omega)
  have a1:=Int.mul_le_mul_of_nonneg_right j1 b
  rw [show width R z=width x L-10000*n by omega] at a1
  rw [y0,show j=width x L-t by omega];grind

end E612.Aspen
