import LarchRise
import LarchCredit
namespace E612.Larch
set_option maxHeartbeats 21000000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r L x y z R p q w i j k l u a b A B m v g h e f c X Y Z D H K M N S I T d t n o : Int}


theorem neutralOnly (hr : 300≤r) (sg : B≤A) (i : 0≤I) (h : j≤7) (lo : 0≤m)
    (tag : 2≤j → 3*r-1≤A-B) (bound : A-B≤60*I+60+2*m)
    (neutral : I=0 → m=0 → A+B≤13*r)
    (old : 14*r-58+j≤A+B ∨ 27*r-64+j≤2*A+B ∨ 27*r-103+2*j≤A+2*B) :
    j≤2*I+m := by omega

theorem pairFaces (a : Gate r L x y z R p q w) :
    (q-p)*(x-L)+(q-2*p)*L+p*(p-9)≤r*p*(2*q-27) ∧
    (q-p)*(R-z)+(q-2*p)*z+p*(q-9)+(q-w)*(q-p)≤r*p*(2*q-27) ∧
    -w*(x-L)+(q-2*w)*L+w*(q-9)+(q-w)*(q-p)≤r*w*(2*q-27) ∧
    -w*(R-z)+(q-2*w)*z+w*(w-9)≤r*w*(2*q-27) := by
  have b:=a.e;have c:=a.f
  rw [a.lo, a.hi]
  have t : y = 27*r-9+q-x-z := by have :=a.t;omega
  rw [t] at b c
  grind

theorem shadow (hr : 300≤r) (h : 0<bump r x L) (e : -54≤V-(x-L))
    (a : Y≤phi r x L+2945*6*54) :
    127*r-20*57≤20*V ∧ 11*Y≤2945*(37*V-54*r+103*54+540) := by
  have :=zone h;omega

theorem slope (u : 14≤q) (s0 : 1≤p) (w0 : 1≤w) (b : p+q+w≤26) :
    0<2*q-p-w ∧ 0<q-p ∧ 0<q-w ∧ 16*(2*q-p-w)≥37*(27-p-q-w) := by omega

end E612.Larch
