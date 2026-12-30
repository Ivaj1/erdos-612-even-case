import EgretRoof
namespace E612.Egret
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000
variable {r L x y z R p q w m n D E a i j : Int}

def ht (r x L : Int) := 20*(x+5*L)-3*ridge r x L

def track (a D : Int) : Int := D-(2*max 0 (D-5*(a-1)))/5

theorem ramp (a D E : Int) (h : E≤D) :
    0≤track a D-track a E ∧ track a D-track a E≤D-E := by
  unfold track;omega

theorem raw (s : Gate r L x y z R p q w) (k : p+q+w≤21) :
    ht r x L=20*(x+5*L) ∧ ht r R z=20*(R+5*z) ∧
    0<2*q-p-w ∧ 0≤8*(2*q-p-w)+20*(p+q+w-21) := by
  have h:=rawLevels s
  have S:=(size s k).2.2.1
  have T:=(size s.rev (by omega)).2.2.1
  have :=s.hp;have :=s.hw;unfold rank at h;unfold ht ridge;omega

theorem travel (s : Gate r L x y z R p q w) (ha : a≤r)
    (hm : m=p+q+w-21) (mp : 1≤m) (d : D=x-L) (e : E=R-z) :
    E-D≤2*m-6 ∧ 11*(E-D)≤14*m ∧ (E-D-m)%3=0 ∧
    8*(E-D)≤20*m ∧
    160*(E-D)≤ht r R z - ht r x L + 400*m ∧
    20*(track a D-track a E)≤ht r R z - ht r x L + 400*m := by
  have h:=rawLevels s;unfold rank at h
  have h1:=s.hp;have h2:=s.hw;have h3:=s.hi;have h4:=s.lo;have h5:=s.hr
  have l : ridge r R z-ridge r x L≤max 0 (4*(w-p)) := by unfold ridge;omega
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  by_cases neg : D≤E
  · have :=ramp a E D neg
    unfold ht;omega
  have g:=ramp a D E (by omega)
  by_cases exc : m=1 ∧ (q=9 ∧ w≤2 ∨ q=10 ∧ w=1)
  · have c:=special s (by omega) (by omega) (by omega)
    have r1 : q=9 → ridge r R z - ridge r x L = 4*(w-p) := by
      intro hh; have :=c.2 hh; unfold ridge;omega
    unfold ht track;omega
  unfold ht;omega
end E612.Egret
