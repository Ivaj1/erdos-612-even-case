import CoralSplit
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem spanEnd (s : Span r x L a b) :
    sector r (x-13*a-13*b) (L+a+2*b) ∧ 1≤L+a+2*b := by
  have :=required s
  unfold region sector at this
  unfold sector;omega

theorem blockEnd (hr : 16≤r) (g0 : Gblock r x L g) :
    sector r (x-12*g) (L-g) ∧ 1≤L-g := by
  unfold Gblock sector at g0
  unfold sector
  by_cases h : 0<g
  · have :=g0.2.2.2.2 h;omega
  omega

theorem before (hr : 16≤r) (s : sector r x L) (lo : 1≤L)
    (pa : 0≤a) (pb : 0≤b) (l : r-8+25*a+37*b≤x-12*L)
    (f : gate r x L 1) (u : 0<b → gate r (x-13*a) (L+a) 0) : Span r x L a b := by
  apply (span_iff hr).2
  unfold sector at s
  exact ⟨s,lo,pa,pb,by omega,fun _ => ⟨f,by omega⟩,u⟩

def phases (r x L a b c g : Int) :=
  Span r x L a 0 ∧
  Gblock r (x-13*a) (L+a) c ∧
  Span r (x-13*a-12*c) (L+a-c) 0 b ∧
  Gblock r (x-13*a-12*c-13*b) (L+a-c+2*b) (g-c)

theorem realize (hr : 16≤r) (f : pre r x L a b c g) : phases r x L a b c g := by
  obtain ⟨ok,lo,ge,ha,hb,hc,cg,d,v,s,t⟩:=f
  have u:=before (a:=a) (b:=0) hr ok lo ha (by omega) (by omega) ge (by omega)
  have f1:=spanEnd u
  simp at f1
  have y : Gblock r (x-13*a) (L+a) c :=
    ⟨hc,f1.1,f1.2,by omega,fun h => by have :=s h;omega⟩
  have f2:=blockEnd hr y
  have p1 : gate r (x-13*a-12*c) (L+a-c) 1 := by
    by_cases h : 0<c
    · have :=s h
      unfold sector at ok
      simp [gate];omega
    apply gateMove ge <;> omega
  have z:=before (a:=0) (b:=b) hr f2.1 f2.2 (by omega) hb (by omega) p1
    (by intro h;apply gateMove (t h) <;> omega)
  have f3:=spanEnd z
  simp at f3
  exact ⟨u,y,z,⟨by omega,f3.1,f3.2,by omega,by omega⟩⟩
end E612.Coral
