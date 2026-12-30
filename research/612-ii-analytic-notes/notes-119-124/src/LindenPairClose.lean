import LindenPairBack
namespace E612.Linden
open Large
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r t p q w x y z b u g i n k R H P W D A B c j l f e : Int}

variable {s : Counts} {w : Noise}

def live14 (s : Counts) := 0≤s.c1 ∧ 0≤s.c2 ∧ 0≤s.c3 ∧ 0≤s.c4 ∧ 0≤s.c5 ∧ 0≤s.c6 ∧ 0≤s.c7 ∧ 0≤s.c8

theorem active14 (hr : 58≤r) (z : band14 r s w) : live14 s := by
  unfold live14
  refine ⟨(by have := (q14_1 hr z).1;omega),(by have := (q14_2 hr z).1;omega),(by have := (q14_3 hr z).1;omega),(by have := (q14_4 hr z).1;omega),(by have := (q14_5 hr z).1;omega),(by have := (q14_6 hr z).1;omega),(by have := (q14_7 hr z).1;omega),(by have := (q14_8 hr z).1;omega)⟩

theorem arm14_1 (hr : 58≤r) (z : band14 r s w) (v : live14 s) :
    Route r 14 (26+28*s.c1+25*s.c2+29*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8) (7) (26+6*s.c1+25*s.c2+29*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8) (7+6*s.c1) (s.c1*(17+23+1-3*14)) := by
  unfold live14 at v
  have a:=q14_1 hr z
  apply many (p:=17) (q:=23) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm14_2 (hr : 58≤r) (z : band14 r s w) (v : live14 s) :
    Route r 14 (26+6*s.c1+25*s.c2+29*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8) (7+6*s.c1) (26+6*s.c1+5*s.c2+29*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8) (7+6*s.c1+5*s.c2) (s.c2*(17+22+2-3*14)) := by
  unfold live14 at v
  have a:=q14_2 hr z
  apply many (p:=17) (q:=22) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm14_3 (hr : 58≤r) (z : band14 r s w) (v : live14 s) :
    Route r 14 (26+6*s.c1+5*s.c2+29*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8) (7+6*s.c1+5*s.c2) (26+6*s.c1+5*s.c2+9*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8) (7+6*s.c1+5*s.c2+9*s.c3) (s.c3*(14+23+3-3*14)) := by
  unfold live14 at v
  have a:=q14_3 hr z
  apply many (p:=14) (q:=23) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm14_4 (hr : 58≤r) (z : band14 r s w) (v : live14 s) :
    Route r 14 (26+6*s.c1+5*s.c2+9*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8) (7+6*s.c1+5*s.c2+9*s.c3) (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8) (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4) (s.c4*(11+24+3-3*14)) := by
  unfold live14 at v
  have a:=q14_4 hr z
  apply many (p:=11) (q:=24) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm14_5 (hr : 58≤r) (z : band14 r s w) (v : live14 s) :
    Route r 14 (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8) (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4) (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+40*s.c6+34*s.c7+31*s.c8) (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5) (s.c5*(10+24+4-3*14)) := by
  unfold live14 at v
  have a:=q14_5 hr z
  apply many (p:=10) (q:=24) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm14_6 (hr : 58≤r) (z : band14 r s w) (v : live14 s) :
    Route r 14 (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+40*s.c6+34*s.c7+31*s.c8) (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5) (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+34*s.c7+31*s.c8) (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6) (s.c6*(8+26+4-3*14)) := by
  unfold live14 at v
  have a:=q14_6 hr z
  apply many (p:=8) (q:=26) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm14_7 (hr : 58≤r) (z : band14 r s w) (v : live14 s) :
    Route r 14 (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+34*s.c7+31*s.c8) (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6) (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+31*s.c8) (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7) (s.c7*(8+24+6-3*14)) := by
  unfold live14 at v
  have a:=q14_7 hr z
  apply many (p:=8) (q:=24) (w:=6) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm14_8 (hr : 58≤r) (z : band14 r s w) (v : live14 s) :
    Route r 14 (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+31*s.c8) (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7) (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8) (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8) (s.c8*(8+23+7-3*14)) := by
  unfold live14 at v
  have a:=q14_8 hr z
  apply many (p:=8) (q:=23) (w:=7) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem middle14 (hr : 58≤r) (z : band14 r s w) (v : live14 s) :
    Walk r 14 (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8) (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8) (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8) (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8) (-5) := by
  have a:=q14_9 hr z
  have b:=q14_1 hr z
  unfold live14 at v
  have d:=Fir.step (r:=r) (t:=14) (x:=26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8) (b:=7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8)
    (p:=6) (q:=25) (w:=6) (by decide) (by decide) (by decide) (by
      unfold Fir.tests;dsimp only; unfold Fir.fits; omega)
  rw [show (26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8)+6-25=(7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8) by omega,
    show (7+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8)+25-6=(26+6*s.c1+5*s.c2+9*s.c3+13*s.c4+14*s.c5+18*s.c6+16*s.c7+15*s.c8) by omega] at d
  exact d

theorem fourteen (hr : 58≤r) : Exact r 14 1 := by
  obtain ⟨s,w,z,e⟩:=pick14 r
  have v:=active14 hr z
  have z0:=q14_9 hr z
  have m:=bend ((((((((arm14_1 hr z v).join (arm14_2 hr z v)).join (arm14_3 hr z v)).join (arm14_4 hr z v)).join (arm14_5 hr z v)).join (arm14_6 hr z v)).join (arm14_7 hr z v)).join (arm14_8 hr z v)) (middle14 hr z v)
  have o : Seat.Setup r 14 21 7 (14*(3*r-1)+1-7) := by constructor <;> omega
  rw [← show 19+(28*s.c1+25*s.c2+29*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8)+7=(26+28*s.c1+25*s.c2+29*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8) by omega] at m
  unfold live14 at v
  exact finish (n:=15+2*(s.c1+s.c2+2*s.c3+4*s.c4+4*s.c5+4*s.c6+4*s.c7+4*s.c8)) (D:=19+(28*s.c1+25*s.c2+29*s.c3+34*s.c4+34*s.c5+40*s.c6+34*s.c7+31*s.c8)) o (by omega) (by omega) (by omega) (by omega) m
end E612.Linden
