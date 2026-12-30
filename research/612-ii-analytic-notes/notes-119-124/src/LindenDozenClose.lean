import LindenDozenBack
namespace E612.Linden
open Large
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
variable {r t p q w x y z b u g i n k R H P W D A B c j l f e : Int}

variable {s : Counts} {w : Noise}

def live12 (s : Counts) := 0≤s.c1 ∧ 0≤s.c2 ∧ 0≤s.c3 ∧ 0≤s.c4 ∧ 0≤s.c5 ∧ 0≤s.c6 ∧ 0≤s.c7 ∧ 0≤s.c8

theorem active12 (hr : 57≤r) (z : band12 r s w) : live12 s := by
  unfold live12
  refine ⟨(by have := (q12_1 hr z).1;omega),(by have := (q12_2 hr z).1;omega),(by have := (q12_3 hr z).1;omega),(by have := (q12_4 hr z).1;omega),(by have := (q12_5 hr z).1;omega),(by have := (q12_6 hr z).1;omega),(by have := (q12_7 hr z).1;omega),(by have := (q12_8 hr z).1;omega)⟩

theorem arm12_1 (hr : 57≤r) (z : band12 r s w) (v : live12 s) :
    Route r 12 (21+22*s.c1+25*s.c2+26*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8) (6) (21+4*s.c1+25*s.c2+26*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8) (6+4*s.c1) (s.c1*(15+19+1-3*12)) := by
  unfold live12 at v
  have a:=q12_1 hr z
  apply many (p:=15) (q:=19) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm12_2 (hr : 57≤r) (z : band12 r s w) (v : live12 s) :
    Route r 12 (21+4*s.c1+25*s.c2+26*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8) (6+4*s.c1) (21+4*s.c1+6*s.c2+26*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8) (6+4*s.c1+6*s.c2) (s.c2*(14+20+1-3*12)) := by
  unfold live12 at v
  have a:=q12_2 hr z
  apply many (p:=14) (q:=20) (w:=1) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm12_3 (hr : 57≤r) (z : band12 r s w) (v : live12 s) :
    Route r 12 (21+4*s.c1+6*s.c2+26*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8) (6+4*s.c1+6*s.c2) (21+4*s.c1+6*s.c2+8*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8) (6+4*s.c1+6*s.c2+8*s.c3) (s.c3*(12+20+2-3*12)) := by
  unfold live12 at v
  have a:=q12_3 hr z
  apply many (p:=12) (q:=20) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm12_4 (hr : 57≤r) (z : band12 r s w) (v : live12 s) :
    Route r 12 (21+4*s.c1+6*s.c2+8*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8) (6+4*s.c1+6*s.c2+8*s.c3) (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8) (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4) (s.c4*(10+21+2-3*12)) := by
  unfold live12 at v
  have a:=q12_4 hr z
  apply many (p:=10) (q:=21) (w:=2) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm12_5 (hr : 57≤r) (z : band12 r s w) (v : live12 s) :
    Route r 12 (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8) (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4) (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+30*s.c6+33*s.c7+36*s.c8) (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5) (s.c5*(9+21+3-3*12)) := by
  unfold live12 at v
  have a:=q12_5 hr z
  apply many (p:=9) (q:=21) (w:=3) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm12_6 (hr : 57≤r) (z : band12 r s w) (v : live12 s) :
    Route r 12 (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+30*s.c6+33*s.c7+36*s.c8) (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5) (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+33*s.c7+36*s.c8) (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6) (s.c6*(8+21+4-3*12)) := by
  unfold live12 at v
  have a:=q12_6 hr z
  apply many (p:=8) (q:=21) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm12_7 (hr : 57≤r) (z : band12 r s w) (v : live12 s) :
    Route r 12 (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+33*s.c7+36*s.c8) (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6) (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+36*s.c8) (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7) (s.c7*(7+22+4-3*12)) := by
  unfold live12 at v
  have a:=q12_7 hr z
  apply many (p:=7) (q:=22) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem arm12_8 (hr : 57≤r) (z : band12 r s w) (v : live12 s) :
    Route r 12 (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+36*s.c8) (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7) (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8) (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8) (s.c8*(6+23+4-3*12)) := by
  unfold live12 at v
  have a:=q12_8 hr z
  apply many (p:=6) (q:=23) (w:=4) (by decide) (by decide) (by decide) (by omega) (by omega) (by omega)
  intro i b u
  unfold Fir.tests; dsimp only; unfold Fir.fits
  omega

theorem middle12 (hr : 57≤r) (z : band12 r s w) (v : live12 s) :
    Walk r 12 (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8) (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8) (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8) (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8) (-3) := by
  have a:=q12_9 hr z
  have b:=q12_1 hr z
  unfold live12 at v
  have d:=Fir.step (r:=r) (t:=12) (x:=21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8) (b:=6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8)
    (p:=6) (q:=21) (w:=6) (by decide) (by decide) (by decide) (by
      unfold Fir.tests;dsimp only; unfold Fir.fits; omega)
  rw [show (21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8)+6-21=(6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8) by omega,
    show (6+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8)+21-6=(21+4*s.c1+6*s.c2+8*s.c3+11*s.c4+12*s.c5+13*s.c6+15*s.c7+17*s.c8) by omega] at d
  exact d

theorem twelve (hr : 57≤r) : Exact r 12 1 := by
  obtain ⟨s,w,z,e⟩:=pick12 r
  have v:=active12 hr z
  have z0:=q12_9 hr z
  have m:=bend ((((((((arm12_1 hr z v).join (arm12_2 hr z v)).join (arm12_3 hr z v)).join (arm12_4 hr z v)).join (arm12_5 hr z v)).join (arm12_6 hr z v)).join (arm12_7 hr z v)).join (arm12_8 hr z v)) (middle12 hr z v)
  have o : Seat.Setup r 12 18 6 (12*(3*r-1)+1-6) := by constructor <;> omega
  rw [← show 15+(22*s.c1+25*s.c2+26*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8)+6=(21+22*s.c1+25*s.c2+26*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8) by omega] at m
  unfold live12 at v
  exact finish (n:=11+2*(s.c1+s.c2+2*s.c3+3*s.c4+3*s.c5+3*s.c6+3*s.c7+3*s.c8)) (D:=15+(22*s.c1+25*s.c2+26*s.c3+30*s.c4+30*s.c5+30*s.c6+33*s.c7+36*s.c8)) o (by omega) (by omega) (by omega) (by omega) m
end E612.Linden
