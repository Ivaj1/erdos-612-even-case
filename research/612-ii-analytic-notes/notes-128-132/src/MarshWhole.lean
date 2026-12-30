import MarshLegs1
import MarshLegs2
import MarshLegs5
import MarshLegs8
import MarshLegs11
import MarshLegs14
import MarshLegs17
import MarshLegs19
namespace E612.Marsh
open Large
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r t p q w x y z b u g i n k R H P W D A L E F M V J C B a s d j m v l o : Int}
set_option maxHeartbeats 75000000
variable {z ec fc : Col}
def list (z : Col) : List Row := [
  ⟨17,16,1,-1+3*z.i1-1*z.i6-1*z.i8-1*z.i11-1*z.i12+1*z.i13+1*z.i14+1*z.i16-1*z.i17⟩,
  ⟨14,18,1,1*z.i19⟩,
  ⟨15,17,1,1*z.i18⟩,
  ⟨17,16,1,1*z.i17⟩,
  ⟨18,16,1,1*z.i16⟩,
  ⟨15,17,1,1*z.i15⟩,
  ⟨13,18,1,1*z.i14⟩,
  ⟨12,18,2,1*z.i13⟩,
  ⟨11,18,2,1*z.i12⟩,
  ⟨10,19,2,1*z.i11⟩,
  ⟨9,19,2,1*z.i10⟩,
  ⟨8,20,2,1*z.i9⟩,
  ⟨10,18,3,1*z.i8⟩,
  ⟨8,19,3,1*z.i7⟩,
  ⟨9,18,4,1*z.i6⟩,
  ⟨7,19,4,1*z.i5⟩,
  ⟨6,20,4,1*z.i4⟩,
  ⟨6,19,5,1*z.i3⟩,
  ⟨5,20,5,1*z.i2⟩]

theorem arms (hr : 360≤r) (b : bounds r z.scaled ec fc) :
    ready r 11 ((-14+42*z.i1+30*z.i2+27*z.i3+30*z.i4+27*z.i5+9*z.i6+27*z.i7+9*z.i8+30*z.i9+27*z.i10+12*z.i11+9*z.i12+36*z.i13+36*z.i14+18*z.i15+27*z.i16+18*z.i18+21*z.i19)+(6+11*r-28*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-6*z.i6-18*z.i7-6*z.i8-20*z.i9-18*z.i10-8*z.i11-6*z.i12-24*z.i13-24*z.i14-12*z.i15-18*z.i16-12*z.i18-14*z.i19)) (6+11*r-28*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-6*z.i6-18*z.i7-6*z.i8-20*z.i9-18*z.i10-8*z.i11-6*z.i12-24*z.i13-24*z.i14-12*z.i15-18*z.i16-12*z.i18-14*z.i19) (list z) := by
  unfold list
  rw [show (-14+42*z.i1+30*z.i2+27*z.i3+30*z.i4+27*z.i5+9*z.i6+27*z.i7+9*z.i8+30*z.i9+27*z.i10+12*z.i11+9*z.i12+36*z.i13+36*z.i14+18*z.i15+27*z.i16+18*z.i18+21*z.i19)+(6+11*r-28*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-6*z.i6-18*z.i7-6*z.i8-20*z.i9-18*z.i10-8*z.i11-6*z.i12-24*z.i13-24*z.i14-12*z.i15-18*z.i16-12*z.i18-14*z.i19)=-8+11*r+14*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+3*z.i6+9*z.i7+3*z.i8+10*z.i9+9*z.i10+4*z.i11+3*z.i12+12*z.i13+12*z.i14+6*z.i15+9*z.i16+6*z.i18+7*z.i19 by omega]
  rw [ready]
  refine ⟨part1 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (-8+11*r+14*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+3*z.i6+9*z.i7+3*z.i8+10*z.i9+9*z.i10+4*z.i11+3*z.i12+12*z.i13+12*z.i14+6*z.i15+9*z.i16+6*z.i18+7*z.i19)-(-1+3*z.i1-1*z.i6-1*z.i8-1*z.i11-1*z.i12+1*z.i13+1*z.i14+1*z.i16-1*z.i17)*(16-1)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14+6*z.i15-6*z.i16+15*z.i17+6*z.i18+7*z.i19 by omega,
      show (6+11*r-28*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-6*z.i6-18*z.i7-6*z.i8-20*z.i9-18*z.i10-8*z.i11-6*z.i12-24*z.i13-24*z.i14-12*z.i15-18*z.i16-12*z.i18-14*z.i19)+(-1+3*z.i1-1*z.i6-1*z.i8-1*z.i11-1*z.i12+1*z.i13+1*z.i14+1*z.i16-1*z.i17)*(16-17)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-12*z.i15-19*z.i16+1*z.i17-12*z.i18-14*z.i19 by omega]
  rw [ready]
  refine ⟨part2 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14+6*z.i15-6*z.i16+15*z.i17+6*z.i18+7*z.i19)-(1*z.i19)*(18-1)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14+6*z.i15-6*z.i16+15*z.i17+6*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-12*z.i15-19*z.i16+1*z.i17-12*z.i18-14*z.i19)+(1*z.i19)*(18-14)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-12*z.i15-19*z.i16+1*z.i17-12*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part3 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14+6*z.i15-6*z.i16+15*z.i17+6*z.i18-10*z.i19)-(1*z.i18)*(17-1)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14+6*z.i15-6*z.i16+15*z.i17-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-12*z.i15-19*z.i16+1*z.i17-12*z.i18-10*z.i19)+(1*z.i18)*(17-15)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-12*z.i15-19*z.i16+1*z.i17-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part4 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14+6*z.i15-6*z.i16+15*z.i17-10*z.i18-10*z.i19)-(1*z.i17)*(16-1)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14+6*z.i15-6*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-12*z.i15-19*z.i16+1*z.i17-10*z.i18-10*z.i19)+(1*z.i17)*(16-17)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-12*z.i15-19*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part5 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14+6*z.i15-6*z.i16-10*z.i18-10*z.i19)-(1*z.i16)*(16-1)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14+6*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-12*z.i15-19*z.i16-10*z.i18-10*z.i19)+(1*z.i16)*(16-18)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-12*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part6 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14+6*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i15)*(17-1)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-12*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i15)*(17-15)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part7 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i14)*(18-1)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i14)*(18-13)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part8 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i13)*(18-2)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i13)*(18-12)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part9 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i12)*(18-2)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i12)*(18-11)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part10 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i11)*(19-2)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i11)*(19-10)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part11 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i10)*(19-2)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i10)*(19-9)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part12 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i9)*(20-2)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i9)*(20-8)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part13 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i8)*(18-3)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i8)*(18-10)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part14 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i7)*(19-3)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i7)*(19-8)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part15 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i6)*(18-4)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i6)*(18-9)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part16 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i5)*(19-4)=7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i5)*(19-7)=7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part17 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i4)*(20-4)=7+11*r-31*z.i1+10*z.i2+9*z.i3-6*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i4)*(20-6)=7+11*r-31*z.i1-20*z.i2-18*z.i3-6*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part18 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  rw [show (7+11*r-31*z.i1+10*z.i2+9*z.i3-6*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)-(1*z.i3)*(19-5)=7+11*r-31*z.i1+10*z.i2-5*z.i3-6*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega,
      show (7+11*r-31*z.i1-20*z.i2-18*z.i3-6*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19)+(1*z.i3)*(19-6)=7+11*r-31*z.i1-20*z.i2-5*z.i3-6*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19 by omega]
  rw [ready]
  refine ⟨part19 hr b,?_⟩
  dsimp only [Row.dx, Row.dy]
  exact True.intro

theorem totalEleven (z : Col) : 1-3*z.i1+3*z.i2+3*z.i3+3*z.i4+3*z.i5+3*z.i6+3*z.i7+3*z.i8+3*z.i9+3*z.i10+3*z.i11+3*z.i12-3*z.i16=total 11 (list z) := by
  simp only [list,total,Row.loss]
  omega
theorem spanEleven (z : Col) : -14+42*z.i1+30*z.i2+27*z.i3+30*z.i4+27*z.i5+9*z.i6+27*z.i7+9*z.i8+30*z.i9+27*z.i10+12*z.i11+9*z.i12+36*z.i13+36*z.i14+18*z.i15+27*z.i16+18*z.i18+21*z.i19=span (list z) := by
  simp only [list,span,Row.dx,Row.dy]
  omega
theorem eleven (hr : 360≤r) : Counter r 11 := by
  obtain ⟨z,ec,fc,b⟩:=select r
  have a:=fees0 hr b
  dsimp only [Col.scaled] at a
  exact close (P:=17) (k:=0) (by simp [list]) (arms hr b) (spanEleven z) (totalEleven z) hr (by decide) (by decide) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end E612.Marsh
