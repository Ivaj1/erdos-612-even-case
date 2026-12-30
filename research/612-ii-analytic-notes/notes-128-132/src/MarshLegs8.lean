import MarshFees8
namespace E612.Marsh
open Large
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r t p q w x y z b u g i n k R H P W D A L E F M V J C B a s d j m v l o : Int}

set_option maxHeartbeats 35000000
variable {z ec fc : Col}
theorem part6 (hr : 360≤r) (b : bounds r z.scaled ec fc) :
    Row.ready ⟨15,17,1,1*z.i15⟩ r 11 (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14+6*z.i15-21*z.i16-10*z.i18-10*z.i19) (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-12*z.i15-21*z.i16-10*z.i18-10*z.i19) := by
  have a:=fees6 hr b
  clear b
  dsimp only [Col.scaled] at a
  unfold Row.ready Lane.tests
  dsimp only
  omega

theorem part7 (hr : 360≤r) (b : bounds r z.scaled ec fc) :
    Row.ready ⟨13,18,1,1*z.i14⟩ r 11 (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-3*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-25*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) := by
  have a:=fees7 hr b
  clear b
  dsimp only [Col.scaled] at a
  unfold Row.ready Lane.tests
  dsimp only
  omega

theorem part8 (hr : 360≤r) (b : bounds r z.scaled ec fc) :
    Row.ready ⟨12,18,2,1*z.i13⟩ r 11 (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9+9*z.i10+19*z.i11+18*z.i12-3*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-18*z.i10-7*z.i11-5*z.i12-25*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) := by
  have a:=fees8 hr b
  clear b
  dsimp only [Col.scaled] at a
  unfold Row.ready Lane.tests
  dsimp only
  omega
end E612.Marsh
