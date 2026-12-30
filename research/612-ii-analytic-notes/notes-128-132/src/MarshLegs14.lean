import MarshFees14
namespace E612.Marsh
open Large
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r t p q w x y z b u g i n k R H P W D A L E F M V J C B a s d j m v l o : Int}

set_option maxHeartbeats 35000000
variable {z ec fc : Col}
theorem part12 (hr : 360≤r) (b : bounds r z.scaled ec fc) :
    Row.ready ⟨8,20,2,1*z.i9⟩ r 11 (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8+10*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-20*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) := by
  have a:=fees12 hr b
  clear b
  dsimp only [Col.scaled] at a
  unfold Row.ready Lane.tests
  dsimp only
  omega

theorem part13 (hr : 360≤r) (b : bounds r z.scaled ec fc) :
    Row.ready ⟨10,18,3,1*z.i8⟩ r 11 (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+18*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7-5*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) := by
  have a:=fees13 hr b
  clear b
  dsimp only [Col.scaled] at a
  unfold Row.ready Lane.tests
  dsimp only
  omega

theorem part14 (hr : 360≤r) (b : bounds r z.scaled ec fc) :
    Row.ready ⟨8,19,3,1*z.i7⟩ r 11 (7+11*r-31*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+18*z.i6+9*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) (7+11*r-31*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-5*z.i6-18*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) := by
  have a:=fees14 hr b
  clear b
  dsimp only [Col.scaled] at a
  unfold Row.ready Lane.tests
  dsimp only
  omega
end E612.Marsh
