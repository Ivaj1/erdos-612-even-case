import MarshFees19
namespace E612.Marsh
open Large
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r t p q w x y z b u g i n k R H P W D A L E F M V J C B a s d j m v l o : Int}

set_option maxHeartbeats 35000000
variable {z ec fc : Col}
theorem part18 (hr : 360≤r) (b : bounds r z.scaled ec fc) :
    Row.ready ⟨6,19,5,1*z.i3⟩ r 11 (7+11*r-31*z.i1+10*z.i2+9*z.i3-6*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) (7+11*r-31*z.i1-20*z.i2-18*z.i3-6*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) := by
  have a:=fees18 hr b
  clear b
  dsimp only [Col.scaled] at a
  unfold Row.ready Lane.tests
  dsimp only
  omega

theorem part19 (hr : 360≤r) (b : bounds r z.scaled ec fc) :
    Row.ready ⟨5,20,5,1*z.i2⟩ r 11 (7+11*r-31*z.i1+10*z.i2-5*z.i3-6*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) (7+11*r-31*z.i1-20*z.i2-5*z.i3-6*z.i4-6*z.i5+4*z.i6-7*z.i7+3*z.i8-8*z.i9-8*z.i10+2*z.i11+2*z.i12-19*z.i13-20*z.i14-10*z.i15-21*z.i16-10*z.i18-10*z.i19) := by
  have a:=fees19 hr b
  clear b
  dsimp only [Col.scaled] at a
  unfold Row.ready Lane.tests
  dsimp only
  omega
end E612.Marsh
