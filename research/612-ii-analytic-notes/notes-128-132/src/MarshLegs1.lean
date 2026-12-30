import MarshFees1
namespace E612.Marsh
open Large
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

variable {r t p q w x y z b u g i n k R H P W D A L E F M V J C B a s d j m v l o : Int}

set_option maxHeartbeats 35000000
variable {z ec fc : Col}
theorem part1 (hr : 360≤r) (b : bounds r z.scaled ec fc) :
    Row.ready ⟨17,16,1,-1+3*z.i1-1*z.i6-1*z.i8-1*z.i11-1*z.i12+1*z.i13+1*z.i14+1*z.i16-1*z.i17⟩ r 11 (-8+11*r+14*z.i1+10*z.i2+9*z.i3+10*z.i4+9*z.i5+3*z.i6+9*z.i7+3*z.i8+10*z.i9+9*z.i10+4*z.i11+3*z.i12+12*z.i13+12*z.i14+6*z.i15+9*z.i16+6*z.i18+7*z.i19) (6+11*r-28*z.i1-20*z.i2-18*z.i3-20*z.i4-18*z.i5-6*z.i6-18*z.i7-6*z.i8-20*z.i9-18*z.i10-8*z.i11-6*z.i12-24*z.i13-24*z.i14-12*z.i15-18*z.i16-12*z.i18-14*z.i19) := by
  have a:=fees1 hr b
  clear b
  dsimp only [Col.scaled] at a
  unfold Row.ready Lane.tests
  dsimp only
  omega
end E612.Marsh
