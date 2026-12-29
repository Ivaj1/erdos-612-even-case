import ShiftMask
import LargeCounter
namespace E612.Rays
open Large
variable {r : Int}
def priceShift (r : Int) := ∃ f, Shift.computed r f ∧ Shift.divided r f

theorem useShift (hr : 4600≤r) (b : priceShift r) : ¬Counter r 9 := by
  obtain ⟨f,l,s⟩:=b
  rintro ⟨n,a,u,h,pa,pu,ha,hu,e,cc,bad⟩
  exact Int.not_lt.mpr (Shift.lower hr l s (fun i => (ha i).1) hu e cc pa pu) bad

end E612.Rays

#print E612.Rays.priceShift
#check @E612.Rays.useShift
#print axioms E612.Rays.useShift
