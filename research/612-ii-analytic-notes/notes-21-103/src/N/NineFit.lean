import NineMask
import LargeCounter
namespace E612.Rays
open Large
variable {r : Int}
def priceNine (r : Int) := ∃ f, Nine.computed r f ∧ Nine.divided r f

theorem useNine (hr : 100000≤r) (b : priceNine r) : ¬Counter r 9 := by
  obtain ⟨f,l,s⟩:=b
  rintro ⟨n,a,u,h,pa,pu,ha,hu,e,cc,bad⟩
  exact Int.not_lt.mpr (Nine.lower hr l s (fun i => (ha i).1) hu e cc pa pu) bad

end E612.Rays

#print E612.Rays.priceNine
#check @E612.Rays.useNine
#print axioms E612.Rays.useNine
