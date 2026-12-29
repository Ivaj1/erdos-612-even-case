import ReachCorner
import LargeCounter
namespace E612.Bows
open Large
variable {r : Int}
def priceReach (r : Int) := ∃ f, Reach.computed r f ∧ Reach.divided r f

theorem useReach (hr : 500≤r) (b : priceReach r) : ¬Counter r 9 := by
  obtain ⟨f,l,s⟩:=b
  rintro ⟨n,a,u,h,pa,pu,ha,hu,e,cc,bad⟩
  exact Int.not_lt.mpr (Reach.lower hr l s (fun i => (ha i).1) hu e cc pa pu) bad

end E612.Bows

#print E612.Bows.priceReach
#check @E612.Bows.useReach
#print axioms E612.Bows.useReach
