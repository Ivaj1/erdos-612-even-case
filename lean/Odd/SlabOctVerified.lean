import Odd.SlabOct
import Odd.SlabOctagon

/-! The smaller loss applies at the threshold of the second surface. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam.Tooth
set_option maxHeartbeats 3200000

theorem limits8 : Improved.Oct octagon := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Spec.U,Spec.W,octagon,unit,lim,lim',scale,height,minQ,cut]

theorem high8 {r d : ℕ} (hr : 86≤r) (hd : d=8*(3*r-1)) : Claim r d :=
  Improved.result8 limits8 (assemble (ns:=octagonCells) (es:=octagonEdges) (p:=octagonPatch)
    limits8.toFit octagonTests octagonBoundary) hr hd

end E612.Odd.Cross.Strip.Mesh.Beam.Tooth
