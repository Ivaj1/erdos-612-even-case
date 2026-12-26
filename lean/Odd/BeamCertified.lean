import Odd.BeamEight
import Odd.BeamSmall
import Odd.BeamLarge

/-! Uniform graph theorems with all numeric and incidence tests discharged. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam
set_option maxHeartbeats 2400000
theorem fit8 : Oct small := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Spec.U,Spec.W,small,unit,lim,lim',scale,height,minQ,cut]

theorem fit9 : Nine large := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Spec.U,Spec.W,large,unit,lim,lim',scale,height,minQ,cut]

theorem eight {r d : ℕ} (hr : 89≤r) (hd : d=8*(3*r-1)) : Claim r d :=
  result8 fit8 (certify (ns:=smallCells) (p:=smallPatch)
    fit8.toFit smallTests smallBoundary.2) hr hd

theorem nine {r d : ℕ} (hr : 550≤r) (hd : d=9*(3*r-1)) : Claim r d :=
  result9 fit9 (assemble (ns:=largeCells) (es:=largeEdges) (p:=largePatch)
    fit9.toFit largeTests largeBoundary) hr hd
end E612.Odd.Cross.Strip.Mesh.Beam
