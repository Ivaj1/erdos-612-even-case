import Odd.AnchorMove
import Odd.AnchorRidge

/-! All checks and joins for the new surface at multiplier nine. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam.Anchor
set_option maxHeartbeats 3200000

theorem limits : Profile ridge := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Spec.U,Spec.W,ridge,unit,lim,lim',scale,height,minQ,cut]

theorem high9 {r d : ℕ} (hr : 475≤r) (hd : d=9*(3*r-1)) : Claim r d :=
  result limits (assemble (ns:=ridgeCells) (es:=ridgeEdges) (p:=ridgePatch)
    limits.toFit ridgeTests ridgeBoundary) hr hd
end E612.Odd.Cross.Strip.Mesh.Beam.Anchor
