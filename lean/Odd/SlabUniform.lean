import Odd.SlabTail
import Odd.SlabCrest

/-! All checks and joins for the new surface at multiplier nine. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam.Tooth
set_option maxHeartbeats 3200000

theorem limits : Profile crest := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    norm_num [Spec.U,Spec.W,crest,unit,lim,lim',scale,height,minQ,cut]

theorem high9 {r d : ℕ} (hr : 456≤r) (hd : d=9*(3*r-1)) : Claim r d :=
  result limits (assemble (ns:=crestCells) (es:=crestEdges) (p:=crestPatch)
    limits.toFit crestTests crestBoundary) hr hd
end E612.Odd.Cross.Strip.Mesh.Beam.Tooth
