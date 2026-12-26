import Odd.AtlasCode
import Odd.AtlasEdges

/-! Integer tests for a normalized surface with two adjustable height bounds.
A horizontal displacement and its transpose use the same height bound. -/
namespace E612.Odd.Cross.Strip.Mesh.Beam

structure Spec where
  cfg : Params
  sumMax : ℕ
  sideMax : ℕ

def vertexOK (s : Spec) (a : Point) : Bool :=
  let m := (a.h-unit)+(unit-a.h)
  decide (a.z≤a.x) && (!(a.z==a.x) || m==0) &&
    decide (8*m+a.x+a.z≤ s.sumMax) && decide (16*m+2*a.x+a.z≤ s.sideMax)

def check (s : Spec) (n hint : ℕ) : Bool :=
  let a := unpack n
  let b := unpack (n/base^3)
  let c := unpack (n/base^6)
  let v := tri a b c
  vertexOK s a && vertexOK s b && vertexOK s c && valid s.cfg v &&
    rows s.cfg a b c v 62 6 hint

end E612.Odd.Cross.Strip.Mesh.Beam
