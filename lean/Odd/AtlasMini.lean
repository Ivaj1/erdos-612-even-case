import Odd.AtlasEdges
import Odd.AtlasGates
namespace E612.Odd.Cross.Strip.Mesh
def six : Params := ⟨6,32,50⟩
def seven : Params := ⟨7,34,50⟩
def oct : Params := ⟨8,115,50⟩
def compactVertex (s : Params) (v : Point) :=
  let m := (v.h-unit)+(unit-v.h)
  decide (v.z ≤ v.x) && (!(v.z==v.x) || m==0) &&
  decide (100*(v.x+v.z+8*m)≤(if s.t=6 then 840 else if s.t=7 then 1002 else 1185)*unit)
def compact (s : Params) (n h : ℕ) :=
  let a := unpack n
  let b := unpack (n/(base^3))
  let c := unpack (n/(base^6))
  let t := tri a b c
  compactVertex s a && compactVertex s b && compactVertex s c &&
  valid s t && decide (test s t s.stop (minQ s) 1) && decide (test s t 1 (minQ s) s.stop)
    && rows s a b c t 62 (minQ s) h
def fringe (s : Params) (v : Point) :=
  v.h==unit && decide (v.z≤v.x) && decide (v.x+v.z≤80*unit) &&
  decide ((if s.t=6 then 8 else if s.t=7 then 10 else 11)*unit≤v.x+v.z)
def extraCheck (s : Params) (n : ℕ) :=
  let a := unpack (A n)
  let b := unpack (B n)
  let c := unpack (C n)
  fringe s a && fringe s b && fringe s c && decide (0<(tri a b c).d)
def miniAudit (s : Params) (ns : List ℕ) (p : Patch) : Bool :=
  top p.roof && p.sides.all wall && p.extra.all (extraCheck s) &&
    closed (ns++p.extra) (p.roof::p.sides)
end E612.Odd.Cross.Strip.Mesh
