import Odd.TileFinish
import Odd.TileRays
open E612.Odd

#print axioms Cross.Strip.Slab.Gully.Tile.certifySlice
#print axioms Cross.Strip.Slab.Gully.Tile.link
#print axioms Cross.Strip.Slab.Gully.Tile.gradient
#print axioms Cross.Strip.Slab.Gully.Tile.slopes
#print axioms Cross.Strip.Slab.Gully.Tile.control
#print axioms Cross.Strip.Slab.Gully.Tile.combine
#print axioms Cross.Strip.Slab.Gully.Tile.key_valid
#print axioms Cross.Strip.Slab.Gully.Tile.aligned_children
#print axioms Cross.Strip.Slab.Gully.Tile.key_iff
#print axioms Cross.Strip.Slab.Gully.Tile.level_ok
#print axioms Cross.Strip.Slab.Gully.Tile.largest
#print axioms Cross.Strip.Slab.Gully.Tile.query_valid
#print axioms Cross.Strip.Slab.Gully.Tile.translated
#print axioms Cross.Strip.Slab.Gully.Tile.charge_iff
#print axioms Cross.Strip.Slab.Gully.Tile.coverage
#print axioms Cross.Strip.Slab.Gully.Tile.small
#print axioms Cross.Strip.Slab.Gully.Tile.selected
#print axioms Cross.Strip.Slab.Gully.Tile.pay
#print axioms Cross.Strip.Slab.Gully.Tile.costly
#print axioms Cross.Strip.Slab.Gully.Tile.same
#print axioms Cross.Strip.Slab.Gully.Tile.pointwise
#print axioms Cross.Strip.Slab.Gully.Tile.plan
#print axioms Cross.Strip.Slab.Gully.Tile.full199
#print axioms Cross.Strip.Slab.Gully.Tile.good199
#print axioms Cross.Strip.Slab.Gully.Tile.sharp199
#print axioms Cross.Strip.Slab.Gully.Tile.plan199
#print axioms Cross.Strip.Slab.Gully.Tile.block199
#print axioms Cross.Strip.Slab.Gully.Tile.claim199
#print axioms Cross.Strip.Slab.Gully.Tile.full202
#print axioms Cross.Strip.Slab.Gully.Tile.good202
#print axioms Cross.Strip.Slab.Gully.Tile.sharp202
#print axioms Cross.Strip.Slab.Gully.Tile.plan202
#print axioms Cross.Strip.Slab.Gully.Tile.block202
#print axioms Cross.Strip.Slab.Gully.Tile.claim202
#print axioms Sector.centre
#print axioms Sector.add_chain
#print axioms Sector.variation
#print axioms Sector.absolute
#print axioms Sector.sample8
#print axioms Sector.sample9
#print axioms Sector.must8
#print axioms Sector.must9
#print axioms Sector.incompatible
#print axioms Sector.excluded8
#print axioms Sector.excluded9
#print axioms Sector.check8_1
#print axioms Sector.check8_2
#print axioms Sector.three8
#print axioms Sector.check9_1
#print axioms Sector.check9_2
#print axioms Sector.three9
#print axioms Tile.six
#print axioms Tile.explicit_iff
#print axioms Tile.original
#print axioms Tile.through204
#print axioms Tile.exact_reduction
#print axioms Tile.inventory

#print axioms Sector.Taper.estimate
#print axioms Sector.Taper.chain
#print axioms Sector.Taper.bound
#print axioms Sector.Taper.upper8_ok
#print axioms Sector.Taper.lower8_ok
#print axioms Sector.Taper.lower9_ok
#print axioms Sector.Taper.no_linear8
#print axioms Sector.Taper.centre9
#print axioms Sector.Taper.no_taper9
#print axioms Sector.Taper.clipped
#print axioms Sector.Taper.no_clip9

#check Tile.original
#check Tile.exact_reduction
#check Sector.Large

example : Eventual 199 5364 := (Tile.through204 (by decide) (by decide) (t:=9)
  (by decide) (by decide)).mpr (by decide)
example : Claim 201 5418 := Tile.six (by decide) (by decide) (by decide)
example : Claim 202 5445 := Tile.six (by decide) (by decide) (by decide)
example : Claim 204 5499 := Tile.six (by decide) (by decide) (by decide)
example : Tile.remaining 205 9 ∧ Tile.remaining 455 9 ∧ ¬Tile.remaining 456 9 ∧
    ¬Tile.remaining 198 9 ∧ ¬Tile.remaining 199 9 ∧ ¬Tile.remaining 204 9 := by decide +kernel
example : Tile.remaining 46 8 ∧ Tile.remaining 85 8 ∧ ¬Tile.remaining 86 8 ∧
    Tile.remaining 42 9 ∧ Tile.remaining 192 9 ∧ ¬Tile.remaining 193 9 := by decide +kernel
example : ¬Progress.rule 10 10 ∧ Progress.rule 10 11 ∧ ¬Progress.rule 11 10 ∧
    Progress.rule 11 11 ∧ Progress.rule 12 10 ∧ ¬Progress.rule 13 10 := by
  unfold Progress.rule;omega

open Cross.Strip.Slab.Gully.Tile in
example : level 24 11 = 3 ∧ level 25 11 = 0 ∧ level 24 7 = 2 := by decide +kernel

open Cross.Strip.Slab.Gully.Tile in
example : (query (fun x => (x%5 : ℕ)) 0 3 8).high = 1 ∧
    (query (fun x => (x%5 : ℕ)) 0 3 8).low = -3 ∧
    (query (fun x => (x%5 : ℕ)) 0 3 8).delta = -2 ∧
    (query (fun x => (x%5 : ℕ)) 1 6 0).high = 0 := by decide +kernel
