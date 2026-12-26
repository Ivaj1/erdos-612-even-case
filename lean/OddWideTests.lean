import Odd.WideFinish
open E612.Odd
open E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide
#print axioms E612.WideWords.flag_ge
#print axioms E612.WideWords.flag_mask
#print axioms E612.WideWords.clear
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Bounds.high
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.remaining
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Board.limitAt
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Board.guard
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Board.difference
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream.window
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream.readTag
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream.readPrice
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.coord
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.localXY
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream.gridXY
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream.flagAt
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream.size
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Stream.smooth
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.compareAt
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.transfer
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.block
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.gradient
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.control
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.plan
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.certifySlice
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.link
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.full205
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.good205
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.sharp205
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.plan205
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.block205
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim205

#print axioms E612.Odd.Radial.adjusts
#print axioms E612.Odd.Radial.path
#print axioms E612.Odd.Radial.merge_total
#print axioms E612.Odd.Radial.combine
#print axioms E612.Odd.Radial.excludes
#print axioms E612.Odd.Radial.cert8
#print axioms E612.Odd.Radial.cert9
#print axioms E612.Odd.Radial.cert56
#print axioms E612.Odd.Radial.no_flux8
#print axioms E612.Odd.Radial.no_flux9
#print axioms E612.Odd.Radial.no_flux56
#print axioms E612.Odd.Radial.no_base8
#print axioms E612.Odd.Radial.no_base9
#print axioms E612.Odd.Radial.no_base56
#print axioms E612.Odd.Radial.increasing
#print axioms E612.Odd.Radial.ends_iff
#print axioms E612.Odd.Radial.no_trial8
#print axioms E612.Odd.Radial.no_trial9
#print axioms E612.Odd.Radial.attain
#print axioms E612.Odd.Radial.finite_face
#print axioms E612.Odd.Radial.test_eq
#print axioms E612.Odd.Radial.transfer
#print axioms E612.Odd.Radial.regions_iff
#print axioms E612.Odd.Radial.regions_all

#print axioms E612.Odd.Wide.three
#print axioms E612.Odd.Wide.explicit_iff
#print axioms E612.Odd.Wide.through207
#print axioms E612.Odd.Wide.original
#print axioms E612.Odd.Wide.exact_reduction
#print axioms E612.Odd.Wide.regional_reduction
#print axioms E612.Odd.Wide.requires_variation8
#print axioms E612.Odd.Wide.requires_variation9
#print axioms E612.Odd.Wide.inventory

#check Wide.original
#check Wide.exact_reduction
#check Wide.regional_reduction
#check Radial.no_flux8
#check Radial.no_flux9
#check Radial.no_flux56
#check Radial.regions_iff

example : Claim 205 5526 := Wide.three (by decide) (by decide) (by decide)
example : Claim 206 5553 := Wide.three (by decide) (by decide) (by decide)
example : Eventual 207 5580 :=
  (Wide.through207 (by decide) (by decide) (t:=9) (by decide) (by decide)).mpr (by decide)
example : ¬Wide.remaining 204 9 ∧ ¬Wide.remaining 205 9 ∧ ¬Wide.remaining 207 9 ∧
    Wide.remaining 208 9 ∧ Wide.remaining 455 9 ∧ ¬Wide.remaining 456 9 := by decide +kernel
example : Wide.remaining 46 8 ∧ Wide.remaining 85 8 ∧ ¬Wide.remaining 86 8 ∧
    Wide.remaining 42 9 ∧ Wide.remaining 192 9 ∧ ¬Wide.remaining 193 9 := by decide +kernel
example : ¬Progress.rule 10 10 ∧ Progress.rule 10 11 ∧ ¬Progress.rule 11 10 ∧
    Progress.rule 11 11 ∧ Progress.rule 12 10 ∧ ¬Progress.rule 13 10 := by
  unfold Progress.rule;omega
example : Bounds 453 458 := remaining (by decide) (by decide) (by decide)
example : Bounds 585 585 := ⟨by decide,by decide,by decide⟩
example : ¬Bounds 585 586 := fun h => by have := h.high;omega
example : (Radial.rows8.length,Radial.rows9.length)=(40,15) := by decide +kernel
