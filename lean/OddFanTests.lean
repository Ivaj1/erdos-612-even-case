import Odd.FanFinish
open E612.Odd

#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.Relaxed.claim116

#print axioms E612.Odd.Cross.Short.Frost.transfer
#print axioms E612.Odd.Cross.Short.Frost.cycle
#print axioms E612.Odd.Cross.Short.Frost.claim
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost.mark8
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost.size8
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost.control8
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost.row8
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost.small8
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost.allowed8
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost.bounds8
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost.transfer8
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost.pay8
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.Frost.claim8
#print axioms E612.Odd.Cross.Strip.Rime.End.smallSquare
#print axioms E612.Odd.Cross.Strip.Rime.End.largeSquare
#print axioms E612.Odd.Cross.Strip.Rime.End.loss
#print axioms E612.Odd.Cross.Strip.Rime.End.pay
#print axioms E612.Odd.Cross.Strip.Rime.cycle
#print axioms E612.Odd.Cross.Strip.Rime.claim
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.mark9
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.size9
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.control9
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.row9
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.small9
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.allowed9
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.bounds9
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.transfer9
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.pay9
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.claim9
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.Relaxed.control9R
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.Relaxed.pay9R
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.North.Relaxed.claim9R
#print axioms E612.Odd.Cross.Strip.Barrier.along
#print axioms E612.Odd.Cross.Strip.Barrier.exclude
#print axioms E612.Odd.Cross.Strip.Barrier.no42
#print axioms E612.Odd.Cross.Strip.Barrier.obstruction
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim208
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim210
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim212
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim214
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim217
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim220
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim223
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim226
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim229
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim232
#print axioms E612.Odd.Cross.Strip.Slab.Gully.Tile.Wide.claim235
#print axioms E612.Odd.Fan.frost
#print axioms E612.Odd.Fan.eight
#print axioms E612.Odd.Fan.original_eight
#print axioms E612.Odd.Fan.rime
#print axioms E612.Odd.Fan.blocks
#print axioms E612.Odd.Fan.explicit_iff
#print axioms E612.Odd.Fan.original
#print axioms E612.Odd.Fan.outside_nine
#print axioms E612.Odd.Fan.bands
#print axioms E612.Odd.Fan.exact_reduction
#print axioms E612.Odd.Fan.inventory
#print axioms E612.Odd.Fan.bounded

example : Eventual 2 (8*(3*2-1)) := Fan.original_eight (by decide) rfl
example : Eventual 45 (8*(3*45-1)) := Fan.original_eight (by decide) rfl
example : Eventual 46 (8*(3*46-1)) := Fan.original_eight (by decide) rfl
example : Eventual 47 (8*(3*47-1)) := Fan.original_eight (by decide) rfl
example : Eventual 48 (8*(3*48-1)) := Fan.original_eight (by decide) rfl
example : Eventual 85 (8*(3*85-1)) := Fan.original_eight (by decide) rfl
example : Eventual 86 (8*(3*86-1)) := Fan.original_eight (by decide) rfl
example : Eventual 192 (8*(3*192-1)) := Fan.original_eight (by decide) rfl
example : Eventual 1000000 (8*(3*1000000-1)) := Fan.original_eight (by decide) rfl
example : ¬Fan.remaining 41 9 := by decide +kernel
example : Fan.remaining 42 9 := by decide +kernel
example : Fan.remaining 80 9 := by decide +kernel
example : ¬Fan.remaining 81 9 := by decide +kernel
example : ¬Fan.remaining 84 9 := by decide +kernel
example : ¬Fan.remaining 85 9 := by decide +kernel
example : ¬Fan.remaining 86 9 := by decide +kernel
example : ¬Fan.remaining 88 9 := by decide +kernel
example : ¬Fan.remaining 89 9 := by decide +kernel
example : ¬Fan.remaining 90 9 := by decide +kernel
example : ¬Fan.remaining 115 9 := by decide +kernel
example : ¬Fan.remaining 116 9 := by decide +kernel
example : Fan.remaining 117 9 := by decide +kernel
example : Fan.remaining 192 9 := by decide +kernel
example : ¬Fan.remaining 193 9 := by decide +kernel
example : ¬Fan.remaining 207 9 := by decide +kernel
example : ¬Fan.remaining 208 9 := by decide +kernel
example : ¬Fan.remaining 209 9 := by decide +kernel
example : ¬Fan.remaining 210 9 := by decide +kernel
example : ¬Fan.remaining 211 9 := by decide +kernel
example : ¬Fan.remaining 212 9 := by decide +kernel
example : ¬Fan.remaining 213 9 := by decide +kernel
example : ¬Fan.remaining 214 9 := by decide +kernel
example : ¬Fan.remaining 237 9 := by decide +kernel
example : Fan.remaining 238 9 := by decide +kernel
example : Fan.remaining 455 9 := by decide +kernel
example : ¬Fan.remaining 456 9 := by decide +kernel
example : Eventual 81 (9*(3*81-1)) := (Fan.bands (r:=81) (t:=9) (by decide) (by decide) rfl).mpr le_rfl
example : Eventual 85 (9*(3*85-1)) := (Fan.bands (r:=85) (t:=9) (by decide) (by decide) rfl).mpr le_rfl
example : Eventual 89 (9*(3*89-1)) := (Fan.bands (r:=89) (t:=9) (by decide) (by decide) rfl).mpr le_rfl
example : Eventual 116 (9*(3*116-1)) := (Fan.bands (r:=116) (t:=9) (by decide) (by decide) rfl).mpr le_rfl
example : Eventual 115 (9*(3*115-1)) := (Fan.bands (r:=115) (t:=9) (by decide) (by decide) rfl).mpr le_rfl
example : Eventual 193 (9*(3*193-1)) := (Fan.bands (r:=193) (t:=9) (by decide) (by decide) rfl).mpr le_rfl
example : Eventual 207 (9*(3*207-1)) := (Fan.bands (r:=207) (t:=9) (by decide) (by decide) rfl).mpr le_rfl
example : Eventual 208 (9*(3*208-1)) := (Fan.bands (r:=208) (t:=9) (by decide) (by decide) rfl).mpr le_rfl
example : Eventual 237 (9*(3*237-1)) := (Fan.bands (r:=237) (t:=9) (by decide) (by decide) rfl).mpr le_rfl
example : Eventual 10 (10*(3*10-1)) ↔ Progress.rule 10 10 := Fan.outside_nine (by decide) (by decide) rfl (by decide)
example : Eventual 10 (11*(3*10-1)) ↔ Progress.rule 10 11 := Fan.outside_nine (by decide) (by decide) rfl (by decide)
example : Eventual 11 (10*(3*11-1)) ↔ Progress.rule 11 10 := Fan.outside_nine (by decide) (by decide) rfl (by decide)
example : Eventual 11 (11*(3*11-1)) ↔ Progress.rule 11 11 := Fan.outside_nine (by decide) (by decide) rfl (by decide)
example : Eventual 12 (10*(3*12-1)) ↔ Progress.rule 12 10 := Fan.outside_nine (by decide) (by decide) rfl (by decide)
example : Eventual 13 (10*(3*13-1)) ↔ Progress.rule 13 10 := Fan.outside_nine (by decide) (by decide) rfl (by decide)
example : Eventual 2 (99*(3*2-1)) ↔ Progress.rule 2 99 := Fan.outside_nine (by decide) (by decide) rfl (by decide)
example : Eventual 42 (10*(3*42-1)) ↔ Progress.rule 42 10 := Fan.outside_nine (by decide) (by decide) rfl (by decide)
example : Eventual 455 (11*(3*455-1)) ↔ Progress.rule 455 11 := Fan.outside_nine (by decide) (by decide) rfl (by decide)
