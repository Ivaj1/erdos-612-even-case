import OddDischarge

namespace E612.Odd
#print Claim
#print Eventual
#print Progress.rule
#print Progress.stop
#print Discharge.length
#print Discharge.Residual
#print Discharge.First
#print Discharge.Pays
#print Discharge.Barrier.Stops
#check Discharge.original
#check Discharge.asymptotic
#check Discharge.remaining
#check Discharge.graph
#check Discharge.Wave.obstruction
#check Discharge.Seam.no_transfer
#check Discharge.Barrier.example9

#print axioms Discharge.table
#print axioms Discharge.Star.flip
#print axioms Discharge.Star.star
#print axioms Discharge.Star.room
#print axioms Discharge.Star.strict
#print axioms Discharge.Star.normalized
#print axioms Discharge.Star.options
#print axioms Discharge.lip
#print axioms Discharge.Star.one
#print axioms Discharge.Star.flat
#print axioms Discharge.Star.pay
#print axioms Discharge.Band.total
#print axioms Discharge.Band.high
#print axioms Discharge.center
#print axioms Discharge.step
#print axioms Discharge.segment
#print axioms Discharge.phase
#print axioms Discharge.stable
#print axioms Discharge.drop
#print axioms Discharge.distance
#print axioms Discharge.other
#print axioms Discharge.heavy_table
#print axioms Discharge.Star.high
#print axioms Discharge.heavy
#print axioms Discharge.once
#print axioms Discharge.isolated
#print axioms Discharge.reserve
#print axioms Discharge.pack
#print axioms Discharge.Pays.append
#print axioms Discharge.skip
#print axioms Discharge.wide
#print axioms Discharge.three_paid
#print axioms Discharge.tiles
#print axioms Discharge.bound
#print axioms Discharge.holes
#print axioms Discharge.Wave.a0
#print axioms Discharge.Wave.a1
#print axioms Discharge.Wave.a2
#print axioms Discharge.Wave.a3
#print axioms Discharge.Wave.a4
#print axioms Discharge.Wave.cases3
#print axioms Discharge.Wave.per
#print axioms Discharge.Wave.zp
#print axioms Discharge.Wave.wa
#print axioms Discharge.Wave.vu
#print axioms Discharge.Wave.wu
#print axioms Discharge.Wave.bound
#print axioms Discharge.Wave.rise
#print axioms Discharge.Wave.path
#print axioms Discharge.Wave.Params.tall
#print axioms Discharge.Wave.Params.xy
#print axioms Discharge.Wave.Params.pos
#print axioms Discharge.Wave.Params.inside
#print axioms Discharge.Wave.Params.outside
#print axioms Discharge.Wave.feasible
#print axioms Discharge.Wave.Params.paid
#print axioms Discharge.Wave.Params.pivot
#print axioms Discharge.Wave.Params.word
#print axioms Discharge.Wave.Params.total
#print axioms Discharge.Wave.Params.alarm_on
#print axioms Discharge.Wave.Params.saturated
#print axioms Discharge.Wave.exact_cost
#print axioms Discharge.Wave.shortfall
#print axioms Discharge.Wave.Params.negative
#print axioms Discharge.Wave.obstruction
#print axioms Discharge.Seam.per
#print axioms Discharge.Seam.on_period
#print axioms Discharge.Seam.Fit.sizes
#print axioms Discharge.Seam.Fit.slots
#print axioms Discharge.Seam.Fit.word
#print axioms Discharge.Seam.block
#print axioms Discharge.Seam.no_transfer
#print axioms Discharge.Tiling.partition
#print axioms Discharge.Tiling.pieces
#print axioms Discharge.Descends.cost
#print axioms Discharge.Descends.blocked
#print axioms Discharge.Descends.price
#print axioms Discharge.Descends.linear
#print axioms Discharge.pays_mod
#print axioms Discharge.Barrier.sound
#print axioms Discharge.Barrier.example5
#print axioms Discharge.Barrier.example6
#print axioms Discharge.Barrier.example7
#print axioms Discharge.Barrier.example8
#print axioms Discharge.Barrier.example9
#print axioms Discharge.necessary
#print axioms Discharge.positive_events
#print axioms Discharge.restrictions
#print axioms Discharge.zeroFree
#print axioms Discharge.exact_iff
#print axioms Discharge.graph
#print axioms Discharge.two
#print axioms Discharge.original
#print axioms Discharge.asymptotic
#print axioms Discharge.refilter
#print axioms Discharge.remaining
#print axioms Discharge.Partition.paid
#print axioms Discharge.skip_chunk
#print axioms Discharge.Pieces.paid
#print axioms Discharge.repeated
#print axioms Discharge.bounded

-- Lower bounds at the largest rank still under consideration in each column.
example (n : ℕ) (hn : n%3 = 0) (h : Discharge.length 127 5 n) :
    261 ≤ n := by
  unfold Discharge.length at h
  rw [ite_eq_left hn] at h
  omega

example (n : ℕ) (hn : n%3 ≠ 0) (h : Discharge.length 127 5 n) :
    121 ≤ n := by
  unfold Discharge.length at h
  rw [ite_eq_right hn] at h
  omega

example (n : ℕ) (hn : n%3 = 0) (h : Discharge.length 139 6 n) :
    270 ≤ n := by
  unfold Discharge.length at h
  rw [ite_eq_left hn] at h
  omega

example (n : ℕ) (hn : n%3 ≠ 0) (h : Discharge.length 139 6 n) :
    127 ≤ n := by
  unfold Discharge.length at h
  rw [ite_eq_right hn] at h
  omega

example (n : ℕ) (hn : n%3 = 0) (h : Discharge.length 756 7 n) :
    1401 ≤ n := by
  unfold Discharge.length at h
  rw [ite_eq_left hn] at h
  omega

example (n : ℕ) (hn : n%3 ≠ 0) (h : Discharge.length 756 7 n) :
    662 ≤ n := by
  unfold Discharge.length at h
  rw [ite_eq_right hn] at h
  omega

example (n : ℕ) (hn : n%3 = 0) (h : Discharge.length 948167 8 n) :
    1706703 ≤ n := by
  unfold Discharge.length at h
  rw [ite_eq_left hn] at h
  omega

example (n : ℕ) (hn : n%3 ≠ 0) (h : Discharge.length 948167 8 n) :
    812716 ≤ n := by
  unfold Discharge.length at h
  rw [ite_eq_right hn] at h
  omega

example (n : ℕ) (hn : n%3 = 0) (h : Discharge.length 12633106 9 n) :
    22265850 ≤ n := by
  unfold Discharge.length at h
  rw [ite_eq_left hn] at h
  omega

example (n : ℕ) (hn : n%3 ≠ 0) (h : Discharge.length 12633106 9 n) :
    10659184 ≤ n := by
  unfold Discharge.length at h
  rw [ite_eq_right hn] at h
  omega

example : Discharge.Band 200 9 5391 := ⟨by decide,by decide,by decide,rfl⟩

example : ∃ a u, Scalar.Word (2*200) 5391 696 a u ∧
    ∀ i m b, Discharge.Pieces 200 9 30 a u i (m*696) b → m ≤ 2*b := by
  obtain ⟨a,u,h,_,_,_,f⟩ := Discharge.Barrier.example9
  exact ⟨a,u,h,f⟩

end E612.Odd
