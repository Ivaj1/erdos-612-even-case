import LargeMinor
namespace E612.Large
set_option maxHeartbeats 5200000
set_option linter.unusedVariables false
variable {r τ n P p H C e x B i j m w U D q a b : Int}

theorem finite (s : Data r τ n P p H C e) (hr : r≤6) : Failure r τ := by
  obtain ⟨hn,_,_,_,_,_,_,_,_,_,b⟩ := short s hr rfl rfl rfl
  have := s.rank; have := s.seam;have := s.res;have := s.rem;have := s.rangeE
  subst n
  have h := bounds s
  have ii := single s hr rfl rfl
  have f := outerRun (m:=r-2) s (by omega) (by grind)
  have t := outerRun (m:=r-1) s (by omega) (by grind)
  rw [Int.one_mul,Int.add_assoc H P C] at f t
  have v := (f.join ii).join t.rev
  apply close s v <;> grind

theorem allLarge (hr : 4≤r) (ht : 216≤τ) : Counter r τ := by
  obtain ⟨n,P,p,H,C,e,s⟩ := choose hr ht
  by_cases h : 7≤r
  · exact (failed h s).counter
  exact (finite s (by omega)).counter
end E612.Large
