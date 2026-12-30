import AshTwelve
import OakExplicit

/- Audit across the two notes. Ordinary units for accounts and pools. -/
namespace E612.ChainAudit
open Large Ash Oak
variable {r t z d n : Int} {I J : Node}

theorem pathTrail (a : Oak.Path r t I J z d) : Trail r t I J (2*z) := by
  induction a with
  | stay h => simpa using Trail.stay h
  | more _ e ih =>
    obtain ⟨s,K,_,v,w,_⟩ := e
    rw [Int.mul_add]
    exact .next ih ⟨s,K,v,w⟩

theorem poolOf (a : reservoir r t I J z d) : pool r t I J z := by
  obtain ⟨K,M,u,v,_,_,f,p,q,s,e,_⟩ := a
  exact ⟨K,M,u,v,f,pathTrail p,pathTrail q,s,e⟩

theorem seriesOf (a : Account r t I J z d n) : Series r t I J z := by
  induction a with
  | one e => exact .one (poolOf e)
  | more _ m f ih => exact .next ih m (poolOf f)

-- The negative balance is essential. The drift bound alone does not enter the reverse proof.
theorem deficit (hr : 2 ≤ r) (ht : 1 ≤ t) (h : t ≤ r) :
    Counter r t ↔ ∃ I J z d n, Account r t I J z d n ∧ z < 0 ∧ d+n ≤ t-2 := by
  constructor
  · intro p
    obtain ⟨i,j,a,b,c,e,l,_,k⟩ := obstruction ⟨hr,ht⟩ h p
    exact ⟨i,j,a,b,c,e,l,k⟩
  rintro ⟨i,j,a,b,c,e,l,_⟩
  by_cases p : Counter r t
  · exact p
  exact False.elim (Int.not_le.mpr l ((exactSeries ⟨hr,ht⟩ h).mp p i j a (seriesOf e)))

theorem splitSeries (hr : 2 ≤ r) (ht : 1 ≤ t) (h : t ≤ r) :
    balanced r t ↔ ∃ H, divide r t H :=
  (exactSeries ⟨hr,ht⟩ h).symm.trans (division ⟨hr,ht⟩ h)

theorem driftOf (f : pool r t I J z) (v : z = mass r t I + mass r t J + 2*d) :
    reservoir r t I J z d := by
  obtain ⟨u,g⟩ := liftPool f
  have e := value g
  rwa [show d=u by omega]

theorem eleven : Account 11 10 L11I R11I (-3) (-9) 0 :=
  .one (driftOf lossEleven (by decide))

theorem twelve : Account 12 10 L12I R12I 0 (-9) 0 :=
  .one (driftOf tieTwelve (by decide))

theorem sixteen : Account 16 10 R16I R16I (-6) (-10) 1 := by
  have l : reservoir 16 10 R16I L16I 2 (-5) := driftOf (flip restSixteen) (by decide)
  have u : reservoir 16 10 L16I R16I 2 (-5) := driftOf restSixteen (by decide)
  exact Account.more (c := 10) (.one l) dueSixteen u

end E612.ChainAudit
#check @E612.ChainAudit.pathTrail
#print axioms E612.ChainAudit.pathTrail
#check @E612.ChainAudit.poolOf
#print axioms E612.ChainAudit.poolOf
#check @E612.ChainAudit.seriesOf
#print axioms E612.ChainAudit.seriesOf
#check @E612.ChainAudit.deficit
#print axioms E612.ChainAudit.deficit
#check @E612.ChainAudit.splitSeries
#print axioms E612.ChainAudit.splitSeries
#check @E612.ChainAudit.driftOf
#print axioms E612.ChainAudit.driftOf
#check @E612.ChainAudit.eleven
#print axioms E612.ChainAudit.eleven
#check @E612.ChainAudit.twelve
#print axioms E612.ChainAudit.twelve
#check @E612.ChainAudit.sixteen
#print axioms E612.ChainAudit.sixteen
