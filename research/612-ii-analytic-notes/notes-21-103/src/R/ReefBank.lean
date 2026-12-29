import ReefHole
namespace E612.Reef
open Bridge Harbor Link Hill
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {r A B : Int} {i j n k m : Nat} {a u : Harbor.Seq}


theorem fourCells (s : Word 9 r a u) (b : Hole (chooseMark r a) i 4) :
    rate r*(Beam.fundOut r a i+Beam.fundIn r a (i+4)) ≤ bodySum a u r i 4 := by
  have a1 := s.triple i
  have a2 := s.triple (i+1)
  have a3 := s.triple (i+2)
  have a4 := s.triple (i+3)
  have c := Harbor.pair s (i+1)
  have x := s.hu (i+1)
  have k := s.hu (i+2)
  have j := s.hu (i+3)
  have l := b.left
  have v := b.right
  unfold chooseMark at l v
  simp only [Nat.add_assoc,Nat.reduceAdd] at a1 a2 a3 a4 c x k j v
  have t := Beam.across s.hr x k (s.hu i) j (s.ha (i+4)) (s.ha (i+1)) l v c
    (by omega) (by omega) (by omega) (by omega)
  have f : Beam.fundOut r a i+Beam.fundIn r a (i+4) ≤
       (Beam.four r (u (i+1)) (u (i+2)) (u (i+3)) (u (i+4)) (a (i+1)):Rat) := by
    have := (Beam.money s.hr (a i) (a (i+1))).2.1
    have := (Beam.money s.hr (a (i+5)) (a (i+4))).2.1
    unfold Beam.fundOut Beam.fundIn
    simp only [Nat.add_assoc,Nat.reduceAdd];grind
  have c0 := Rat.mul_le_mul_of_nonneg_left f (scaling s.hr).2.2
  rw [evalBody s.hr]
  have := congrArg (fun v : Int => rate r*(v:Rat)) a3
  simp only [HalfCore.total,Nat.add_assoc,Nat.reduceAdd]
  unfold Beam.four cost at c0
  grind

theorem manyCells (s : Word 9 r a u) (b : Hole (chooseMark r a) i (k+5)) :
    rate r*(Beam.fundOut r a i+Beam.fundIn r a (i+(k+5))) ≤ bodySum a u r i (k+5) := by
  have t := pairOfEnds s b.left (b.none 3 (by omega) (by omega))
  have h := otherEnd (i:=i+k+2) s
    (by rw [show i+k+2=i+(k+2) by omega];exact b.none _ (by omega) (by omega))
    (by rw [show i+k+2+3=i+(k+5) by omega];exact b.right)
  have z := arcsZero s (i+2) k (by
    intro j x
    rw [show i+2+j+1=i+(j+3) by omega]
    exact b.none _ (by omega) (by omega))
  rw [arcsAlong s i (k+4),arcsEnd,arcsEnd,arcs,arcs]
  rw [show i+1+1=i+2 by omega,show i+(k+2)=i+k+2 by omega,
      show i+(k+3)=i+k+2+1 by omega,show i+(k+4)=i+k+2+2 by omega,
      show i+(k+5)=i+k+2+3 by omega]
  grind

theorem edgeFunds (s : Word 9 r a u) (b : Hole (chooseMark r a) i k) :
    rate r*(Beam.fundOut r a i+Beam.fundIn r a (i+k)) ≤ bodySum a u r i k := by
  have h:=b.long
  by_cases v : k=4
  · subst k;exact fourCells s b
  obtain ⟨m,rfl⟩ : ∃ m,k=m+5 := ⟨k-5,by omega⟩
  exact manyCells s b

theorem holeCost (s : Word 9 r a u) (b : Hole (chooseMark r a) i k) :
    -(massAt u i k:Rat) ≤ need r (a i) (a (i+1))+need r (a (i+k+1)) (a (i+k)) := by
  have h := edgeFunds s b
  have t := costBody s i k
  have m : 3*(Beam.fundOut r a i+Beam.fundIn r a (i+k)) ≤
     (3*(r:Rat)-1)*massAt u i k+(delta a (i+k):Rat)-delta a i := by
    apply Rat.le_of_mul_le_mul_left _ (rateOK s.hr)
    grind
  apply Rat.le_of_mul_le_mul_left _ (positive s.hr)
  have := form s.hr (a i) (a (i+1))
  have := form s.hr (a (i+k+1)) (a (i+k))
  unfold Beam.fundOut Beam.fundIn delta at m;grind

theorem holePaid (s : Word 9 r a u) (b : Hole (chooseMark r a) i k) :
    0≤2*massAt u i k + leave r a i + enter r a (i+k) := by
  have t := superround (c:= -massAt u i k) (x:=need r (a i) (a (i+1)))
      (y:=need r (a (i+k+1)) (a (i+k))) (by have:=holeCost s b;grind)
  unfold enter leave tag;omega

theorem seven (s : Word 9 r a u) (b : Hole (chooseMark r a) i k) : -7≤massAt u i k := by
  have := (enterBound s.hr b.left).2
  have := (enterBound s.hr b.right).1
  have := holePaid s b
  omega
end E612.Reef
