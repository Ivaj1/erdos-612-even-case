import ReefRoute
namespace E612.Reef
open Bridge Harbor Link Hill
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {r A B : Int} {i j n k m : Nat} {a u : Harbor.Seq}

def Debt (r : Int) (a u : Harbor.Seq) (i k : Nat) : Prop :=
  2*net u i k < enter r a i + leave r a (i+3*k)

theorem unrounded (s : Word 9 r a u) (d : Debt r a u i k) :
    Beam.fundIn r a i+charge (fee r u) i k+Beam.fundOut r a (i+3*k)<0 := by
  by_cases f : 0≤Beam.fundIn r a i+charge (fee r u) i k+Beam.fundOut r a (i+3*k)
  · have t := telescope s i k
    have v := form s.hr (a (i+1)) (a i)
    have w := form s.hr (a (i+3*k)) (a (i+3*k+1))
    have b : need r (a (i+1)) (a i)+need r (a (i+3*k)) (a (i+3*k+1))≤(net u i k:Rat) := by
      apply Rat.le_of_mul_le_mul_left _ (positive s.hr)
      unfold delta at t
      unfold Beam.fundIn Beam.fundOut at f
      unfold net;grind
    have := subround b
    unfold Debt enter leave tag at d
    omega
  grind

theorem tight (s : Word 9 r a u) (b : chooseMark r a i)
    (v : segment (chooseMark r a) i k) (d : Debt r a u i k) :
    net u i k ≤ 6 ∧
    (3*(r:Rat)-1)*((net u i k:Rat)-3)+3*Beam.fundIn r a i≤(delta a i:Rat) ∧
    (3*(r:Rat)-1)*((net u i k:Rat)-3)+3*Beam.fundOut r a (i+3*k)≤-(delta a (i+3*k):Rat) := by
  have t := (enterBound s.hr b).1
  have h := (enterBound s.hr (reached v b)).2
  unfold Debt at d
  have v1 : 2*(net u i k-3)≤enter r a i := by omega
  have v2 : 2*(net u i k-3)≤leave r a (i+3*k) := by omega
  have := reserveTag s.hr v1
  have := reserveTag s.hr v2
  refine ⟨by omega,?_,?_⟩
  all_goals unfold delta;try unfold Beam.fundIn
  all_goals try unfold Beam.fundOut
  all_goals grind

theorem barrier (s : Word 9 r a u) (b : chooseMark r a i)
    (v : segment (chooseMark r a) i k) (d : Debt r a u i k) :
    2*(3*r-1)*(net u i k-3)+slack r (a (i+1)) (a i) ≤ 21*r+9 ∧
    2*(3*r-1)*(net u i k-3)+slack r (a (i+3*k)) (a (i+3*k+1)) ≤ 21*r+9 := by
  obtain ⟨_,h,l⟩:=tight s b v d
  have := (Beam.money s.hr (a (i+1)) (a i)).1
  have := (Beam.money s.hr (a (i+3*k)) (a (i+3*k+1))).1
  have := exactSlack r (a (i+1)) (a i)
  have := exactSlack r (a (i+3*k)) (a (i+3*k+1))
  unfold Beam.fundIn delta at h
  unfold Beam.fundOut delta at l
  constructor
  all_goals apply Rat.intCast_le_intCast.mp;grind

theorem paid7 (s : Word 9 r a u) (b : chooseMark r a i)
    (v : segment (chooseMark r a) i k) (e : 7≤net u i k) : ¬Debt r a u i k :=
  fun d => by have := (tight s b v d).1;omega

theorem cycle (s : Word 9 r a u) (pa : HalfCore.per n a) (pu : HalfCore.per n u)
    (ok : Clear r a u n) (l : ¬chooseMark r a i) (b : chooseMark r a (i+3)) :
    9*r*n≤HalfCore.total a 0 n := by
  have m := (choice s pa).2.2
  have t := route s (choice s pa).1 ok (Nat.le_refl n) l b
    (by rw [m];exact l)
    (by rw [show i+n+3=i+3+n by omega,m];exact b)
  have h : enter r a (i+n+3)=enter r a (i+3) := by
    unfold enter
    rw [show i+n+3+1=i+3+1+n by omega,show i+n+3=i+3+n by omega,pa,pa]
  by_cases bad : HalfCore.total a 0 n<r*9*n
  · have := periodBad s pa pu bad (i+3)
    omega
  rw [Int.mul_comm 9 r];omega
end E612.Reef
