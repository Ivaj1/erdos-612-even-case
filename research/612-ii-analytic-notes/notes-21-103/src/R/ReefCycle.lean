import ReefDebt
namespace E612.Reef
open Bridge Harbor Link Hill
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {r A B : Int} {i j n k m : Nat} {a u : Harbor.Seq}

open HalfCore
def Risk (r : Int) (a u : Harbor.Seq) (n : Nat) := ∃ i k, k<n ∧
  ¬chooseMark r a i ∧ chooseMark r a (i+3) ∧ segment (chooseMark r a) (i+3) k ∧
  ¬chooseMark r a (i+6+3*k) ∧ Debt r a u (i+3) k ∧
  net u (i+3) k≤6 ∧ quota r<25*loss u (i+3) k ∧ indexGap r a u (i+3) k≤29 ∧
  (3*(r:Rat)-1)*((net u (i+3) k:Rat)-3)+3*Beam.fundIn r a (i+3)≤(delta a (i+3):Rat) ∧
  (3*(r:Rat)-1)*((net u (i+3) k:Rat)-3)+3*Beam.fundOut r a (i+3+3*k)≤-(delta a (i+3+3*k):Rat) ∧
  Beam.fundIn r a (i+3)+charge (fee r u) (i+3) k+Beam.fundOut r a (i+3+3*k)<0 ∧
  charge (fee r u) (i+3) k<0 ∧
  (k:Int)*31*(3*r-1)<(15*r+4)*(delta a (i+3)-delta a (i+3+3*k)) ∧
  0<delta a (i+3)-delta a (i+3+3*k) ∧
  (k:Int)*31*(3*r-1)<(15*r+4)*(27*r-12)

theorem refineRisk (s : Word 9 r a u) (no : ¬Risk r a u n) : Clear r a u n := by
  intro i k hn z b v x
  by_cases d : Debt r a u (i+3) k
  · have t := unrounded s d
    have j : charge (fee r u) (i+3) k<0 := by
      have h1 : 0≤Beam.fundIn r a (i+3) := (Beam.money s.hr _ _).2.2
      have h2 : 0≤Beam.fundOut r a (i+3+3*k) := (Beam.money s.hr _ _).2.2
      grind
    obtain ⟨h,h1,h2⟩:=tight s b v d
    have l : quota r<25*loss u (i+3) k := by
      by_cases w : 25*loss u (i+3) k≤quota r
      · have := cover s b v w;grind
      omega
    have e : indexGap r a u (i+3) k≤29 := by
      by_cases w : 30≤indexGap r a u (i+3) k
      · have := byNet s w;grind
      omega
    exact False.elim (no ⟨i,k,hn,z,b,v,x,d,h,l,e,h1,h2,t,j,span s b v j⟩)
  unfold Debt at d;omega

theorem nine (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (ok : Clear r a u n) : r*9*n≤HalfCore.total a 0 n := by
  have w := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have s : Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),hr,ha,fun _ => hu _,fun i => by have := tr i;omega,w.pair⟩
  by_cases bad : HalfCore.total a 0 n<r*9*n
  · obtain ⟨i,k,_,l,b,_⟩:=Hill.witness hr pos pa pu ha hu tr cc bad
    have t := cycle s pa pu ok l b
    rw [Int.mul_comm 9 r] at t
    omega
  omega

theorem witness (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (bad : HalfCore.total a 0 n<r*9*n) : Risk r a u n := by
  have w := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have s : Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),hr,ha,fun _ => hu _,fun i => by have := tr i;omega,w.pair⟩
  apply Classical.byContradiction
  intro h
  have := nine hr pos pa pu ha hu tr cc (refineRisk s h)
  omega
end E612.Reef
