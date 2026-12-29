import HillFinal
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Link Harbor
variable {a u : Harbor.Seq} {i k n : Nat}

def net (u : Harbor.Seq) (i k : Nat) := earn u i k-loss u i k
def slack (r A B : Int) := 27*r-9-2*A-B+3*max 0 (B-2*r+6)
def indexGap (r : Int) (a u : Harbor.Seq) (i k : Nat) :=
  slack r (a (i+1)) (a i)+slack r (a (i+3*k)) (a (i+3*k+1))+
    2*(3*r-1)*(net u i k-7)

theorem exactSlack (r A B : Int) :
    (slack r A B:Rat) = 6*Beam.pledge r B-2*((A:Rat)-B)+21*r+9 := by
  unfold slack Beam.pledge
  by_cases h : 0≤B-2*r+6
  · have := Rat.intCast_le_intCast.mpr h
    rw [Int.max_eq_right h];simp only [Rat.max_def];grind
  have hh : B-2*r+6≤0 := by omega
  have := Rat.intCast_le_intCast.mpr hh
  rw [Int.max_eq_left hh];simp only [Rat.max_def];grind

theorem integral (r : Int) (u : Harbor.Seq) (i k : Nat) :
    ∃ j : Int, charge (fee r u) i k=(j:Rat) := by
  induction k generalizing i with
  | zero => exact ⟨0,by rw [charge];grind⟩
  | succ k ih =>
    obtain ⟨j,v⟩:=ih (i+3)
    refine ⟨cost 9 r (u (i+1)) (u (i+2)) (u (i+3))+j,?_⟩
    rw [charge,v];unfold fee;grind

theorem netBill (s : Word 9 r a u) (i k : Nat) :
    ((indexGap r a u i k:Rat)-32) =
      6*(Beam.pledge r (a i)+charge (fee r u) i k+Beam.pledge r (a (i+3*k+1))) ∧
    ∃ j : Int, indexGap r a u i k=32+3*j := by
  have e : ((indexGap r a u i k:Rat)-32) =
      6*(Beam.pledge r (a i)+charge (fee r u) i k+Beam.pledge r (a (i+3*k+1))) := by
    have := telescope s i k
    unfold delta at this
    have := exactSlack r (a (i+1)) (a i)
    have := exactSlack r (a (i+3*k)) (a (i+3*k+1))
    unfold indexGap net;grind
  refine ⟨e,?_⟩
  obtain ⟨c,b⟩:=integral r u i k
  have c1 (B : Int) : ∃ m : Int, 2*Beam.pledge r B=(m:Rat) := by
    unfold Beam.pledge;simp only [Rat.max_def]
    split
    · exact ⟨2*r-6-B,by grind⟩
    exact ⟨0,by grind⟩
  obtain ⟨f,g⟩:=c1 (a i)
  obtain ⟨h,l⟩:=c1 (a (i+3*k+1))
  exact ⟨f+2*c+h,Rat.intCast_inj.mp (by grind)⟩

theorem byNet (s : Word 9 r a u) (f : 30≤indexGap r a u i k) :
    0≤Beam.fundIn r a i+charge (fee r u) i k+Beam.fundOut r a (i+3*k) := by
  obtain ⟨e,z,b⟩:=netBill s i k
  have := Rat.intCast_le_intCast.mpr (show 32≤indexGap r a u i k by omega)
  have := (Beam.money s.hr (a (i+1)) (a i)).1
  have := (Beam.money s.hr (a (i+3*k)) (a (i+3*k+1))).1
  unfold Beam.fundIn Beam.fundOut;grind

theorem under (s : Word 9 r a u) (b : chooseMark r a i)
    (v : segment (chooseMark r a) i k) (f : indexGap r a u i k≤29) :
    net u i k≤7 := by
  have := reached v b
  have :=s.hr
  unfold indexGap slack at f
  unfold chooseMark sector at *
  by_cases j : 8≤net u i k
  · have := Int.mul_le_mul_of_nonneg_left (show 1≤net u i k-7 by omega) (show 0≤2*(3*r-1) by omega)
    omega
  omega
end E612.Hill
