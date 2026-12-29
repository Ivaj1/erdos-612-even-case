import LinkArc
namespace E612.Link
open Bridge
open Harbor Endpoint
open E612.Cycle
open scoped Classical
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {T r L x y z R p q w : Int} {a u : Harbor.Seq} {M : Nat → Prop} {n : Nat} {g α β : Nat → Rat}




theorem zeroBank (hr : 16≤r) (A B : Int) : 0≤bank r A B/rate r := by
  have rp := rateOK hr
  have nn := Rat.le_of_lt rp
  have s : 0≤stock r A B := by
    have := Rat.intCast_le_intCast.mpr hr
    have := Endpoint.nn (show 0≤((r:Rat)-1)/4 by grind)
      (show 0≤max 0 (budget 9 r A B (gate r A B)) by simp only [Rat.max_def];grind)
    unfold stock provision
    simp only [Rat.max_def];grind
  have := Endpoint.nn nn s
  apply Rat.le_of_mul_le_mul_left _ rp
  rw [cut hr];unfold bank;simp only [Rat.max_def];grind

def OpenCase (r : Int) (a u : Harbor.Seq) (n : Nat) := ∀ i k, k<n →
  ¬chooseMark r a i → chooseMark r a (i+3) →
  segment (chooseMark r a) (i+3) k → ¬chooseMark r a (i+6+3*k) →
  charge (fee r u) (i+3) k<0 →
  (k:Int)*31*(3*r-1)<(15*r+4)*(delta a (i+3)-delta a (i+3+3*k)) →
  0<delta a (i+3)-delta a (i+3+3*k) →
  (k:Int)*31*(3*r-1)<(15*r+4)*(27*r-12) →
  0≤entryBank r a (i+3)+charge (fee r u) (i+3) k+exitBank r a (i+3+3*k)

theorem sufficient (s : Word 9 r a u) (d : Period n a) (v : OpenCase r a u n) :
    Balanced r a u n := by
  refine ⟨loopPaid s d,?_⟩
  intro i k lo l r0 u1 m
  by_cases b : charge (fee r u) (i+3) k<0
  · obtain ⟨t,x,y⟩:=span s r0 u1 b
    exact v i k lo l r0 u1 m b t x y
  have x : 0≤entryBank r a (i+3) := zeroBank s.hr _ _
  have y : 0≤exitBank r a (i+3+3*k) := zeroBank s.hr _ _
  grind

theorem meanOpen (s : Word 9 r a u) (d : Period n a) (c : Period n u) (pos : 0<n)
    (v : OpenCase r a u n) : (n:Rat)*9*r≤sum n (widths a) :=
  meanWord s d c pos (sufficient s d v)

open HalfCore
theorem nineOpen (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (v : OpenCase r a u n) : r*9*n≤HalfCore.total a 0 n := by
  have s := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),by omega,ha,fun _ => hu _,fun i => by have := tr i;omega,s.pair⟩
  exact nine hr pos pa pu ha hu tr cc (sufficient a0 pa v)
end E612.Link
