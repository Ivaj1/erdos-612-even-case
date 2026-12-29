import HillNet
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Link Harbor
variable {a u : Harbor.Seq} {i k n : Nat}

def Hazard (r : Int) (a u : Harbor.Seq) (n : Nat) := ∃ i k, k<n ∧
  ¬chooseMark r a i ∧ chooseMark r a (i+3) ∧
  segment (chooseMark r a) (i+3) k ∧ ¬chooseMark r a (i+6+3*k) ∧
  charge (fee r u) (i+3) k<0 ∧
  (k:Int)*31*(3*r-1)<(15*r+4)*(delta a (i+3)-delta a (i+3+3*k)) ∧
  0<delta a (i+3)-delta a (i+3+3*k) ∧
  (k:Int)*31*(3*r-1)<(15*r+4)*(27*r-12) ∧
  quota r<25*loss u (i+3) k ∧ net u (i+3) k≤7 ∧ indexGap r a u (i+3) k≤29 ∧
  Beam.fundIn r a (i+3)+charge (fee r u) (i+3) k+Beam.fundOut r a (i+3+3*k)<0

theorem remains (s : Word 9 r a u) (h : ¬Hazard r a u n) : Beam.OpenTest r a u n := by
  intro i k b f g v e j d d1 d2
  by_cases l : 25*loss u (i+3) k≤quota r
  · exact cover s g v l
  by_cases m : 30≤indexGap r a u (i+3) k
  · exact byNet s m
  by_cases x : Beam.fundIn r a (i+3)+charge (fee r u) (i+3) k+Beam.fundOut r a (i+3+3*k)<0
  · exact False.elim (h ⟨i,k,b,f,g,v,e,j,d,d1,d2,by omega,under s g v (by omega),by omega,x⟩)
  grind

open HalfCore

theorem witness (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (bad : HalfCore.total a 0 n<r*9*n) : Hazard r a u n := by
  have s := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),by omega,ha,fun _ => hu _,fun i => by have := tr i;omega,s.pair⟩
  apply Classical.byContradiction
  intro h
  have := Beam.nine hr pos pa pu ha hu tr cc (remains a0 h)
  omega

set_option maxRecDepth 15000
theorem forkGap :
    loss Fork.u 3 49=15 ∧ earn Fork.u 3 49=22 ∧ net Fork.u 3 49=7 ∧
    indexGap 32 Fork.a Fork.u 3 49=44 ∧ quota 32=36 := by decide +kernel

theorem forkBill : ¬Bounded 32 Fork.a Fork.u 157 := by
  intro h
  have e := h 0 49 (by decide) Fork.extra.1 (Fork.marks ⟨0,by decide⟩)
    Fork.path Fork.extra.2.1 (by decide +kernel)
  change 25*loss Fork.u 3 49≤quota 32 at e
  rw [forkGap.1,forkGap.2.2.2.2] at e
  omega

end E612.Hill
