import HillBlock
namespace E612.Hill
open Endpoint Bridge 
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}


open Link Harbor
variable {a u : Harbor.Seq} {i k n : Nat}

theorem lower (s : Word 9 r a u) (cap : r≤25) (b : chooseMark r a i)
    (v : segment (chooseMark r a) i k) (l : loss u i k=0)
    (c : charge (fee r u) i k<0) :
    0≤Beam.fundIn r a i+charge (fee r u) i k+Beam.fundOut r a (i+3*k) := by
  obtain ⟨j,t,p,q,y,h,g,f⟩:=weigh s v l c
  have m := reached v b
  have e : sector r (a (i+3*k)) (a (i+3*k+1)) := by unfold chooseMark sector at m;unfold sector;omega
  obtain ⟨v1,v2,v3⟩:= margin s.hr cap (s.ha i) p b h
  obtain ⟨w1,w2,w3⟩:= margin s.hr cap (s.ha (i+3*k+1)) q e g
  have u1 := telescope s i k
  rw [l] at u1
  have z1 : 0≤score r (a (i+1)) (a i) j+score r (a (i+3*k)) (a (i+3*k+1)) t+
      2*(3*(r:Rat)-1)*((earn u i k:Rat)-j-t) := by
    have z := Rat.intCast_le_intCast.mpr s.hr
    have := nn (show 0≤2*(3*(r:Rat)-1) by grind)
      (Rat.intCast_le_intCast.mpr (show 0≤earn u i k-j-t by omega))
    rcases f with h1|h1|h1
    · have := nn (show 0≤2*(3*(r:Rat)-1) by grind)
        (Rat.intCast_le_intCast.mpr (show 0≤earn u i k-j-t-1 by omega))
      grind
    · by_cases q1 : j≤1
      · have := v2 (Or.inl q1);grind
      have := w2 (Or.inl (by omega));grind
    have := v3 h1.1;have := w3 h1.2;grind
  unfold score at z1;unfold delta at u1
  unfold Beam.fundIn Beam.fundOut
  grind

def quota (r : Int) := max 0 (2*spare r)

theorem cover (s : Word 9 r a u) (b : chooseMark r a i)
    (v : segment (chooseMark r a) i k) (h : 25*loss u i k≤quota r) :
    0≤Beam.fundIn r a i+charge (fee r u) i k+Beam.fundOut r a (i+3*k) := by
  unfold quota spare at h
  by_cases hr : 26≤r
  · exact paid s hr v (by unfold spare;omega)
  have z := (nnEL u i k).2
  by_cases c : charge (fee r u) i k<0
  · exact lower s (by omega) b v (by omega) c
  have x : 0≤Beam.fundIn r a i := (Beam.money s.hr _ _).2.2
  have y : 0≤Beam.fundOut r a (i+3*k) := (Beam.money s.hr _ _).2.2
  grind
def Bounded (r : Int) (a u : Harbor.Seq) (n : Nat) := ∀ i k, k<n →
  ¬chooseMark r a i → chooseMark r a (i+3) →
  segment (chooseMark r a) (i+3) k → ¬chooseMark r a (i+6+3*k) →
  charge (fee r u) (i+3) k<0 → 25*loss u (i+3) k≤quota r

theorem fullTest (s : Word 9 r a u) (hr : 16≤r) (h : Bounded r a u n) :
    Beam.OpenTest r a u n := by
  intro i k b f g v e j _ _ _
  exact cover s g v (h i k b f g v e j)

theorem allMean (s : Word 9 r a u) (hr : 16≤r) (d : Cycle.Period n a) (c : Cycle.Period n u)
   (pos : 0<n) (v : Bounded r a u n) : (n:Rat)*9*r≤Cycle.sum n (widths a) :=
  Beam.mean s d c pos (fullTest s hr v)

open HalfCore

theorem allNine (hr : 16≤r) (pos : 0<n) (pa : per n a) (pu : per n u)
    (ha : ∀ i, 1≤a i) (hu : ∀ i, 0<u i)
    (tr : ∀ i, a i+a (i+1)+a (i+2)=9*(3*r-1)+u (i+1))
    (cc : Checks r a u) (v : Bounded r a u n) : r*9*n≤HalfCore.total a 0 n := by
  have s := fromChecks (r:=r) (by omega) pos pa pu hu tr cc
  have a0 : Harbor.Word 9 r a u :=
    ⟨Or.inr (Or.inr rfl),by omega,ha,fun _ => hu _,fun i => by have := tr i;omega,s.pair⟩
  exact Beam.nine (by omega) pos pa pu ha hu tr cc (fullTest a0 hr v)

end E612.Hill
