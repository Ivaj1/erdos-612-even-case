import BeamShare
namespace E612.Beam
open Endpoint Harbor Bridge
set_option maxHeartbeats 11500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int}
variable {v C : Int}

open E612.Cycle
variable {a u : Harbor.Seq} {n i : Nat} {g : Nat → Rat}

def α (r : Int) (a u : Harbor.Seq) (i : Nat) :=
  ticket r (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4)) (u (i+1)) (u (i+2)) (u (i+3))
def β (r : Int) (a u : Harbor.Seq) (i : Nat) :=
  ticket r (a (i+3)) (a (i+2)) (a (i+1)) (a i) (u (i+3)) (u (i+2)) (u (i+1))

theorem obtainIn (s : Word 9 r a u) (l : ¬chooseMark r a i) (f : chooseMark r a (i+3)) :
    Arrival r (a i) (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4))
      (u (i+1)) (u (i+2)) (u (i+3)) := by
  have t := s.triple i
  have b := s.triple (i+1)
  have c := s.triple (i+2)
  have j := Harbor.pair s i
  have k := Harbor.pair s (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c k
  exact ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu i,s.hu (i+1),s.hu (i+2),
    by omega,by omega,by omega,j,by grind,f,l⟩

theorem obtainOut (s : Word 9 r a u) (l : chooseMark r a i) (f : ¬chooseMark r a (i+3)) :
    Arrival r (a (i+4)) (a (i+3)) (a (i+2)) (a (i+1)) (a i)
      (u (i+3)) (u (i+2)) (u (i+1)) := by
  have t := s.triple i
  have b := s.triple (i+1)
  have c := s.triple (i+2)
  have j := Harbor.pair s i
  have k := Harbor.pair s (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c k
  unfold chooseMark sector at l f
  simp only [Nat.add_assoc,Nat.reduceAdd] at f
  exact ⟨s.hr,s.ha _,s.ha _,s.ha _,s.ha _,s.ha _,s.hu (i+2),s.hu (i+1),s.hu i,
    by omega,by omega,by omega,by grind,by grind,by unfold sector;omega,by unfold sector;omega⟩

theorem combine (s : Word 9 r a u) (d : Period n a) :
    Split (chooseMark r a) (α r a u) (β r a u) := by
  intro i
  refine ⟨cap _ _,cap _ _,?_⟩
  intro l f
  have h := (choice s d).1
  have e := obtainIn (i:=i+2) s (h _ l).1 f
  have b := obtainOut (i:=i+1) s l (fun t => (h (i+4) t).1 f)
  exact split e b

end E612.Beam
