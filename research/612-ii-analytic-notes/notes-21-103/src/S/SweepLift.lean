import SweepFilter
import SweepMinor
namespace E612.Corridor
open Contacts Ledger Spine Seams Spacing
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {r : Int} {a u : Ledger.Seq} {i k : Nat}

def tag (u : Ledger.Seq) (i : Nat) : Tile := ⟨u (i+1),u (i+2),u (i+3)⟩
def block (u : Ledger.Seq) (i : Nat) : Nat → List Tile
  | 0 => []
  | k+1 => tag u i::block u (i+3) k

def eligible (r : Int) (a u : Ledger.Seq) (i : Nat) :=
  u (i+1)+u (i+2)+u (i+3)≤27 ∨
  (u (i+1)+u (i+2)+u (i+3)≤28 ∧ Sweep.zone r (a (i+1)) (a i)=1)

theorem monotone (s : Word r a u) (f : mark r a i) (g : mark r a (i+3))
    (c : eligible r a u i) :
    (tag u i).mon ∧ (tag u i).start r 9 (a (i+1)) (a i) ∧
    (tag u i).stop r 9 (a (i+4)) (a (i+3)) := by
  have t := cut s f g
  have a0 := t.left;have a1 := t.right
  have p := t.hp;have w := t.hw
  have m : u (i+1)≤u (i+2) ∧ u (i+3)≤u (i+2) := by
    rcases c with c|⟨c,b⟩
    · have := (minimum_cap t).1 c;omega
    have e := Sweep.signs t c
    unfold Sweep.zone at b
    split at b <;> try split at b <;> omega
    all_goals omega
  obtain ⟨j,cx,v⟩ := s.contacts i
  obtain ⟨l,cz,h⟩ := s.contacts (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at cz h
  have b := t.triple
  exact ⟨by unfold Tile.mon Tile.dx Tile.dz tag;simp;omega,
    forced (q:=u (i+2)) (y:=a (i+2)) (r:=r) (C:=offset r 9 (u (i+2))) cx cz p w m.1 m.2 a0 a1 (by unfold offset;grind) v h⟩

theorem physical (s : Word r a u) (b : chain r a i k)
    (c : ∀ j, j<k → eligible r a u (i+3*j)) :
    Walk r 9 (a (i+1)) (a i) (block u i k) ∧
    a (i+1)-dx (block u i k)=a (i+3*k+1) ∧
    a i+dz (block u i k)=a (i+3*k) ∧ fee 9 (block u i k)=rent u i (3*k) := by
  induction k generalizing i with
  | zero => simp [block,Walk,dx,dz,fee,rent,HalfCore.total]
  | succ k ih =>
    obtain ⟨f,g,d⟩ := peel b
    have s0 := cut s f g
    have a1 : a (i+1)-(tag u i).dx=a (i+3+1) := by
      rw [show i+3+1=i+4 by omega];have := s0.right;unfold Tile.dx tag;simp;omega
    have a2 : a i+(tag u i).dz=a (i+3) := by
      have := s0.left;unfold Tile.dz tag;simp;omega
    have y := monotone s f g (c 0 (by omega))
    have next := ih d (fun j e => by
      rw [show i+3+3*j=i+3*(j+1) by omega];exact c (j+1) (by omega))
    rw [block,show 3*(k+1)=3+3*k by omega,splice,three,←Nat.add_assoc]
    refine ⟨?_,?_,?_,?_⟩
    · rw [Walk,a1,a2]
      exact ⟨y.1,y.2.1,y.2.2,next.1⟩
    · simp only [dx,List.map_cons,List.sum_cons] at *;omega
    · simp only [dz,List.map_cons,List.sum_cons] at *;omega
    simp only [fee,List.map_cons,List.sum_cons,Tile.fee,tag] at *
    omega

end E612.Corridor
