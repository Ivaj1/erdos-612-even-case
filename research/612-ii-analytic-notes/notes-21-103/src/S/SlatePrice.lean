import SlateMirror
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

def layer (x : Int) := 5*(x-173)
def twin (c x : Int) := (layer x+c)/14+(layer x+13-c)/14
def shiftTwo (x : Int) :=
  if x=162 ∨ x=168 then (1:Int) else if x=164 ∨ x=170 then -1 else 0
def supply (i x : Int) := if i=2 then twin 3 x+shiftTwo x else twin i x
def phaseOf (t : Int) := if t=0 ∨ t=1 then (2:Int) else if t=2 ∨ t=5 then 3 else 4

theorem slot (h : 0≤t) (l : t≤5) : 2≤phaseOf t ∧ phaseOf t≤4 := by
  unfold phaseOf;split
  · omega
  · split <;> omega

theorem formula (h : 0≤t) (l : t≤5) (m : node x) :
    supply (phaseOf t) x=price t x-price t (reflect x)-toll x := by
  have a : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 := by omega
  have e : x=160 ∨ x=161 ∨ x=162 ∨ x=163 ∨ x=164 ∨ x=165 ∨ x=166 ∨ x=167 ∨ x=168 ∨ x=169 ∨ x=170 ∨ x=171 ∨ x=172 ∨ x=173 := by unfold node at m;omega
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem select (a : 2≤i) (d : i≤4) : ∃ t, 0≤t ∧ t≤5 ∧ phaseOf t=i := by
  have : i=2 ∨ i=3 ∨ i=4 := by omega
  rcases this with rfl|rfl|rfl
  · exact ⟨0,by decide⟩
  · exact ⟨2,by decide⟩
  · exact ⟨3,by decide⟩

theorem balance (a : 2≤i) (d : i≤4) (m : node x) :
    supply i x+supply i (reflect x)+2*toll x=0 := by
  obtain ⟨t,h,l,rfl⟩:=select a d
  obtain ⟨j,s,f⟩:=reflected m
  rw [formula h l m,formula h l j,s,f];omega

theorem symmetric (p : ¬Counter 12 10) :
    ∃ i : Int, 2≤i ∧ i≤4 ∧ ∀ x z b n, hand x z b n → supply i x+supply i z≤2*b := by
  obtain ⟨t,h,l,q⟩:=six p
  refine ⟨phaseOf t,(slot h l).1,(slot h l).2,?_⟩
  intro x z b n m
  have :=q _ _ _ (asWay m);have :=q _ _ _ (asWay (revHand m))
  rw [formula h l m.1,formula h l m.2.1];omega
end E612.Slate
