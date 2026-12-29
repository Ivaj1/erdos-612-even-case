import SlateCross
namespace E612.Slate
open E612.Large E612.Reed
set_option maxHeartbeats 6000000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {x y z b c d t r i f g v : Int} {n k l : Nat}
variable {X Y Z A B C L R : Pt} {xs ys : List Pt}

def solid (x q : Int) : Pt := ⟨x,q,1⟩
theorem full {q : Int} (a : 1≤x) (b : x≤700) (p : x≤q) : Good 12 10 (solid x q) := by
  unfold Good;simp only [solid,Int.one_mul,Int.sub_self,Int.zero_mul];omega
theorem anyRoad (a : node x) (b : node y) : ∃ t, way x y t := by
  unfold node at *
  let X:=solid x (x+355)
  let A:=solid 700 (x+1050)
  let B:=solid 700 (1396-y)
  let Y:=solid (346-y) (701-y)
  have f : Good 12 10 X := full (by omega) (by omega) (by omega)
  have g : Good 12 10 A := full (by omega) (by omega) (by omega)
  have k : Good 12 10 B := full (by omega) (by omega) (by omega)
  have m : Good 12 10 Y := full (by omega) (by omega) (by omega)
  have s : Good 12 10 H := by unfold Good;simp [H]
  have w : Scan 12 10 H X [X,A,B,Y] Y H :=
    ⟨rfl,A,exactEdge f s g (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by simp only [H,X,A,solid];omega),
     rfl,B,exactEdge g f k (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by simp only [X,A,B,solid];omega),
     rfl,Y,exactEdge k g m (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by simp only [A,B,Y,solid];omega),
     rfl,H,exactEdge m k s (by exact of_decide_eq_true rfl) (by exact of_decide_eq_true rfl) (by simp only [H,B,Y,solid];omega),rfl,rfl⟩
  exact ⟨_,_,a,b,X,Y,_,rfl,rfl,⟨f,by simp [X,solid]⟩,⟨m,by simp [Y,solid]⟩,w,rfl,rfl⟩

theorem minInt (P : Int → Prop) (low : ∀ i, P i → b≤i)
    (e : ∃ i, P i) : ∃ i, P i ∧ ∀ j, P j → i≤j := by
  obtain ⟨k,h⟩:=e
  suffices ∀ n : Nat, ∀ k, P k → k≤b+n → ∃ i, P i ∧ ∀ j, P j → i≤j from
    this (k-b).toNat k h (by omega)
  intro n
  induction n with
  | zero => intro k h u; exact ⟨k,h,fun j g=>by have :=low j g;omega⟩
  | succ n ih =>
    intro k h u
    by_cases z : ∃ j, P j ∧ j<k
    · obtain ⟨j,f,m⟩:=z; exact ih j f (by omega)
    · exact ⟨k,h,fun j f => Int.le_of_not_gt (fun c=>z ⟨j,f,c⟩)⟩

theorem dual (p : ¬Counter 12 10) :
    ∃ F : Int → Int, ∀ x y b, way x y b → F x-F y≤b := by
  have a : node 164 := by unfold node;omega
  have f (x : Int) : ∃ i, node x → way x 164 i ∧ ∀ j, way x 164 j → i≤j := by
    by_cases h : node x
    · obtain ⟨b,v⟩:=anyRoad a h
      obtain ⟨i,w⟩:=minInt (fun j=>way x 164 j) (b:=-b)
        (fun j k=>by have :=noLoop p (addWay v k);omega) (anyRoad h a)
      exact ⟨i,fun _=>w⟩
    · exact ⟨0,fun j=>False.elim (h j)⟩
  refine ⟨fun x=>Classical.choose (f x),?_⟩
  intro x y b h
  obtain ⟨n,d⟩:=h
  have m :=(Classical.choose_spec (f x) d.1).2 _
    (addWay ⟨n,d⟩ (Classical.choose_spec (f y) d.2.1).1)
  change Classical.choose (f x)-Classical.choose (f y)≤b
  omega
end E612.Slate
