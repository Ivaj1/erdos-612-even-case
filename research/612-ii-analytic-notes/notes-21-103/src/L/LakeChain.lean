import LakeStage
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

inductive Descent (r : Int) : Int → Int → Int → Int → Int → Int → Nat → Prop where
| stop {A B : Int} (a : B≤A) : Descent r A B A B 0 0 0
| move {A B X Y C D p q w k N I J : Int} {n : Nat}
    (s : Stage r A B X Y p q w k N) (t : Descent r X Y C D I J n) :
    Descent r A B C D (k+I) (N+J) (n+1)

variable {j i : Nat}

theorem concat (t : Below r A B C D M N h) (s : Below r C D E F I J (h-M)) :
    Below r A B E F (M+I) (N+J) h := by
  induction t with
  | stop a b => simpa using s
  | @move L x y z R p q w C D M N h a b f t ih =>
    rw [Int.add_assoc,Int.add_assoc _ _ J]
    rw [show h-(p+q+w-27+M)=h-(p+q+w-27)-M by omega] at s
    exact .move a b f (ih s)

theorem descent (s : Descent r A B C D k N i) :
    Below r A B C D (-k) N 0 ∧ 0≤k ∧ k≤11*(i:Int) ∧ k+2*(i:Int)≤A-C ∧
    k+(i:Int)≤D-B ∧ A-C+10*k≤10*(D-B) := by
  induction s with
  | stop a => exact ⟨by simpa using Below.stop a (show (0:Int)≤0 by omega),by omega⟩
  | @move A B X Y C D p q w k N I J i s t ih =>
    have b := s.debit;have := first s;have := order s
    have d := concat (paid s) (relax ih.1 (by omega))
    rw [show -k+ -I= -(k+I) by omega] at d
    exact ⟨d,by omega⟩

theorem splitPath (g : Road r upper A B C D M N) :
    ∃ X Y h k u v i, Below r A B X Y h u h ∧ Descent r X Y C D k v i ∧
      M=h-k ∧ N=u+v ∧ (h=0 → X=A ∧ Y=B) := by
  induction g with
  | stop a => exact ⟨_,_,_,_,_,_,_,Below.stop a (show (0:Int)≤0 by omega),.stop a,by omega⟩
  | @move L x y z R p q w C D M N a s t ih =>
    obtain ⟨X,Y,h,k,u,v,i,d,g,m,n,_⟩ := ih
    by_cases o : 0<p+q+w-27+h
    · have f := Below.move a (show 0≤p+q+w-27+h by omega) s (shiftRoad d (show h=p+q+w-27+h-(p+q+w-27) by omega) rfl rfl)
      exact ⟨_,_,_,_,_,_,_,f,g,by omega⟩
    have b : Stage r x L X Y p q w (-(p+q+w-27+h)) (max 0 (27-p-q-w)+u) :=
      ⟨a,⟨y,z,R,s,h,u,d,by omega⟩,by omega⟩
    exact ⟨_,_,_,_,_,_,_,Below.stop a (show (0:Int)≤0 by omega),.move b g,by omega⟩
end E612.Lake
