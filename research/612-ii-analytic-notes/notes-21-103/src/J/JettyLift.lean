import JettyPath
namespace E612.Jetty
open Bridge Hill Bank Reef Shore
set_option maxHeartbeats 4500000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D I J M N : Int} {n k i j : Nat} {a b t : Series}

variable {K W : Int}
def division (r A B C D M N : Int) := ∃ L x y z R p q w I J K W,
  Road r upper A B x L I J ∧ q<118 ∧ Window r L x y z R p q w ∧ R<z ∧
  Track r everywhere R z C D K W ∧ M=I+(p+q+w-27)+K ∧ N=J+max 0 (27-p-q-w)+W

theorem splitRoad (t : Track r everywhere A B C D M N) (h : B≤A) :
    Road r upper A B C D M N ∨ division r A B C D M N := by
  induction t with
  | stop => exact Or.inl (.stop h)
  | @move L x y z R p q w C D M N _ l s t ih =>
    by_cases c : R<z
    · right
      exact ⟨L,x,y,z,R,p,q,w,0,0,M,N,.stop h,l,s,c,t,by omega,by omega⟩
    rcases ih (by omega) with a|⟨L',x',y',z',R',p',q',w',I,J,K,W,j,zl,g,f,u,e,v⟩
    · exact Or.inl (.move h s a)
    right
    exact ⟨L',x',y',z',R',p',q',w',p+q+w-27+I,max 0 (27-p-q-w)+J,K,W,
      .move h s j,zl,g,f,u,by omega,by omega⟩

def share (d e m v : Int) : Prop :=
  min d (max (-m) (-2*m-e))≤v

def safe (r A B : Int) : Prop := ∀ L x y z R p q w I J,
  Road r upper A B x L I J → q<118 → Window r L x y z R p q w → R≤z → 0<x-L+z-R →
  share (x-L) (z-R) (p+q+w-27) (2*I-tag r A B)

theorem barrierUp (hr : 16≤r) (t : Track r everywhere A B C D M N) (f : safe r A B) :
    Road r upper A B C D M N ∨ C-D≤2*M-tag r A B := by
  by_cases l : A<B
  · have := coast (road t);have := easy hr (Int.le_of_lt l);right;omega
  rcases splitRoad t (by omega) with h|⟨L,x,y,z,R,p,q,w,I,J,K,W,u,ql,s,h,v,e,_⟩
  · exact Or.inl h
  have a : L≤x := (Bank.ends u).2.1
  have := speed s
  have b := single (by omega : 0≤x-L) (by omega : 0≤z-R) (by omega)
    (by omega : 2*(p+q+w-27) ≥ -(x-L+(z-R))) (f _ _ _ _ _ _ _ _ _ _ u ql s (by omega) (by omega))
  have := coast (road v);right;omega

end E612.Jetty
