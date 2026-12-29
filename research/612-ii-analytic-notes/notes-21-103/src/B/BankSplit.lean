import BankPaid
namespace E612.Bank
open Bridge Harbor Link Hill Reef
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B : Int} {i n k : Nat} {a u : Harbor.Seq}

variable {C D M N I J K W : Int}

theorem speed (s : Window r L x y z R p q w) :
    2*(p+q+w-27)≥(R-z)-(x-L)+4 ∧ 26*(p+q+w-27)≥11*((R-z)-(x-L)) := by
  have := low s.toStep;have :=s.left;have :=s.right;have := s.hp;have := s.hw;omega

theorem coast (t : Road r everywhere A B C D M N) : 2*M≥C-D-(A-B) := by
  induction t with
  | stop => omega
  | move _ s t ih => have := speed s;omega

def division (r A B C D M N : Int) := ∃ L x y z R p q w I J K W,
  Road r upper A B x L I J ∧ Window r L x y z R p q w ∧ R<z ∧
  Road r everywhere R z C D K W ∧ M=I+(p+q+w-27)+K ∧ N=J+max 0 (27-p-q-w)+W

theorem splitRoad (t : Road r everywhere A B C D M N) (h : B≤A) :
    Road r upper A B C D M N ∨ division r A B C D M N := by
  induction t with
  | stop => exact Or.inl (.stop h)
  | @move L x y z R p q w C D M N _ s t ih =>
    by_cases c : R<z
    · right
      exact ⟨L,x,y,z,R,p,q,w,0,0,M,N,.stop h,s,c,t,by omega,by omega⟩
    rcases ih (by omega) with a|⟨L',x',y',z',R',p',q',w',I,J,K,W,j,g,f,u,e,v⟩
    · exact Or.inl (.move h s a)
    right
    exact ⟨L',x',y',z',R',p',q',w',p+q+w-27+I,max 0 (27-p-q-w)+J,K,W,
      .move h s j,g,f,u,by omega,by omega⟩

def share (d e m v : Int) : Prop :=
  min d (max (-m) (-2*m-e))≤v

def safe (r A B : Int) : Prop := ∀ L x y z R p q w I J,
  Road r upper A B x L I J → Window r L x y z R p q w → R≤z → 0<x-L+z-R →
  share (x-L) (z-R) (p+q+w-27) (2*I-tag r A B)

theorem single {d e m v : Int} (a : 0≤d) (b : 0≤e) (c : 0<d+e)
    (f : 2*m≥ -(d+e)) (h : share d e m v) : 0≤v+2*m+e := by
  unfold share at h;omega

theorem double {d e m v v' : Int} (a : 0≤d) (b : 0≤e) (f : 2*m≥ -(d+e))
    (h : share d e m v) (h' : share e d m v') : 0≤v+2*m+v' := by
  unfold share at h h';omega

theorem easy (hr : 16≤r) (l : A≤B) : tag r A B≤0 := by
  have v : need r A B≤0 := by
    apply Rat.le_of_mul_le_mul_left _ (positive hr)
    have := form hr A B
    have := (Beam.money hr A B).2.2
    have := Rat.intCast_le_intCast.mpr l
    grind
  have := Rat.floor_monotone (show need r A B≤ -need r A B by grind)
  unfold tag Reef.twice;omega

theorem barrierUp (hr : 16≤r) (t : Road r everywhere A B C D M N) (f : safe r A B) :
    Road r upper A B C D M N ∨ C-D≤2*M-tag r A B := by
  by_cases l : A<B
  · have := coast t;have := easy hr (Int.le_of_lt l);right;omega
  rcases splitRoad t (by omega) with h|⟨L,x,y,z,R,p,q,w,I,J,K,W,u,s,h,v,e,_⟩
  · exact Or.inl h
  have a : L≤x := (ends u).2.1
  have := speed s
  have b := single (by omega : 0≤x-L) (by omega : 0≤z-R) (by omega)
    (by omega : 2*(p+q+w-27) ≥ -(x-L+(z-R))) (f _ _ _ _ _ _ _ _ _ _ u s (by omega) (by omega))
  have := coast v;right;omega
end E612.Bank
