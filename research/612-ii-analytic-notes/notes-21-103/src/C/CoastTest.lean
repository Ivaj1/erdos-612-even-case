import CoastTouch
import CoastBreak
namespace E612.Coast
open Mid
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c K : Int} {P : Price}

/-- Exactly the oriented special transition expressed using just x and z. -/
def gate (r x z : Int) : Prop :=
  11≤x ∧ 1≤z ∧ full r x (z+6) ∧ full r (x-10) z ∧
  90*r+36≤7*(x+z) ∧ 11*z≤x+z-5*r-2 ∧ 11*x≤17*(x+z-5*r-2)

theorem character (hr : 16≤r) :
    gate r x z ↔ Jump r (z+6) x (27*r+2-x-z) z (x-10) 17 11 1 := by
  constructor
  · rintro ⟨a,b,d,e,i,j,l⟩
    unfold full at d e
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
      Or.inr (Or.inr ⟨rfl,?_⟩),Or.inr (Or.inr ⟨rfl,?_⟩)⟩,?_,?_⟩
    all_goals try unfold full
    all_goals omega
  intro e
  have := e.hR
  have t := localize e
  exact ⟨by omega,e.hz,e.near,e.far,t.1,t.2.1,t.2.2.1⟩

def narrow (r K : Int) (P : Price) : Prop :=
  ∀ {x z}, gate r x z →
    P (x-10) z-P x (z+6) ≤ 2*K ∧ P (z+6) x-P z (x-10) ≤ 2*K

theorem outside (h : band r k c) (i : 0≤j) (l : j<1190*k) :
    ¬gate r (70106*k-10*j) (7141*k-6*j-6) := by
  unfold gate; unfold band at h;omega

theorem oneDirection (s : narrow r K P) (e : Jump r L x y z R 17 11 1) :
    P R z-P x L≤2*K ∧ P L x-P z R≤2*K := by
  have a := localize e
  have b := e.hR
  rw [a.2.2.2.1,a.2.2.2.2] at e ⊢
  exact s ⟨by omega,e.hz,e.near,e.far,a.1,a.2.1,a.2.2.1⟩

def reduced (r K : Int) (P : Price) : Prop :=
  ∀ {A B C D}, 1≤A → 1≤B → 1≤C → 1≤D → full r A B → full r C D →
    ∃ a b h, 0<h ∧ slopes a b (K*h) ∧ slopes (-a) b (K*h) ∧
      h*(P C D-P A B)≤a*(A+B-(C+D))+b*(A-B-(C-D))

theorem payOther (f : reduced r K P) (s : Jump r L x y z R p q w) (e : 29≤p+q+w)
    (o : ¬tip p q w) : P R z-P x L≤K*(p+q+w-27) := by
  obtain ⟨a,b,h,hh,i,j,t⟩ := f s.hx s.hL s.hR s.hz s.near s.far
  have z0 := supporting (newHull s e o) i j
  have l := s.left;have u := s.right
  rw [show x+L-(R+z)=p-w by omega,show x-L-(R-z)=2*q-p-w by omega] at t
  apply Int.le_of_mul_le_mul_left (a:=h) _ hh
  grind

def heavy (r K : Int) (P : Price) : Prop :=
  ∀ {L x y z R p q w}, Jump r L x y z R p q w → 29≤p+q+w →
    P R z-P x L≤K*(p+q+w-27)

theorem applyGates (f : reduced r K P) (g : narrow r K P) : heavy r K P := by
  intro L x y z R p q w s e
  by_cases h : tip p q w
  · obtain ⟨rfl,b⟩ := h
    rcases b with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · have := (oneDirection g s).1; omega
    have := (oneDirection g (undo s)).2;omega
  exact payOther f s e h

theorem pay (a : small r K P) (b : heavy r K P) (s : Jump r L x y z R p q w) :
    P R z-P x L≤K*(p+q+w-27) := by
  by_cases h : p+q+w≤28
  · exact a s h
  exact b s (by omega)
end E612.Coast
