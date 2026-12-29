import MidPolar
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}


variable {F P : Price} {g : Charge} {K C D : Int}

def price (F : Price) (A B : Int) := F (6*A-9) (6*B-9)

def budget (r K : Int) (g : Charge) := ∀ {A B p q w : Int},
    legal 9 p q w → support 9 p q w (6*r-8) A B →
    A+B+77<84*r → 2*A+B+81<162*r → A+2*B+81<162*r →
    g A B p q w ≤ K*(p+q+w-27)

def small (r K : Int) (P : Price) : Prop :=
  ∀ {L x y z R p q w}, Jump r L x y z R p q w → p+q+w≤28 →
    P R z-P x L≤K*(p+q+w-27)

theorem through (h : sound F g) (b : budget r K g) : small r K (price F) := by
  intro L x y z R p q w s m
  have f := middle s.toWindow m
  have j := enough s.toWindow m
  have u := s.near;have v := s.far;unfold full at u v
  have t := h (A:=atPart 6 9 3 x R) (B:=atPart 6 9 3 L z) j
  unfold good at f
  have w0 := b j f (by unfold atPart;omega) (by unfold atPart;omega) (by unfold atPart;omega)
  have := s.left;have := s.right
  unfold price
  unfold atPart at *
  grind

def lips (r K : Int) (P : Price) : Prop :=
  ∀ {A B C D}, 1≤A → 1≤B → 1≤C → 1≤D → full r A B → full r C D →
    ∃ a b h, 0<h ∧ faces a b (K*h) ∧ faces (-a) b (K*h) ∧
      h*(P C D-P A B)≤a*(A+B-(C+D))+b*(A-B-(C-D))

theorem largePayment (f : lips r K P) (s : Jump r L x y z R p q w) (e : 29≤p+q+w) :
    P R z-P x L≤K*(p+q+w-27) := by
  obtain ⟨a,b,h,hh,i,j,t⟩ := f s.hx s.hL s.hR s.hz s.near s.far
  have z0 := dual (polytope s e) i j
  have l := s.left;have u := s.right
  rw [show x+L-(R+z)=p-w by omega,show x-L-(R-z)=2*q-p-w by omega] at t
  apply Int.le_of_mul_le_mul_left (a:=h) _ hh
  grind

theorem allSteps (a : small r K P) (b : lips r K P) (s : Jump r L x y z R p q w) :
    P R z-P x L≤K*(p+q+w-27) := by
  by_cases h : p+q+w≤28
  · exact a s h
  exact largePayment b s (by omega)

def corrected (r K : Int) (P : Price) (A B : Int) :=
  (3*r-1)*P A B+K*(A-B)

theorem offset (a : small r K P) (b : lips r K P) (s : Jump r L x y z R p q w) :
    corrected r K P R z-corrected r K P x L≤3*K*(r*(p+q+w-27)+9-q) := by
  have := s.hr
  have := Int.mul_le_mul_of_nonneg_left (allSteps a b s) (show 0≤3*r-1 by omega)
  have := congrArg (fun i => K*i) s.left
  have := congrArg (fun i => K*i) s.right
  unfold corrected
  grind

end E612.Mid
