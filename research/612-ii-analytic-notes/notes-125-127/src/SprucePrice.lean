import SpruceOffset
namespace E612.Spruce
set_option maxHeartbeats 3500000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
variable {A B C D U V F M K T : Rates} {a b c d x y h i j k n r s u v : Nat}
variable {e f g l z t p q w m : Rat}

structure Family where
  mass : Nat → Rates
  fee : Nat → Rates
  wall : Nat → Rates
  theta : Rates
  scale : ∀i,0<theta i

structure State where
  d : Nat
  I : Rat
  height : Nat

variable {P : Family} {S R : State}
def Family.charged (P : Family) (n : Nat) (i : Nat) :=
  offset (P.mass i) (P.fee i) (P.wall i) n
def Family.meter (P : Family) (S : State) : Rates :=
  fun i=>Aline (P.mass i) (P.theta i) S.d
def Family.ledger (P : Family) (n : Nat) (S : State) : Rates :=
  fun i=>Bline (P.fee i) (P.theta i) (P.charged n i) S.I S.d
def Family.price (P : Family) (n : Nat) (S : State) :=
  value (P.meter S) (P.ledger n S) S.height
def Okay (P : Family) (n : Nat) (S : State) :=
  S.d≤n ∧ S.I≤P.wall S.height S.d
def Edge (P : Family) (S R : State) (e : Rat) :=
  ∀i,i≤S.height → i≤R.height →
    P.mass i R.d-P.mass i S.d≤P.theta i*e ∧
    P.fee i S.d-P.fee i R.d+S.I-R.I≤P.theta i*e

theorem top (h : Okay P n S) : P.meter S S.height≤P.ledger n S S.height :=
  touch h.1 (P.scale _) h.2 (by unfold Family.charged;grind)

theorem bound (h : Okay P n S) :
    P.price n S≤z ↔ ∃i,i≤S.height ∧ P.meter S i≤z ∧
      ∀j,j<i → P.charged n j≤P.fee j S.d+S.I+P.theta j*z := by
  rw [Family.price,cut (top h)]
  constructor
  · rintro ⟨i,a,b,c⟩
    refine ⟨_,a,b,?_⟩
    intro j f
    have g:=Rat.mul_le_mul_of_nonneg_right (c j f) (Rat.le_of_lt (P.scale j))
    unfold Family.ledger Bline at g
    rw [Rat.div_mul_cancel (by have :=P.scale j;grind)] at g
    grind
  rintro ⟨i,a,b,c⟩
  exact ⟨_,a,b,fun j f=>entry (P.scale j) (c j f)⟩

theorem ticket (a : ∀i,i≤S.height →
    P.charged n i≤P.fee i S.d+S.I+P.theta i*z) : P.price n S≤z :=
  left (fun i h=>entry (P.scale i) (a i h))

theorem transport (h : Okay P n S) (e1 : Edge P S R e) :
    P.price n R≤P.price n S+e :=
  carry (top h) (fun i s t=>step (P.scale i) (e1 _ s t).1 (e1 _ s t).2)

theorem pay (g : Okay P n R) (a : ∀i,i≤R.height → 0≤P.mass i R.d) :
    0≤P.price n R := by
  apply zero _ _ (top g)
  intro i j
  unfold Family.meter Aline
  apply Rat.le_of_mul_le_mul_right _ (P.scale i)
  rw [Rat.div_mul_cancel (by have :=P.scale i;grind)]
  have :=a i j;grind

theorem route (S : Nat → State) (W : Nat → Rat)
    (h : ∀i,i<k → Okay P n (S i))
    (e1 : ∀i,i<k → Edge P (S i) (S (i+1)) (W (i+1)-W i)) :
    P.price n (S k)≤P.price n (S 0)+W k-W 0 :=
  series (fun i=>P.meter (S i)) (fun i=>P.ledger n (S i))
    (fun i=>(S i).height) W (fun i v=>top (h i v))
    (fun i v j a b=>step (P.scale j) (e1 i v j a b).1 (e1 i v j a b).2)

theorem closed (S : Nat → State) (W : Nat → Rat)
    (h : ∀i,i<k → Okay P n (S i))
    (e1 : ∀i,i<k → Edge P (S i) (S (i+1)) (W (i+1)-W i))
    (e : S k=S 0) : W 0≤W k := by
  have v:=route S W h e1;rw [e] at v;grind

end E612.Spruce
