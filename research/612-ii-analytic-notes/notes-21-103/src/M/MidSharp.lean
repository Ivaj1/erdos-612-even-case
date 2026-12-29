import MidTransfer
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}

variable {d h u : Int}

-- The four examples are words [L,x,y,z,R,d,d].
def ck (r d a b c e f : Int) : Bool := Id.run do
  let P := a+b+c-d
  let Q := b+c+e-d
  let W := c+e+f-d
  let K := (c-1)/Q+1
  return decide (1≤c ∧ c≤2*d ∧ 0<Q ∧ K≤2*r ∧
    c+max 0 (b-(2*r-K)*P)+max 0 (e-(2*r-K)*W)≤K*Q)

def word (L x y z R p q w : Int) : Bool := Id.run do
  let d : Int := 1152
  return ck 43 d d d L x y && ck 43 d d L x y z &&
    ck 43 d L x y z R && ck 43 d x y z R d &&
    ck 43 d y z R d d && ck 43 d z R d d L && ck 43 d R d d L x &&
    decide (L+x+y=d+p ∧ x+y+z=d+q ∧ y+z+R=d+w ∧
      x+L+9<14*43 ∧ R+z+9<14*43 ∧
      x+L+max x L<d ∧ R+z+max R z<d ∧ 2*(x+L)<d ∧ 2*(R+z)<d)

theorem contacts :
    word 484 33 636 495 36 1 12 15 = true ∧
    word 1 2 1150 14 1 1 14 13 = true ∧
    word 1 430 731 8 414 10 17 1 = true ∧
    word 517 31 605 527 37 1 11 17 = true := by decide

theorem windows :
    Window 9 43 484 33 636 495 36 1 12 15 ∧
    Window 9 43 1 2 1150 14 1 1 14 13 ∧
    Window 9 43 1 430 731 8 414 10 17 1 ∧
    Window 9 43 517 31 605 527 37 1 11 17 := by
  refine ⟨?_,?_,?_,?_⟩ <;> constructor <;> try unfold mark
  all_goals decide

theorem sharp
    (a : good 9 43 484 33 495 36 1 12 15 d h k (d-u))
    (b : good 9 43 1 2 14 1 1 14 13 d h k (d-u))
    (c : good 9 43 1 430 8 414 10 17 1 d h k u) :
    2758*d≤5554*u ∧
    (2758*d=5554*u → 5554*h=8312*d ∧ 5554*k=7608*d) := by
  unfold good support atPart at *
  omega

theorem allSharp
    (a : ∀ {L x y z R p q w}, Window 9 43 L x y z R p q w → p+q+w≤28 →
          good 9 43 L x z R p q w d h k u ∧ good 9 43 L x z R p q w d h k (d-u)) :
    2758*d≤5554*u ∧
    (2758*d=5554*u → 5554*h=8312*d ∧ 5554*k=7608*d) := by
  exact sharp (a windows.1 (by decide)).2 (a windows.2.1 (by decide)).2
    (a windows.2.2.1 (by decide)).1

theorem obstruction (hd : 0<d) (hu : 2*u=d)
    (b : good 9 43 1 2 14 1 1 14 13 d h k u)
    (c : good 9 43 1 430 8 414 10 17 1 d h k u)
    (e : good 9 43 517 31 527 37 1 11 17 d h k u) : False := by
  unfold good support atPart at *
  omega

theorem noAll (hd : 0<d) (hu : 2*u=d)
    (a : ∀ {L x y z R p q w}, Window 9 43 L x y z R p q w → p+q+w≤29 →
          good 9 43 L x z R p q w d h k u) : False :=
  obstruction hd hu (a windows.2.1 (by decide)) (a windows.2.2.1 (by decide))
    (a windows.2.2.2 (by decide))
end E612.Mid
