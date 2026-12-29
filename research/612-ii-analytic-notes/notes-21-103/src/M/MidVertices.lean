import MidHeavy
namespace E612.Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B n j k : Int}


def big (L x y z R p q w : Int) : Bool := Id.run do
  let d : Int := 269991
  return ck 10000 d d d L x y && ck 10000 d d L x y z &&
    ck 10000 d L x y z R && ck 10000 d x y z R d &&
    ck 10000 d y z R d d && ck 10000 d z R d d L && ck 10000 d R d d L x &&
    decide (L+x+y=d+p ∧ x+y+z=d+q ∧ y+z+R=d+w ∧ 29≤p+q+w ∧
      x+L+9<140000 ∧ R+z+9<140000 ∧ x+L+max x L<d ∧ R+z+max R z<d)

theorem corners :
    big 974 1000 268018 1000 974 1 27 1 = true ∧
    big 7150 121448 141410 7144 121438 17 11 1 = true ∧
    big 6374 127280 136357 6364 127271 20 10 1 = true ∧
    big 5017 130000 135000 5000 129992 26 9 1 = true ∧
    big 7127 131313 131588 7098 131307 37 8 2 = true ∧
    big 11028 128345 130653 11001 128340 35 8 3 = true := by decide

theorem actual :
    Jump 10000 974 1000 268018 1000 974 1 27 1 ∧
    Jump 10000 7150 121448 141410 7144 121438 17 11 1 ∧
    Jump 10000 6374 127280 136357 6364 127271 20 10 1 ∧
    Jump 10000 5017 130000 135000 5000 129992 26 9 1 ∧
    Jump 10000 7127 131313 131588 7098 131307 37 8 2 ∧
    Jump 10000 11028 128345 130653 11001 128340 35 8 3 := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> constructor <;> try unfold full
  all_goals try constructor <;> try unfold mark
  all_goals decide

def faces (a b K : Int) : Prop :=
  26*b≤K ∧ 8*a+2*b≤K ∧ 19*a-b≤4*K ∧ 25*a-9*b≤9*K ∧
  35*a-23*b≤20*K ∧ 32*a-22*b≤19*K

theorem necessary {a b K : Int}
    (e : ∀ {L x y z R p q w}, Jump 10000 L x y z R p q w → 29≤p+q+w →
      a*(p-w)+b*(2*q-p-w)≤K*(p+q+w-27)) : faces a b K ∧ faces (-a) b K := by
  obtain ⟨s,t,u,v,o,l⟩ := actual
  have := e s (by decide)
  have := e t (by decide)
  have := e u (by decide)
  have := e v (by decide)
  have := e o (by decide)
  have := e l (by decide)
  have := e (undo t) (by decide)
  have := e (undo u) (by decide)
  have := e (undo v) (by decide)
  have := e (undo o) (by decide)
  have := e (undo l) (by decide)
  unfold faces
  simp only [Int.reduceSub,Int.reduceAdd,Int.reduceMul] at *
  omega
end E612.Mid
