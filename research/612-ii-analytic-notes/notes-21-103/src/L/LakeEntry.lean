import LakePlot
import JettyMin
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

theorem firstFee (t : Below r A B C D M N h) :
    toll r A B≤25*h ∨
    (N=0 ∧ 0≤M) ∧ A-B≤C-D+50*M ∧ toll r A B≤toll r C D+25*M := by
  induction t with
  | stop a b => right;omega
  | @move L x y z R p q w C D M N h a b s t ih =>
    by_cases v : p+q+w≤27
    · have := free s.toStep v;left;omega
    have := more s.toStep (by omega)
    have := s.hp;have := s.hw;have := s.left;have := s.right
    have := roof t;omega

theorem noRefund (hr : 26≤r) (g : 1≤B) (t : Below r A B x L M N h)
    (s : Window r L x y z R p q w) (c : R≤z)
    (f : ¬Bank.share (x-L) (z-R) (p+q+w-27) (2*M-Reef.tag r A B)) :
    toll r A B≤25*h ∧ spare r<25*(h-M+max 0 (27-p-q-w)) := by
  have l : toll r A B≤25*h := by
    rcases firstFee t with v|⟨b,e,u⟩
    · exact v
    have := roof t
    by_cases k : p+q+w≤27
    · have := free s.toStep k;omega
    have := s.left;have := s.right;have := s.hp;have := s.hw
    have := fastStart (M:=M) (m:=p+q+w-27) (A:=A) (B:=B) hr (by omega) (by omega) (by omega)
    unfold Bank.share at f;omega
  refine ⟨l,?_⟩
  by_cases d : 25*(h-M+max 0 (27-p-q-w))≤spare r
  · have := coverStart (M:=M-max 0 (27-p-q-w)) hr g (A:=A) (by omega)
    unfold Bank.share at f;omega
  omega

theorem gateBudget {i : Nat} (p0 : Below r A B X Y h M h) (s : Descent r X Y C D k N i) :
    0≤h ∧ 0≤k ∧ X≤A+h ∧
    12*(A+10*B)-pay r A h+pay r C k≤12*(C+10*D) ∧
    12*(A+10*B)-pay r A h≤12*(X+10*Y) ∧
    12*(X+10*Y)+pay r C k≤12*(C+10*D) ∧
    26*k≤11*(X-Y-(C-D)) ∧ Bank.F r C+360*k≤Bank.F r X := by
  have h0 := prepaid p0
  have j := descent s
  have t := forget j.1
  have d := drop j.1
  rw [Int.neg_neg] at d
  have := roof p0;have := propagation t;have := (carry t).1
  omega
end E612.Lake
