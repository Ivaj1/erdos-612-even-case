import BasinTransit
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



theorem width (s : Step r L x y z R p q w) (g : p+q+w≤26) (f : 2≤w) :
    4*x≤27*r := by
  by_cases h : 27*r<4*x
  case neg => omega
  exfalso
  have a := (lowTotal s (by omega)).1
  have := s.hp;have := s.hw;have := s.hr
  have i :=s.first;have l :=s.last;have t :=s.triple
  have raw : (q-p-w)*(x+z)≤(p+w)*((2*q-27)*r+9-q) := by
    have := congrArg (fun n => (p+w)*n) t;grind
  have b : (q-p-w)*x≤p*((2*q-27)*r+9-q) := by
    have := Int.mul_le_mul_of_nonneg_left raw (show 0≤p by omega)
    have f : q*x≤p*(x+z+(2*q-27)*r+9-q) := by
      have := congrArg (fun n => p*n) t;grind
    have := Int.mul_le_mul_of_nonneg_left f (show 0≤q-p-w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    grind
  have k : 27*(q-p-w)<4*p*(2*q-27) := by
    have := Int.mul_lt_mul_of_pos_left h (show 0<q-p-w by omega)
    have := Int.mul_nonneg (show 0≤p by omega) (show 0≤q-9 by omega)
    apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
    grind
  have cm : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 := by omega
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | omega | by_cases j : w=1 <;> first | omega | by_cases l : w=2 <;> first | omega | by_cases k3 : w=3 <;> omega

theorem smallPool (hr : 80≤r) (g : 4*r≤x) (i : 2*x≤15*r)
    (j : L≤r ∨ (4*x≤27*r ∧ 5*L≤6*r)) :
    pool r x L≤10010*111*r := by
  have v : 0≤paid r x L := by unfold paid;omega
  unfold pool line13 ceilPrice mask;omega

theorem height (hr : 80≤r) (g : 1≤B) (st : sector r A B)
    (t : Below r A B x L h N h) (j : 2*(h-k)≤Reef.tag r A B)
    (a : 50*(k+3)≤11*r) (s : Window r L x y z R p q w) (d : p+q+w≤26) :
    6*r<5*L ∧ 2≤w ∧ 4*x≤27*r := by
  have hd :=(size s.toStep d).2.2.1
  have e : ¬(L≤r ∨ (4*x≤27*r ∧ 5*L≤6*r)) := by
    intro f
    by_cases v : 4*r≤x
    · have l:=side hr g st t j a (by omega)
      have :=smallPool hr v hd f;omega
    have :=lowSide hr g st t j a (by omega);omega
  have b : 2≤w := by
    have :=s.hw
    by_cases f : w=1
    · subst w
      have :=(Shore.capExact s (by omega)).1
      have :=(Shore.bounds s.hz s.hw).2.2
      have :=lowTotal s.toStep (by omega)
      have :=s.left;omega
    omega
  have :=width s.toStep d b;omega

def origin (r X Y C D k : Int) : Prop :=
    (X=C ∧ Y=D ∧ k=0) ∨ ∃ L z R p q w, Window r Y X L z R p q w ∧ p+q+w≤26

theorem lastPeak {i : Nat} (t : Below r A B X Y h N h) (f : Descent r X Y C D k I i) :
    ∃ U V M J j, Below r A B U V h M h ∧ Descent r U V C D k J j ∧ origin r U V C D k := by
  induction f generalizing N with
  | stop a => exact ⟨_,_,_,_,_,t,.stop a,.inl ⟨rfl,rfl,rfl⟩⟩
  | @move A' B' X Y C D p q w v N' K J i s u ih =>
    have d:=s.debit
    by_cases k : v=0
    · subst v
      have g:=concat t (shiftRoad (Lake.paid s) (show (0:Int)=h-h by omega) rfl rfl)
      rw [show h+ -(0:Int)=h by omega] at g
      rw [Int.zero_add]
      exact ih g
    refine ⟨_,_,_,_,_,t,.move s u,.inr ?_⟩
    have :=first s
    obtain ⟨y,z,R,u0,_⟩:=s.step
    exact ⟨y,z,R,p,q,w,u0,by omega⟩
end E612.Basin
