import LakeArch
namespace E612.Lake
open Hill Bank Bridge
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}

theorem coarse (s : Step r L x y z R p q w) :
    0≤13*(q-p)+19*(q-w)+37*(p+q+w-27) := by
  have l := (low s).1;have h :=s.hp;have i :=s.hw
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ 14≤q by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|a
  · have := (low s).2.1 rfl;omega
  · have := (low s).2.2.1 rfl;omega
  · have := (low s).2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.2.2.2 rfl;omega
  omega

theorem choices (s : Step r L x y z R p q w) (g : 27≤p+q+w)
    (f : 13*(q-p)+37*(p+q+w-27)<2*(q-w)) :
    (p=15 ∧ q=12 ∧ w=1) ∨ (p=14 ∧ q=12 ∧ w=2) ∨
    (p=17 ∧ q=11 ∧ w=1) ∨ (p=16 ∧ q=11 ∧ w=2) := by
  have l := (low s).1;have h :=s.hp;have i :=s.hw
  rcases (show q=7 ∨ q=8 ∨ q=9 ∨ q=10 ∨ q=11 ∨ q=12 ∨ q=13 ∨ 14≤q by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl|rfl|a
  · have := (low s).2.1 rfl;omega
  · have := (low s).2.2.1 rfl;omega
  · have := (low s).2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.1 rfl;omega
  · have := (low s).2.2.2.2.2.1 rfl;rcases (show w=1 ∨ w=2 ∨ 3≤w by omega) with z|z|z <;> omega
  · have := (low s).2.2.2.2.2.2.1 rfl;rcases (show w=1 ∨ w=2 ∨ 3≤w by omega) with z|z|z <;> omega
  · have := (low s).2.2.2.2.2.2.2 rfl;omega
  omega

theorem exceptions (s : Step r L x y z R p q w) (g : 27≤p+q+w) :
    2*(q-w)≤13*(q-p)+37*(p+q+w-27) ∨
    (q-w≤13*(q-p)+37*(p+q+w-27) ∧ 21*r≤2*R) ∨
    (-2*(q-w)≤5*(13*(q-p)+37*(p+q+w-27)) ∧ 45*r≤4*R) := by
  have := s.hr;have :=s.right
  by_cases f : 2*(q-w)≤13*(q-p)+37*(p+q+w-27)
  · exact Or.inl f
  have k := choices s g (by omega)
  rcases k with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  all_goals have := flat s (by omega)
  all_goals omega

theorem medium (s : Step r L x y z R p q w) (g : 4*r<x) (u : p+q+w≤26) :
    0≤13*(q-p)+37*(p+q+w-27) := by
  have a := (lowTotal s (by omega)).1
  have := s.hp;have := s.hw;have := s.hr
  have i :=s.first;have l :=s.last;have t :=s.triple
  have h : (q-p-w)*(x+z)≤(p+w)*((2*q-27)*r+9-q) := by
    have := congrArg (fun n => (p+w)*n) t;grind
  have b : (q-p-w)*x≤p*((2*q-27)*r+9-q) := by
    have := Int.mul_le_mul_of_nonneg_left h (show 0≤p by omega)
    have f : q*x≤p*(x+z+(2*q-27)*r+9-q) := by
      have := congrArg (fun n => p*n) t;grind
    have := Int.mul_le_mul_of_nonneg_left f (show 0≤q-p-w by omega)
    apply Int.le_of_mul_le_mul_left _ (show 0<q by omega)
    grind
  have k : 4*(q-p-w)<p*(2*q-27) := by
    have := Int.mul_lt_mul_of_pos_left g (show 0<q-p-w by omega)
    have := Int.mul_nonneg (show 0≤p by omega) (show 0≤q-9 by omega)
    apply Int.lt_of_mul_lt_mul_right _ (show 0≤r by omega)
    grind
  have cm : q=14 ∨ q=15 ∨ q=16 ∨ q=17 ∨ q=18 ∨ q=19 ∨ q=20 ∨ q=21 ∨ q=22 ∨ q=23 ∨ q=24 := by omega
  rcases cm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | omega | by_cases j : w=1 <;> omega


def income (r x : Int) := -8360*x+8360*max 0 (x-4*r)+440*max 0 (2*x-11*r)
     -220*max 0 (2*x-21*r)-154*max 0 (4*x-45*r)

theorem gradient (hr : 16≤r) (g : R≤x) :
    -8360*(x-R)≤income r x-income r R ∧ income r x-income r R≤880*(x-R) ∧
    (2*x≤11*r → income r x-income r R≤0) ∧
    (x≤4*r → income r x-income r R= -8360*(x-R)) ∧
    (21*r≤2*R → income r x-income r R≤440*(x-R)) ∧
    (45*r≤4*R → income r x-income r R= -176*(x-R)) := by
  let a := max 0 (x-4*r)-max 0 (R-4*r)
  let b := max 0 (2*x-11*r)-max 0 (2*R-11*r)
  let c := max 0 (2*x-21*r)-max 0 (2*R-21*r)
  let d := max 0 (4*x-45*r)-max 0 (4*R-45*r)
  have f : a≤x-R ∧ 0≤a ∧ (x≤4*r → a=0) ∧ (4*r≤R → a=x-R) := by unfold a;omega
  have l : b≤2*a ∧ 0≤b ∧ (2*x≤11*r → b=0) ∧ (11*r≤2*R → b=2*(x-R)) := by
    unfold b a;omega
  have m : c≤b ∧ 0≤c ∧ (21*r≤2*R → c=2*(x-R)) := by unfold c b;omega
  have n : d≤2*c ∧ 0≤d ∧ (45*r≤4*R → d=4*(x-R)) := by unfold d c;omega
  have i : income r x-income r R= -8360*(x-R)+8360*a+440*b-220*c-154*d := by
    unfold income a b c d;grind
  omega

theorem wing (s : Step r L x y z R p q w) :
    income r x-income r R≤440*(13*(z-L)+37*(p+q+w-27)) := by
  have e := coarse s;have :=s.hr;have :=s.right;have :=s.left
  by_cases h : x≤R
  · have := (gradient s.hr h).1;omega
  have v := gradient s.hr (by omega : R≤x)
  by_cases g : 27≤p+q+w
  · rcases exceptions s g with u|u|u <;> omega
  by_cases u : x≤4*r
  · omega
  by_cases l : 2*x≤11*r
  · have := medium s (by omega) (by omega);omega
  have := middleLoss s (by omega) (by omega);omega

theorem wingRoad (t : Road r Bank.upper A B C D M N) :
    income r A-income r C≤440*(13*(D-B)+37*M) := by
  induction t with
  | stop => omega
  | move _ s _ ih => have := wing s.toStep;omega
end E612.Lake
