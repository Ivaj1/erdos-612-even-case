import CoastSharp
namespace E612.Coast
open Mid
set_option maxHeartbeats 8200000
set_option linter.unusedVariables false
variable {t r L x y z R p q w A B C D n j k c K : Int} 

variable {a b e f d i m j' : Int}

theorem quiet (r d a b x e f i m j' : Int)
    (hx : 1≤x) (ux : x≤2*d)
    (hp : 0<a+b+x-d) (hq : 0<b+x+e-d) (hw : 0<x+e+f-d)
    (h1 : b≤i*(a+b+x-d)) (h2 : x≤m*(b+x+e-d)) (h3 : e≤j'*(x+e+f-d))
    (l : i+m≤2*r) (v : j'+m≤2*r) (lim : m≤2*r) : ck r d a b x e f = true := by
  have eq := Int.emod_add_ediv_mul (x-1) (b+x+e-d)
  have hi := Int.emod_lt_of_pos (x-1) hq
  have lo := Int.emod_nonneg (x-1) (show b+x+e-d≠0 by omega)
  let k := (x-1)/(b+x+e-d)+1
  have u : x≤k*(b+x+e-d) := by unfold k;grind
  have w : k≤m := by
    suffices g : ((x-1)/(b+x+e-d))*(b+x+e-d)<m*(b+x+e-d) by
      have := Int.lt_of_mul_lt_mul_right g (show 0≤b+x+e-d by omega)
      unfold k;omega
    omega
  have r1 := Int.mul_le_mul_of_nonneg_right (show i≤2*r-k by omega) (show 0≤a+b+x-d by omega)
  have r2 := Int.mul_le_mul_of_nonneg_right (show j'≤2*r-k by omega) (show 0≤x+e+f-d by omega)
  change decide (1≤x ∧ x≤2*d ∧ 0<b+x+e-d ∧ k≤2*r ∧
    x+max 0 (b-(2*r-k)*(a+b+x-d))+max 0 (e-(2*r-k)*(x+e+f-d))≤k*(b+x+e-d))=true
  apply decide_eq_true;omega

def seven (r L x y z R : Int) : Prop :=
  let d := 27*r-9
  ck r d d d L x y = true ∧ ck r d d L x y z = true ∧ ck r d L x y z R = true ∧
    ck r d x y z R d = true ∧ ck r d y z R d d = true ∧ ck r d z R d d L = true ∧
    ck r d R d d L x = true

theorem realize (s : Jump r L x y z R p q w) (hm : 1≤m) (hi : m<2*r)
    (h1 : x≤m*p) (h2 : y≤(2*r-m)*q) (h3 : z≤m*w) (hy : y≤2*(27*r-9)) :
    seven r L x y z R := by
  have A := s.near; have B := s.far;unfold full at A B
  have := s.hr; have := s.hL; have := s.hR;have := s.hy;have := s.hx;have := s.hz
  have := s.hp; have := s.hw;have := s.hq
  have a := s.triple;have b := s.left;have c := s.right
  have l : L+x+y-(27*r-9)=p := by omega
  have g : x+y+z-(27*r-9)=q := by omega
  have v : y+z+R-(27*r-9)=w := by omega
  let d := 27*r-9
  refine ⟨quiet r d d d L x y 1 1 m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    quiet r d d L x y z 1 m (2*r-m) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    quiet r d L x y z R m (2*r-m) m ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    quiet r d x y z R d (2*r-m) m 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    quiet r d y z R d d m 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    quiet r d z R d d L 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    quiet r d R d d L x 1 1 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  all_goals try simp only [d,l,g,v,Int.one_mul]
  all_goals omega
end E612.Coast
