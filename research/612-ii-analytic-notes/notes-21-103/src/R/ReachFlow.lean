import ReachSum
namespace E612.Reach
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}


def balanced (c d : Rat) := 10*c+4*d≥-3 ∧ 0≤d ∧ d≤1/2 ∧ c≤d ∧ 13*c≤1
theorem domain (s : balanced c d) : Rates c d := by
  unfold balanced at s
  constructor <;> grind

theorem dominates {p' w' : Int} (hp : p≤p') (hw : w≤w') (s : balanced c d)
    (h : rate p q w c d≤cost p q w) : rate p' q w' c d≤cost p' q w' := by
  have hi : 0≤(p':Rat)-p := by have:= Rat.intCast_le_intCast.mpr hp;grind
  have hj : 0≤(w':Rat)-w := by have:= Rat.intCast_le_intCast.mpr hw;grind
  unfold balanced at s
  have := Rat.mul_nonneg hi (show 0≤1-d by grind)
  have := Rat.mul_nonneg hj (show 0≤1+c by grind)
  unfold rate cost at *;grind

structure Red (p q w : Int) : Prop where
  hp : 1≤p
  hw : 1≤w
  side : w≤p
  hq : 14≤q
  hm : p+q+w≤27

def stop (p q w : Int) (c : Rat) :=
    2*((q:Rat)-w)*c=((q:Rat)-p)+2*cost p q w

theorem lowStop (s : Red p q w) (t : stop p q w c) :
    -9/26≤c ∧ (c< -3/10 → q=14 ∧ w=1 ∧ p≤2) := by
  rcases s with ⟨_,_,_,_,_⟩
  have g : (0:Rat)<q-(w:Rat) := by
    have := Rat.intCast_le_intCast.mpr (show 1≤q-w by omega)
    grind
  unfold stop cost at t
  constructor
  · have h := Rat.intCast_le_intCast.mpr (show -9*(q-w)≤13*(q-p+2*(p+q+w-27)) by omega)
    apply Rat.le_of_mul_le_mul_left _ g
    grind
  intro h
  have h0:=Rat.mul_lt_mul_of_pos_left h g
  have z : 5*(q-p+2*(p+q+w-27))< -3*(q-w) := Rat.intCast_lt_intCast.mp (by grind)
  omega

theorem smallStop (s : Red p q w) (t : stop p q w c)
    (pl : ((q:Rat)-p-w)*A≤p*(2*(q:Rat)-27)+22/500) (ord : 0≤B ∧ B≤A)
    (bad : c< -3/10) :
    5*A<1 ∧ 14*A<3*(A+B+1) ∧ 14*B<3*(A+B+1) := by
  obtain ⟨rfl,rfl,h⟩:=(lowStop s t).2 bad
  have :=s.hp
  rcases (show p=1 ∨ p=2 by omega) with rfl|rfl <;> grind

theorem stopEdge (s : Red p q w) (t : stop p q w c)
    (pos : 0≤d) (tiny : c< -3/10 → rate 3 14 3 c d≤cost 3 14 3) :
    -3≤10*c+4*d := by
  have h:=(lowStop s t).1
  by_cases h0 : c< -3/10
  · have h1 := tiny h0;unfold rate cost at h1;grind
  grind

theorem scaleLine (s : Red p q w) (t : stop p q w h) (less : c≤h) :
    rate p q w c (1/2)≤cost p q w := by
  rcases s with ⟨_,_,_,_,_⟩
  have g : (0:Rat)≤q-(w:Rat) := by
    have := Rat.intCast_le_intCast.mpr (show 0≤q-w by omega)
    grind
  have := Rat.mul_le_mul_of_nonneg_left less g
  unfold stop at t;unfold rate;grind

theorem initial (z : c+d=0) (sd : 0≤d) (ds : d≤1/2) : balanced c d := by
  unfold balanced;grind

theorem angle (s : Red p q w) (eq : rate p q w c d=cost p q w)
    (hd : 0≤d) (bad : 10*c+4*d < -3) :
    2*p≤5*(q-p) ∧ (w<p → 5*w≤2*(q-w)) := by
  rcases s with ⟨_,_,_,_,_⟩
  have g : (0:Rat)<q-(w:Rat) := by
    have := Rat.intCast_le_intCast.mpr (show 1≤q-w by omega)
    grind
  have g' : (0:Rat)≤q-(p:Rat) := by
    have := Rat.intCast_le_intCast.mpr (show 0≤q-p by omega)
    grind
  have := Rat.mul_lt_mul_of_pos_left (show c< -3/10 by grind) g
  have := Rat.mul_nonneg hd g'
  unfold rate cost at eq
  have t : 10*(p+q+w-27)< -3*(q-w) := Rat.intCast_lt_intCast.mp (by grind)
  omega

end E612.Reach
