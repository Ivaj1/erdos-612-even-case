import CoralValue
namespace E612.Coral
open Bridge Bank Hill Reef
set_option maxHeartbeats 8800000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F g k a b c e i j h n u t m X Y Z U V : Int}
variable {P : Int → Int → Rat}

theorem critical (l : 20≤k) (u : 0≤i) (v : 20*i≤k) :
    Window (100*k) (59*k-6+6*i) (534*k-14*i) (2107*k+6+8*i)
      (59*k+6*i) (534*k-14*i-14) 9 15 1 := by
  refine ⟨?_,⟨(534*k-14*i+8)/9,?_⟩,⟨(2107*k+20+8*i)/15,?_⟩,⟨59*k+6*i,?_⟩⟩
  · constructor <;> try unfold sector
    all_goals omega
  · omega
  · unfold HalfCore.Contact;omega
  omega

theorem affine (hr : 16≤r) (g : x≤6*r+6*L-18) (l : 0≤L)
    (lo : 73*r≤4*(2*x+13*L)) (hi : 20*(2*x+13*L)≤371*r) (v : 2000≤r) :
    shell r x L=5187*(12*x+78*L)+1638*(72*r-216)+1300*(99*r-66)+7500*(100*r-20) := by
  rw [face3 l g]
  unfold V3 three two one f3 f2 f1 X3
  omega

theorem hits (l : 20≤k) (u : 0≤i) (v : 20*i≤k) :
    shell (100*k) (534*k-14*i-14) (59*k+6*i)-
    shell (100*k) (534*k-14*i) (59*k-6+6*i)=1556100 := by
  rw [affine (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    affine (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  omega

theorem repeated (l : 20≤k) (a : 1≤n) (v : 20*n≤k) :
    Road (100*k) upper (534*k) (59*k-6) (534*k-14*n) (59*k-6+6*n) (-(2*n)) (2*n) ∧
    shell (100*k) (534*k-14*n) (59*k-6+6*n)-shell (100*k) (534*k) (59*k-6)=1556100*n := by
  have t : strip (100*k) (534*k) (59*k-6) 9 15 1 n := by
    refine ⟨by omega,by omega,?_⟩
    intro i u h
    have :=critical l u (by omega)
    simp +arith only at this ⊢
    exact ⟨by omega,this⟩
  refine ⟨by apply eqRoad (travel t) <;> grind,?_⟩
  rw [affine (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    affine (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
  omega
end E612.Coral
