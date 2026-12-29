import ReachFlow
namespace E612.Reach
open Mid
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r L x y z R p q w m : Int} {a b c d A B h k v j : Rat}


theorem exitLeft (s : Red p q w) (old : balanced a b)
    (eq : rate p q w a b=cost p q w) (hd : d≤b) (dn : 0≤d)
    (seam : (p:Rat)*(c-a)=((q:Rat)-p)*(b-d)) :
    -3≤10*c+4*d := by
  have ha := old.1
  by_cases o : 2*p≤5*(q-p)
  · have hf : (0:Rat)≤5*((q:Rat)-p)-2*p := by have:=Rat.intCast_le_intCast.mpr o;grind
    have hp : (0:Rat)<p := by have:=Rat.intCast_le_intCast.mpr s.hp;grind
    have :=Rat.mul_nonneg hf (show 0≤b-d by grind)
    apply Rat.le_of_mul_le_mul_left _ hp
    have := Rat.mul_le_mul_of_nonneg_left ha (Rat.le_of_lt hp)
    grind
  have h0 : 10*(p+q+w-27)≥ -3*(q-w) := by
    rcases s with ⟨_,_,_,_,_⟩;omega
  have q0 : (0:Rat)≤q-(p:Rat) := by
    have m : 0≤q-p := by rcases s with ⟨_,_,_,_,_⟩;omega
    have:= Rat.intCast_le_intCast.mpr m;grind
  have g : (0:Rat)<q-(w:Rat) := by
    have m : 1≤q-w := by rcases s with ⟨_,_,_,_,_⟩;omega
    have:= Rat.intCast_le_intCast.mpr m;grind
  have hv : 0≤d → -3≤10*c+4*d := by
    intro z
    have := Rat.intCast_le_intCast.mpr h0
    have := Rat.mul_nonneg q0 old.2.1
    have hp : (0:Rat)<p := by have:=Rat.intCast_le_intCast.mpr s.hp;grind
    have := Rat.mul_nonneg q0 (show 0≤b-d by grind)
    have t : a≤c := by apply Rat.le_of_mul_le_mul_left _ hp;grind
    unfold rate cost at eq
    have m : -3≤10*a := by apply Rat.le_of_mul_le_mul_left _ g;grind
    grind
  exact hv dn

theorem enterRight (s : Red p q w) (wp : w<p) (old : balanced a b)
    (eq : rate p q w c d=cost p q w) (hd : b≤d)
    (seam : ((q:Rat)-w)*(c-a)=(w:Rat)*(b-d)) :
    -3≤10*c+4*d := by
  by_cases bad : 10*c+4*d< -3
  · have hv:=(angle s eq (by have:=old.2.1;grind) bad).2 wp
    have hf : (0:Rat)≤2*((q:Rat)-w)-5*w := by have:= Rat.intCast_le_intCast.mpr hv;grind
    have g : (0:Rat)<q-(w:Rat) := by
      have m : 1≤q-w := by rcases s with ⟨_,_,_,_,_⟩;omega
      have:= Rat.intCast_le_intCast.mpr m;grind
    have := Rat.mul_nonneg hf (show 0≤d-b by grind)
    apply Rat.le_of_mul_le_mul_left _ g
    have := Rat.mul_le_mul_of_nonneg_left old.1 (Rat.le_of_lt g)
    grind
  grind

theorem edgeFromRight (s : Red p q w) (t : stop p q w h) (less : c≤h)
    (eq : rate p q w c d=cost p q w) : d≤1/2 := by
  have f := scaleLine s t less
  have g : (0:Rat)<q-(p:Rat) := by
    have m : 1≤q-p := by rcases s with ⟨_,_,_,_,_⟩;omega
    have:= Rat.intCast_le_intCast.mpr m;grind
  apply Rat.le_of_mul_le_mul_left _ g
  unfold rate at eq f;grind

theorem interposed (u : balanced a b) (v : balanced h k)
    (a0 : a≤c) (a1 : c≤h) (b0 : b≤d) (b1 : d≤k) (t : c≤d) :
    balanced c d := by
  unfold balanced at *;grind

theorem vertex (al : 0≤a) (be : 0≤b) (pos : 0<a+b)
    (support : a*c+b*d≤a*h+b*k)
    (order : h<c → k≤d) (vert : a=0 → k<d ∨ c≤h) :
    c≤h := by
  by_cases j : h<c
  · have := Rat.mul_nonneg be (show 0≤d-k by have:=order j;grind)
    by_cases l : a=0
    · have z:=Rat.mul_pos (show 0<b by grind) (show 0<d-k by have:=vert l;grind)
      subst a;grind
    have := Rat.mul_pos (show 0<a by grind) (show 0<c-h by grind)
    grind
  grind

theorem localCone (s : Red p q w) (sl : rate p q w c d≤cost p q w)
    (k0 : 0≤k) (u : A=a-k*((q:Rat)-w)) (v : B=b+k*((q:Rat)-p)) :
    c*(a-A)+d*(b-B)≤k*cost p q w := by
  have := Rat.mul_le_mul_of_nonneg_left sl k0
  unfold rate at *;grind
end E612.Reach
