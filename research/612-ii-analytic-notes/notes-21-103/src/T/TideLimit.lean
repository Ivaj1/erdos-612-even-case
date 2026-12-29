import TideSeven
namespace E612.Tide
set_option maxHeartbeats 48000000
set_option maxRecDepth 9000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B i j c m : Int}

theorem clip (hr : 16≤r) (hl : 13*r-28≤A) (hu : A≤13*r-15)
    (hb : r/3≤B) (hb' : B≤r/3+1) (hs : 13*r-27+r/3≤A+B) :
    tent r A B=reserve r A B := by
  have e : curve r A=4887*r := by unfold curve;grind
  have u : curve r B≤2544*B := by unfold curve;omega
  have j : wall r B≤130*B := by unfold wall;omega
  have v : 2732*r-27000≤shade r A B := by unfold shade T;omega
  have t : 3*max 0 (H r A B)≤5*r+269 := by unfold H;omega
  have := Int.mul_le_mul_of_nonneg_left v (show 0≤3*r-1 by omega)
  have := Int.mul_le_mul_of_nonneg_left t (show 0≤r-1 by omega)
  have := Int.mul_nonneg (show 0≤r-16 by omega) (show 0≤r-16 by omega)
  rw [tent,ite_eq_left (show B≤A by omega)]
  unfold wedge;apply Int.min_eq_right
  unfold face reserve;grind

def extra (r : Int) :=
   tent r (13*r-28) (r/3+1)-tent r (13*r-15) (r/3)-18000*cost r 13 14 1

theorem failure (hr : 16≤r) :
    Harbor.mark 9 r (sevenA r) 0 ∧ Harbor.mark 9 r (sevenA r) 3 ∧
    sevenU r 1=13 ∧ sevenU r 2=14 ∧ sevenU r 3=1 ∧
    extra r=450*(80*r+80+(r-1)*min 0 (5*r-37-10*(r/3))) ∧
    0<extra r ∧ (22≤r → extra r=18000*(2*r+2)) := by
  have v : extra r=450*(80*r+80+(r-1)*min 0 (5*r-37-10*(r/3))) := by
    unfold extra
    rw [clip hr (by omega) (by omega) (by omega) (by omega) (by omega),
        clip hr (by omega) (by omega) (by omega) (by omega) (by omega)]
    have j : max 0 (H r (13*r-28) (r/3+1))-max 0 (H r (13*r-15) (r/3))=
       120+min 0 (5*r-37-10*(r/3)) := by unfold H;omega
    have := congrArg (fun a => (r-1)*a) j
    unfold cost reserve;grind
  refine ⟨?_,?_,rfl,rfl,rfl,v,?_,?_⟩
  · change 2*((13*r-15)+r/3)<27*r-9;omega
  · change 2*((13*r-28)+(r/3+1))<27*r-9;omega
  · have := Int.mul_le_mul_of_nonneg_left (show -7≤min 0 (5*r-37-10*(r/3)) by omega) (show 0≤r-1 by omega)
    grind
  intro b;rw [v,Int.min_eq_left (by omega)];grind

end E612.Tide
