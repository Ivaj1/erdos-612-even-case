import TidePack
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



theorem pairedSum {f g0 : Int → Rat} (h : pays r (fun x L => f x-g0 L)) (g : p+w≤11)
    (s : strip r x z n p w) (a : 0≤n) :
    (((12-p-w)*n:Int):Rat)≤f x-f (x-n*(15-w)) + (g0 z-g0 (z-n*(15-p))) := by
  suffices t : ∀ j : Nat, j≤n →
      (((12-p-w)*(j:Int):Int):Rat)≤f x-f (x-(j:Int)*(15-w))+(g0 z-g0 (z-(j:Int)*(15-p))) by
    have := t n.toNat (by omega)
    rw [Int.toNat_of_nonneg a] at this
    exact this
  intro j
  induction j with
  | zero =>
    rw [show ((0:Nat):Int)=0 from rfl, Int.zero_mul,Int.zero_mul];grind
  | succ j ih =>
    intro d
    have u:=s j (by omega) (by omega)
    have b:=h _ _ _ _ _ _ _ u.2.2 u.1 u.2.1 g
    have e:=ih (by omega)
    rw [show x-(j.succ:Int)*(15-w)=x-(j:Int)*(15-w)-(15-w) by grind,
        show z-(j.succ:Int)*(15-p)=z-(j:Int)*(15-p)-(15-p) by grind,
        show (12-p-w)*(j.succ:Int)=(12-p-w)*(j:Int)+(12-p-w) by grind]
    grind


theorem arc1 (ha : 4≤a) : strip (190*a+4) (1012*a) (113*a) (3*a-1) 9 1 := by
  intro b g t
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  apply fill <;> first | omega | unfold sector;omega | unfold Shore.fit Shore.cl Shore.H;omega

theorem arc2 (ha : 4≤a) : strip (190*a+4) (485*a) (158*a) (5*a) 6 2 := by
  intro b g t
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  apply fill <;> first | omega | unfold sector;omega | unfold Shore.fit Shore.cl Shore.H;omega

theorem arc3 (ha : 4≤a) : strip (190*a+4) (903*a) (221*a) (9*a) 8 2 := by
  intro b g t
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  apply fill <;> first | omega | unfold sector;omega | unfold Shore.fit Shore.cl Shore.H;omega

theorem arc4 (ha : 4≤a) : strip (190*a+4) (557*a) (275*a) (6*a) 6 3 := by
  intro b g t
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  apply fill <;> first | omega | unfold sector;omega | unfold Shore.fit Shore.cl Shore.H;omega

theorem arc5 (ha : 4≤a) : strip (190*a+4) (786*a) (339*a) (8*a) 7 3 := by
  intro b g t
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  apply fill <;> first | omega | unfold sector;omega | unfold Shore.fit Shore.cl Shore.H;omega

theorem arc6 (ha : 4≤a) : strip (190*a+4) (656*a) (420*a) (9*a) 6 4 := by
  intro b g t
  dsimp only
  refine ⟨by omega,by omega,?_⟩
  apply fill <;> first | omega | unfold sector;omega | unfold Shore.fit Shore.cl Shore.H;omega
end E612.Tide
