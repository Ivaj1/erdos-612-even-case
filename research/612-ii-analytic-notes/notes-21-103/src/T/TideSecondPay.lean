import TideSecond
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



theorem twoCoordinates {f g : Int → Rat} (ha : 4≤a)
    (ok : pays (190*a+4) (fun x L => f x-g L)) :
    ((96*a-2:Int):Rat)≤
    f (656*a)-f (420*a)+(f (903*a)-f (690*a))+(f (1012*a)-f (970*a+14))+
    (g (420*a)-g (95*a+6)) := by
  have t1:=pairedSum (f:=f) (g0:=g) ok (by decide : (9:Int)+1≤11) (arc1 ha) (by omega)
  rw [show 1012*a-(3*a-1)*(15-1)=970*a+14 by omega,
      show 113*a-(3*a-1)*(15-9)=95*a+6 by omega] at t1
  have t2:=pairedSum (f:=f) (g0:=g) ok (by decide : (6:Int)+2≤11) (arc2 ha) (by omega)
  rw [show 485*a-(5*a)*(15-2)=420*a by omega,
      show 158*a-(5*a)*(15-6)=113*a by omega] at t2
  have t3:=pairedSum (f:=f) (g0:=g) ok (by decide : (8:Int)+2≤11) (arc3 ha) (by omega)
  rw [show 903*a-(9*a)*(15-2)=786*a by omega,
      show 221*a-(9*a)*(15-8)=158*a by omega] at t3
  have t4:=pairedSum (f:=f) (g0:=g) ok (by decide : (6:Int)+3≤11) (arc4 ha) (by omega)
  rw [show 557*a-(6*a)*(15-3)=485*a by omega,
      show 275*a-(6*a)*(15-6)=221*a by omega] at t4
  have t5:=pairedSum (f:=f) (g0:=g) ok (by decide : (7:Int)+3≤11) (arc5 ha) (by omega)
  rw [show 786*a-(8*a)*(15-3)=690*a by omega,
      show 339*a-(8*a)*(15-7)=275*a by omega] at t5
  have t6:=pairedSum (f:=f) (g0:=g) ok (by decide : (6:Int)+4≤11) (arc6 ha) (by omega)
  rw [show 656*a-(9*a)*(15-4)=557*a by omega,
      show 420*a-(9*a)*(15-6)=339*a by omega] at t6
  grind

theorem upperLimit2 {P : Int → Int → Rat} (ha : 4≤a) (b : admitted (190*a+4) P) :
    P (1330*a+29) (95*a+6)≤((95*a+1:Int):Rat) := by
  rw [show 190*a+4=2*(95*a+2) by omega] at b
  have t:=bound (95*a+2) (by omega) b
  rw [show 14*(95*a+2)+1=1330*a+29 by omega,show 95*a+2+4=95*a+6 by omega,
      show 95*a+2-1=95*a+1 by omega] at t
  exact t

theorem reversal {f g : Int → Rat} (ha : 4≤a)
    (ok : pays (190*a+4) (fun x L => f x-g L))
    (arr : admitted (190*a+4) (fun x L => f x-g L)) (diag : g (420*a)≤f (420*a)) :
    ((a-3:Int):Rat)≤f (656*a)-f (690*a)+(f (903*a)-f (970*a+14))+
      (f (1012*a)-f (1330*a+29)) := by
  have t:=upperLimit2 ha arr
  have :=twoCoordinates (f:=f) (g:=g) ha ok
  grind

theorem noSeparated {f g : Int → Rat} (ha : 4≤a)
    (ok : pays (190*a+4) (fun x L => f x-g L))
    (diag : g (420*a)≤f (420*a)) (inc : ∀ i j, 1≤i → i≤j → f i≤f j) :
    ¬admitted (190*a+4) (fun x L => f x-g L) := by
  intro b
  have :=reversal (f:=f) (g:=g) ha ok b diag
  have :=inc (656*a) (690*a) (by omega) (by omega)
  have :=inc (903*a) (970*a+14) (by omega) (by omega)
  have :=inc (1012*a) (1330*a+29) (by omega) (by omega)
  have :=Rat.intCast_le_intCast.mpr ha
  grind
end E612.Tide
