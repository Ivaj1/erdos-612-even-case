import TideChain
namespace E612.Tide
open Hill Bank Bridge Lake
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}



def green (r : Int) (P : Int → Int → Rat) := ∀ U V, 1≤V → V≤U → sector r U V → 0≤P U V

def admitted (r : Int) (P : Int → Int → Rat) := ∀ A B X Y h N y z R p q w,
    1≤A → 1≤B → sector r A B → Below r A B X Y h N h → Window r Y X y z R p q w →
    p+q+w≤26 → 2*P X Y≤((2*h-Reef.tag r A B:Int):Rat)

theorem bound {P : Int → Int → Rat} (k : Int) (g : 40≤k) (b : admitted (2*k) P) :
    P (14*k+1) (k+4)≤((k-1:Int):Rat) := by
  have t:=b (26*k-9) (2*k-1) _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
    (by unfold sector;omega) (arrival k g) (available k g) (by decide)
  have :=Rat.intCast_le_intCast.mpr (initial k g)
  grind

theorem upperLimit {P : Int → Int → Rat} (ha : 1≤a) (b : admitted (860*a+2) P) :
    P (6020*a+15) (430*a+5)≤((430*a:Int):Rat) := by
  rw [show 860*a+2=2*(430*a+1) by omega] at b
  have t:=bound (430*a+1) (by omega) b
  rw [show 14*(430*a+1)+1=6020*a+15 by omega,show 430*a+1+4=430*a+5 by omega,
      show 430*a+1-1=430*a by omega] at t
  exact t

theorem composite {f : Int → Rat} (ha : 1≤a)
    (pos : green (860*a+2) (fun x L => f x-f L))
    (ok : pays (860*a+2) (fun x L => f x-f L)) :
    ((435*a-4:Int):Rat)≤f (6020*a+15)-f (430*a+5) := by
  have t1:=stripSum (f:=f) ok (by decide : (6:Int)+2≤11) (ray1 ha) (by omega)
  rw [show 2100*a-(20*a-1)*(15-2)=1840*a+13 by omega,
      show 610*a-(20*a-1)*(15-6)=430*a+9 by omega] at t1
  have t2:=stripSum (f:=f) ok (by decide : (7:Int)+2≤11) (ray2 ha) (by omega)
  rw [show 2945*a-(30*a)*(15-2)=2555*a by omega,
      show 850*a-(30*a)*(15-7)=610*a by omega] at t2
  have t3:=stripSum (f:=f) ok (by decide : (5:Int)+3≤11) (ray3 ha) (by omega)
  rw [show 1840*a-(25*a)*(15-3)=1540*a by omega,
      show 1100*a-(25*a)*(15-5)=850*a by omega] at t3
  have t4:=stripSum (f:=f) ok (by decide : (7:Int)+3≤11) (ray4 ha) (by omega)
  rw [show 3605*a-(55*a)*(15-3)=2945*a by omega,
      show 1540*a-(55*a)*(15-7)=1100*a by omega] at t4
  have t5:=stripSum (f:=f) ok (by decide : (7:Int)+4≤11) (ray5 ha) (by omega)
  rw [show 4405*a-(55*a)*(15-4)=3800*a by omega,
      show 2540*a-(55*a)*(15-7)=2100*a by omega] at t5
  have b0:=pos (430*a+9) (430*a+5) (by omega) (by omega) (by unfold sector;omega)
  have b1:=pos (1840*a+13) (1840*a) (by omega) (by omega) (by unfold sector;omega)
  have b2:=pos (2555*a) (2540*a) (by omega) (by omega) (by unfold sector;omega)
  have b3:=pos (3800*a) (3605*a) (by omega) (by omega) (by unfold sector;omega)
  have b4:=pos (6020*a+15) (4405*a) (by omega) (by omega) (by unfold sector;omega)
  grind

theorem noDifference {f : Int → Rat} (ha : 1≤a)
    (pos : green (860*a+2) (fun x L => f x-f L))
    (ok : pays (860*a+2) (fun x L => f x-f L)) :
    ¬admitted (860*a+2) (fun x L => f x-f L) := by
  intro b
  have :=upperLimit ha b
  have :=composite (f:=f) ha pos ok
  have := Rat.intCast_le_intCast.mpr ha
  grind
end E612.Tide
