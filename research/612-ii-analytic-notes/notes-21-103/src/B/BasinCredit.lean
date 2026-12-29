import BasinTile
namespace E612.Basin
open Hill Bank Bridge Lake
set_option maxHeartbeats 9200000
set_option linter.unusedVariables false
variable {r L x y z R p q w A B C D E F a b c d h k m n s t u v X Y Z U V I J M N : Int}


theorem route (t : Below r A B X Y M N h) :
    (2*A+B-25*h≤2*X+Y ∧ N=0) ∨
    barrier r (2*A+B-25*h)≤25*(pool r X Y-40040*37*(h-M)) := by
  induction t with
  | stop a b => left;omega
  | @move L x y z R p q w C D M N h a b s t ih =>
    by_cases v : p+q+w≤27
    · have l:=contactPrice s a v
      have g:=advance (r:=r) (by omega : 2*x+L-25*h≤2*x+L)
      have :=flow (forget t)
      right;omega
    have d:2*x+L-25*h≤2*R+z-25*(h-(p+q+w-27)) := by
      have :=s.hw;have :=s.left;have :=s.right;omega
    rcases ih with c|c
    · left;omega
    have :=advance (r:=r) d
    right;omega

theorem limit80 (t : Below 80 A B 465 112 h N h) : 2*A+B-25*h≤1616 := by
  by_cases e : 1617≤2*A+B-25*h
  case neg => omega
  have w : tile 80 50 1617>25*pool 80 465 112 := by decide +kernel
  rcases refined t (k:=50) (by unfold threshold;omega) with v|v
  · omega
  have :=jump (r:=80) (k:=50) e;omega

theorem floorPool (hr : 16≤r) :
    40040*(2*x+13*L)-68640*max 0 (x+L-12*r-1)-
      10010*max 0 (15*L-x-5*r-8) ≤ pool r x L := by
  have v : 880*x≤ceilPrice r x+440*87*r := by unfold ceilPrice;omega
  have h : mask r x L≤max 0 (15*L-x-5*r-8) := by unfold mask;omega
  unfold pool line13 paid;omega

theorem start80 (t : Below 80 A B 465 112 h N h) (e : sector 80 A B)
    (b : 1≤B) (j : 2*(h-15)≤Reef.tag 80 A B) :
    17≤h ∧ 2*A+B≤2066 ∧ 1040≤A+B ∧ 2*(A+B)≤2150 ∧ 4*B≤400 := by
  have m:=limit80 t
  have f:=flow (forget t)
  have :=floorPool (x:=A) (L:=B) (by decide : (16:Int)≤80)
  rw [show pool 80 465 112=40040*2215+30030 by decide +kernel] at f
  have :=(roof t).1
  have :=Reef.tagBound (by decide : (16:Int)≤80) e
  have w : 8*(A-B-239*(h-15))≥237*(2122-2*A-2*B) := by
    have p:=Reef.reserveTag (by decide : (16:Int)≤80) j
    have q:=Hill.water (A:=A) (by decide : (16:Int)≤80) b
    apply Rat.intCast_le_intCast.mp
    grind
  unfold sector at e;omega
end E612.Basin
