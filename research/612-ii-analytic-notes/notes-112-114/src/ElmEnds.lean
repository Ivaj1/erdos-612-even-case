import ElmLink
namespace E612.Elm
open E612.Large
set_option maxHeartbeats 8000000
set_option maxRecDepth 7000
set_option linter.unusedVariables false
variable {r t A B x y p q h j i l k m u w v f z e : Int} {X Y Z L R : Pt}

structure Join (r t h A B u w v f : Int) : Prop where
  h0 : bound r t h 1 h
  left : bound r t A u 3
  rear : bound r t B w 3
  big : bound r t (t*(3*r-1)+u-h-A) v (2*r-3)
  wide : bound r t (t*(3*r-1)+w-h-B) f (2*r-3)
  front : bound r t (h+v-u) (v+(h+f-w)-A) 3
  last : bound r t (h+f-w) (f+(h+v-u)-B) 3
  room : h+3≤2*r
  high : 3≤r
  pay : v+f=A+B-t-2*r+2

theorem finish (s : Join r t h A B u w v f) (c : Via r t A B h (r-2)) :
    UnitWord r t := by
  have a:=get s.left;have b:=get s.rear;have y:=get s.big;have Y:=get s.wide
  have z:=get s.front;have Z:=get s.last;have H:=get s.h0
  have :=s.room;have :=s.high
  have a0:=simple z y a (by omega) (by omega) (by simp only [pt];omega)
  have a1:=simple y a H (by omega) (by omega) (by simp only [pt];omega)
  have b0:=simple H b Y (by omega) (by omega) (by simp only [pt];omega)
  have b1:=simple b Y Z (by omega) (by omega) (by simp only [pt];omega)
  have j0:=simple Z z y (by omega) (by omega) (by simp only [pt];omega)
  have j1:=simple Y Z z (by omega) (by omega) (by simp only [pt];omega)
  have g:=c _ _ rfl rfl a.1 b.1 (by have :=a.2;omega) (by have :=b.2;omega)
  have d:=(((Track.one j0).join (.one a0)).join (.one a1)).join g
  have e:=((d.join (.one b0)).join (.one b1)).join (.one j1)
  rw [show 1+1+1+(6*(r-2)+1)+1+1+1=6*r-5 by omega] at e
  apply measure e
  have :=s.pay
  simp only [pt,fee]
  grind

def rightSum (r t A B : Int) := A+B-t-2*r+2
def charge (r t h A B u w : Int) :=
  max ((t*(3*r-1)+u-h-A+2*r-4)/(2*r-3)) (3*(B+u-h)+h-w-2*rightSum r t A B)

def valid (r t h T : Int) : Prop :=
  let A:=T/2
  let B:=T-A
  let u:=(A+2)/3
  let w:=(B+2)/3
  let v:=charge r t h A B u w
  Join r t h A B u w v (rightSum r t A B-v)

theorem ready (g : valid r t h x) (c : Via r t (x/2) (x-x/2) h m) (n : m=r-2) :
    UnitWord r t := by
  rw [n] at c
  unfold valid at g
  exact finish g c
end E612.Elm
