import CantBridge
namespace E612.Cant
open Large Pairing Oblique Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

variable {P : Price} {v M : Int}

structure Fit (r L d p q : Int) : Prop where
  hr : 120≤r
  hL : 1≤L
  hp : 1≤p
  pq : p<q
  low : q≤d+1
  top : d+2*L≤8*r+2
  y : 1≤27*r-9+p-d-2*L
  fitX : L+d≤r*p
  fitZ : q-p+L≤r
  left : q*(L+d+p-1)+p*(27*r-9+p-d-2*L)≤2*r*p*q
  right : 27*r-9+p-d-2*L≤(2*r-(q-p+L))*q

theorem point (pay : viable r P) (h : Fit r L d p q) :
    H P L d≤H P (q-p+L) (d-(2*q-p-1))+2000000*(q-9) := by
  obtain ⟨hr,hL,hp,pq,lo,hi,hy,mX,mZ,le,ri⟩:=h
  let x:=L+d
  let y:=27*r-9+p-d-2*L
  let z:=q-p+L
  let R:=x+1-q
  have hx : 1≤x := by unfold x;omega
  have hz : 1≤z := by unfold z;omega
  have hR : 1≤R := by unfold R x;omega
  have b : num x p+num y q≤2*r :=
    seats hp (by omega) hx hy le
  have c : num z 1+num y q≤2*r := by
    have t:=enough (x:=y) hy (by omega : 1≤q) ri
    have :=enough (j:=z) hz (by decide : (1:Int)≤1) (by omega)
    unfold z at *;omega
  have i:=(ceil_spec hx hp).1;have j:=(ceil_spec hy (show 1≤q by omega)).1
  have k:=(ceil_spec hz (show (1:Int)≤1 by decide)).1
  change 1≤num y q at j
  have l : x+L≤8*r+2 := by unfold x;omega
  have t : z+R≤8*r+2 := by unfold z R x;omega
  have g : Good r 9 (cell x p):=basic hx hp (by omega) (by omega)
  have w : Good r 9 (cell y q):=basic hy (by omega) (by unfold y;omega) (by omega)
  have v : Good r 9 (cell z 1):=basic hz (by decide) (by omega) (by omega)
  have a0:=rimGood hr hL hx (by omega)
  have a1:=rimGood hr hR hz (by omega)
  have u0:=exactEdge g a0 w (by simp only [cell,rim];omega) b (by simp only [cell,rim,x,y];omega)
  have u1:=exactEdge w g v (by simp only [cell];omega) (by simp only [cell];omega)
    (by simp only [cell,x,y,z];omega)
  have u2:=exactEdge v w a1 c (by simp only [cell,rim];omega) (by simp only [cell,rim,y,z,R,x];omega)
  have countX:=enough (x:=x) hx hp mX
  have countZ:=enough (j:=r) hz (by decide : (1:Int)≤1) (by unfold z;omega)
  have e:=dualFull (c:=q-9) pay hr hL hR l t g v
    (by simp only [cell];omega) (by simp only [cell];omega)
    (((Segment.one u0).join (.one u1)).join (.one u2)) (by simp only [cell,x,z,R];omega)

  change P L x-P z R≤1000000*(q-9) ∧ P R z-P x L≤1000000*(q-9) at e
  unfold H
  rw [show q-p+L+(d-(2*q-p-1))=R by unfold R x;omega]
  change P L x-P x L≤P z R-P R z+_
  omega

theorem fourteen (hr : 120≤r) (g : viable r P) : H P 1 14≤6000000 := by
  have f:=point g (show Fit r 1 14 1 15 by constructor <;> omega)
  simp [H] at f ⊢;omega

theorem lower (pay : viable r P) (hr : 120≤r) (g : 14≤d) (u : d≤8*r) (e : 13*(n:Int)+2*d+11=27*r) :
    1000000*(9*r-1-5*(n:Int))≤H P 1 d := by
  obtain ⟨w,z⟩:=thinGood hr
  have b : thin.a=1:=rfl
  have f:=rimGood hr (show 1≤d+1 by omega) (show (1:Int)≤1 by decide) (by omega)
  have t:=thread (n:=n) hr f (by simp only [rim];omega) f
    (by simp only [rim];omega) (by simp only [rim];omega)
  have a0:=dualFull pay (c:=5*(n:Int)+1-9*r) hr (show 1≤d+1 by omega) (show 1≤d+1 by omega)
    (by rw [b];omega) (by rw [b];omega) w w (by omega) (by omega) t (by omega)
  rw [b,Int.add_comm d 1] at a0
  unfold H;omega
end E612.Cant
