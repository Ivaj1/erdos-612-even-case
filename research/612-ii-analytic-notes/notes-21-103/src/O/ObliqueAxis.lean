import ObliquePad
namespace E612.Oblique
open Large Pairing Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d b c t f g : Int} {a u : HalfCore.Seq} {i k l n m : Nat}
variable {X Y Z A B C : Pt}

theorem enough (h : 1≤x) (g : 1≤p) (l : x≤j*p) : num x p≤j := by
  by_cases a : j<num x p
  · have :=(ceil_spec h g).2.1
    have :=Int.mul_le_mul_of_nonneg_right (show j≤num x p-1 by omega) (show 0≤p by omega)
    omega
  omega

theorem seats (hp : 1≤p) (hq : 1≤q) (hx : 1≤x) (hy : 1≤y)
    (l : q*(x+p-1)+p*y≤2*r*p*q) : num x p+num y q≤2*r := by
  have t:=(ceil_spec hx hp).2.2.2
  have :=Int.mul_le_mul_of_nonneg_right t (show 0≤q by omega)
  have f : y≤(2*r-num x p)*q := by
    apply Int.le_of_mul_le_mul_left (a:=p) _ (by omega);grind
  have :=enough hy hq f;omega

structure Axis (r d p q : Int) : Prop where
  hr : 120≤r
  hp : 1≤p
  pq : p<q
  low : q≤d+1
  top : d≤8*r
  y : 1≤27*r-11+p-d
  left : (q-p)*d≤p*((2*q-27)*r+11-p-q)
  right : 27*r-11+p-d≤(2*r-(q-p+1))*q

theorem axis (h : Axis r d p q) :
    feasible r d (d-(2*q-p-1)) (q-9) ∧
    feasible r (2*q-p-1-d) (-d) (q-9) := by
  obtain ⟨hr,hp,pq,lo,hi,hy,le,ri⟩:=h
  let x:=d+1
  let y:=27*r-11+p-d
  let z:=q-p+1
  let R:=d+2-q
  have hx : 1≤x := by unfold x;omega
  have hz : 1≤z := by unfold z;omega
  have hR : 1≤R := by unfold R;omega
  have b : num x p+num y q≤2*r :=
    seats hp (by omega) hx hy (by unfold x y;grind)
  have c : num z 1+num y q≤2*r := by
    have t:=enough (x:=y) hy (by omega : 1≤q) ri
    have :=enough (j:=z) hz (by decide : (1:Int)≤1) (by omega)
    unfold z at *;omega
  have i:=(ceil_spec hx hp).1;have j:=(ceil_spec hy (show 1≤q by omega)).1
  have k:=(ceil_spec hz (show (1:Int)≤1 by decide)).1
  change 1≤num y q at j
  have l : x+1≤8*r+2 := by unfold x;omega
  have t : z+R≤8*r+2 := by unfold z R;omega
  have g : Good r 9 (cell x p):=basic hx hp (by omega) (by omega)
  have w : Good r 9 (cell y q):=basic hy (by omega) (by unfold y;omega) (by omega)
  have v : Good r 9 (cell z 1):=basic hz (by decide) (by omega) (by omega)
  have a0:=rimGood hr (by decide : (1:Int)≤1) hx (by omega)
  have a1:=rimGood hr hR hz (by omega)
  have u0:=exactEdge g a0 w (by simp only [cell,rim];omega) b (by simp only [cell,rim,x,y];omega)
  have u1:=exactEdge w g v (by simp only [cell];omega) (by simp only [cell];omega)
    (by simp only [cell,x,y,z];omega)
  have u2:=exactEdge v w a1 c (by simp only [cell,rim];omega) (by simp only [cell,rim,y,z,R];omega)
  have e:=grant (c:=q-9) hr (by decide : (1:Int)≤1) hR l t g v
    (by simp only [cell];omega) (by simp only [cell];omega)
    (((Segment.one u0).join (.one u1)).join (.one u2)) (by simp only [cell,x,z,R];omega)
  rw [show (cell x p).a-1=d by simp [cell,x],
    show R-(cell z 1).a=d-(2*q-p-1) by simp only [R,z,cell];omega,
    show (cell z 1).a-R=2*q-p-1-d by simp only [R,z,cell];omega,
    show 1-(cell x p).a= -d by simp only [x,cell];omega] at e
  exact e
end E612.Oblique
