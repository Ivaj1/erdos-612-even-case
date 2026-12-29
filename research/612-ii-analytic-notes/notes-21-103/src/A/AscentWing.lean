import AscentMean
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

def energy (r L x : Int) := max ((27*r-9)*(x-2*r)) (x*L)

structure Span (r L x y z R p q w : Int) : Prop where
  hr : 45≤r
  hL : 1≤L
  hx : 1≤x
  hy : 1≤y
  hz : 1≤z
  hR : 1≤R
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  tr : y=27*r-9+q-x-z
  l : z=L+q-p
  b : R=x+w-q
  a : q*x+p*y≤2*r*p*q
  c : w*y+q*z≤2*r*q*w
  limit : z≤19*r
  smallX : x≤2*(27*r-9)

theorem thin (f : Span r L x y z R 1 q w) :
    x≤2*r ∧ 5*r≤y ∧ (q≤12 → 5*energy r L x≤(27*r-9)*6*r) := by
  have a:=f.a;have :=f.hq;have :=f.hx;have b:=f.hy
  have g : x≤2*r := by
    apply Int.le_of_mul_le_mul_left (a:=q) _ (by omega)
    grind
  have t:=f.limit;have :=f.hr;have :=f.tr
  refine ⟨g,by omega,?_⟩
  intro l
  have :=Int.mul_le_mul_of_nonneg_right l (show 0≤2*r-x by omega)
  have w : 12*x≤19*r := by grind
  have z:=f.l
  have :=Int.mul_le_mul_of_nonneg_right (show L≤19*r by omega) (show 0≤x by omega)
  have :=Int.mul_le_mul_of_nonneg_right w (show 0≤r by omega)
  have :=Int.mul_nonneg (show 0≤r by omega) (show 0≤r-45 by omega)
  have :=Int.mul_nonneg (show 0≤27*r-9 by omega) (show 0≤2*r-x by omega)
  unfold energy;rw [Int.max_def];split <;> grind

theorem cost (f : Span r L x y z R p q w) :
    energy r L x≤energy r z R+(27*r-9)*(q+13*(p-1)-13) := by
  have a:=f.hp;have b:=f.hq;have c:=f.hw;have ha:=f.hx;have g:=f.hz
  have hr:=f.hr;have t:=f.limit;have e:=f.tr;have k:=f.l;have v:=f.b
  have o : 0≤(27*r-9)*(w-1) := Int.mul_nonneg (by omega) (by omega)
  have l : R*z≤energy r z R := Int.le_max_right _ _
  have j : (27*r-9)*(R-2*r)≤energy r z R := Int.le_max_left _ _
  by_cases i : p=1
  · subst p
    have m:=thin f
    have g1:=tangent (d:=27*r-9) (by have :=f.hx;omega : 0<x) (by omega) e b c g f.c
    have g2:=adjust (d:=27*r-9) (by omega : 0<x) (by omega) e b (by simpa using f.a) hr
    have u:=Int.mul_nonneg (show 0≤27*r-9 by omega) (show 0≤2*r-x by omega)
    have h:=Int.mul_nonneg (show 0≤x by omega) (show 0≤L by have :=f.hL;omega)
    have e0 : energy r L x=x*L := by unfold energy;grind
    rw [e0];rw [v] at l;have eq:=congrArg (fun t=>x*t) k;grind
  have op :=Int.mul_nonneg (show 0≤27*r-9 by omega) (show 0≤p-2 by omega)
  have hj : (27*r-9)*(x-2*r)≤energy r z R+(27*r-9)*(q+13*(p-1)-13) := by
    rw [v] at j;grind
  suffices x*L≤energy r z R+(27*r-9)*(q+13*(p-1)-13) by
    have u (a b c : Int) (l : a≤c) (g : b≤c) : max a b≤c := by omega
    exact u _ _ _ hj this
  have t1 : x≤2*r*p := by
    have :=f.a;have :=Int.mul_pos (show 0<p by omega) (show 0<y by have :=f.hy;omega)
    apply Int.le_of_mul_le_mul_left (a:=q) _ (by omega)
    grind
  have t2 := Int.mul_nonneg (show 0≤27*r-9-z by omega) (show 0≤q-1 by omega)
  have t3 := Int.mul_nonneg (show 0≤z by omega) (show 0≤w-1 by omega)
  have t4 : 0≤x*(q-1) := Int.mul_nonneg (by omega) (by omega)
  have t5 : x*(p-1)≤(27*r-9)*(1+13*(p-2)) := by
    by_cases m : p=2
    · subst p;omega
    have h :=Int.mul_nonneg (show 0≤2*(27*r-9)-x by have :=f.smallX;omega) (show 0≤p-1 by omega)
    have h2 := Int.mul_nonneg (show 0≤27*r-9 by omega) (show 0≤p-3 by omega)
    grind
  rw [v] at l;have eq:=congrArg (fun t=>x*t) k;grind
end E612.Ascent
