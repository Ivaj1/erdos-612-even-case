import Cycle
import HalfCore
/-! A common price for arbitrary changes of residue class.
No mark and no hypothesis on neighbouring intervals is used here. -/
namespace E612.Excursion
open Ledger HalfCore
set_option maxHeartbeats 2200000
set_option linter.unusedVariables false
variable {r p q w x y z : Int} {a u : HalfCore.Seq} {j n k h : Nat}

theorem threshold (hr : 16≤r) (hp : 1≤p) (hq : 1≤q) (hw : 1≤w)
    (hx : 1≤x) (hz : 1≤z)
    (tr : x+y+z=27*r-9+q) (l : q*x+p*y≤2*r*p*q) (f : q*z+w*y≤2*r*w*q)
    (hi : 120*r+8<13*y) : 234≤5*(p+w)+16*q := by
  have K : 0<2*r*q-y := by
    by_cases e : 2*r*q-y≤0
    · have := Int.mul_nonneg (show 0≤p by omega) (show 0≤y-2*r*q by omega)
      have := Int.mul_pos (show 0<q by omega) (show 0<x by omega)
      grind
    omega
  by_cases g : 234≤5*(p+w)+16*q
  · exact g
  have b := Int.mul_nonneg (show 0≤233-16*q-5*(p+w) by omega) (Int.le_of_lt K)
  have c : 5*q*(27*r-9+q-y)≤(233-16*q)*(2*r*q-y) := by
    rw [show 27*r-9+q-y=x+z by omega]; grind
  by_cases ge : 12≤q
  · have d := Int.mul_nonneg (show 0≤21*q-233 by omega) (Int.le_of_lt K)
    have e := Int.mul_nonneg (show 0≤r by omega) (show 0≤13-q by omega)
    have v := Int.mul_pos (show 0<q by omega) (show 0<27*r-9+q-2*r*q by grind)
    grind
  have m := Int.mul_pos (show 0<233-21*q by omega) (show 0<13*y-120*r-8 by omega)
  have b1 : 0≤(q-8)*(416*q-3495) := by
    by_cases l : 8<q
    · exact Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have b2 := Int.mul_nonneg (show 0≤r-16 by omega) b1
  have b3 : 0≤(q-8)*(6721*q-56153) := by
    by_cases l : 8<q
    · exact Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  grind

def S (a : HalfCore.Seq) (i : Nat) := a i+a (i+1)
def D (a : HalfCore.Seq) (i : Nat) := a (i+1)-a i
def E (r : Int) (a : HalfCore.Seq) (i n : Nat) := total a (i+1) n - 9*r*n
def G (r : Int) (a : HalfCore.Seq) (i n : Nat) :=
  26*E r a i n-5*(D a i-D a (i+n))

def phase (r : Int) (a : HalfCore.Seq) (j k : Nat) :=
  total a j (3*k)-(27*r-9)*k

theorem grow (s : Word r a u) (j k : Nat) :
    phase r a j (k+1)=phase r a j k+u (j+3*k+1) := by
  unfold phase
  rw [Nat.mul_succ,join,total,total,total,total,show ((k+1:Nat):Int)=(k:Int)+1 by omega]
  have := s.triple (j+3*k)
  grind

theorem residual (s : Word r a u) (j : Nat) (e : h≤k) :
    phase r a j h-h ≤ phase r a j k-k := by
  induction k with
  | zero => rw [show h=0 by omega]; omega
  | succ k ih =>
    by_cases f : h=k+1
    · rw [f]; omega
    have := ih (by omega)
    have := s.hu (j+3*k)
    rw [grow s]
    omega

theorem mass (s : Word r a u) (j k : Nat) : (k:Int)≤phase r a j k := by
  have := residual s j (show 0≤k by omega)
  simp [phase,total] at this
  unfold phase
  omega

theorem slide (r : Int) (a : HalfCore.Seq) (j k : Nat) :
    phase r a j k-phase r a (j+1) k=a j-a (j+3*k) := by
  have := join a j (3*k) 1
  simp only [total] at this

  unfold phase
  omega

theorem run (s : Word r a u) (e : h≤k) :
    S a (j+3*h)≤8*k+E r a j (3*k)+a j+a (j+3*k+1) := by
  have v := slide r a j h
  have l := slide r a (j+1) h
  have m := slide r a (j+1) k
  have w := residual s (j+2) e
  have z := mass s j h
  rw [show j+1+3*h=j+3*h+1 by omega,show j+1+1=j+2 by omega] at l
  rw [show j+1+3*k=j+3*k+1 by omega,show j+1+1=j+2 by omega] at m
  have q : phase r a (j+1) k=E r a j (3*k)+9*k := by
    unfold phase E
    rw [show ((3*k:Nat):Int)=3*(k:Int) by omega]
    grind
  unfold S
  omega

theorem aligned (s : Word r a u) (z : ∀ h, h<k → 120*r+8<13*a (j+3*h+2)) :
    0≤G r a j (3*k) := by
  have e : ∀ t : Nat, t≤k → 234*(t:Int)≤5*(phase r a j t+phase r a (j+2) t)+16*phase r a (j+1) t := by
    intro t
    induction t with
    | zero => simp [phase,total]
    | succ t ih =>
      intro f
      have m := ih (by omega)
      have l := Ledger.pair s (j+3*t)
      have v := Ledger.pair s (j+3*t+1)
      have w := s.triple (j+3*t+1)
      have p := threshold (p:=u (j+3*t+1)) (q:=u (j+3*t+2)) (w:=u (j+3*t+3))
        (x:=a (j+3*t+1)) (y:=a (j+3*t+2)) (z:=a (j+3*t+3))
        s.hr (s.hu _) (s.hu _) (s.hu _) (s.ha _) (s.ha _) w l (by grind) (z t (by omega))
      rw [grow s,grow s,grow s,show j+2+3*t+1=j+3*t+3 by omega,show j+1+3*t+1=j+3*t+2 by omega]
      omega
  have := e k (by omega)
  have v := slide r a j k
  have l := slide r a (j+1) k
  rw [show j+1+3*k=j+3*k+1 by omega,show j+1+1=j+2 by omega] at l
  have q : phase r a (j+1) k=E r a j (3*k)+9*k := by
    unfold phase E
    rw [show ((3*k:Nat):Int)=3*(k:Int) by omega]
    grind
  unfold G D
  omega

end E612.Excursion
