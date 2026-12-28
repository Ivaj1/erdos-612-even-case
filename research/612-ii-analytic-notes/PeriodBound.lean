import Gaps
/-! Uniform lower bound on the length of a deficient period. -/
namespace E612.Excursion
open Ledger HalfCore
set_option maxHeartbeats 3000000
set_option linter.unusedVariables false
variable {r p q w x y z : Int} {a u : HalfCore.Seq} {j n k h : Nat}

theorem better (hr : 16≤r) (hp : 1≤p) (hq : 1≤q) (hw : 1≤w)
    (hx : 1≤x) (hz : 1≤z)
    (tr : x+y+z=27*r-9+q) (l : q*x+p*y≤2*r*p*q) (f : q*z+w*y≤2*r*w*q)
    (hi : 26*r+2<3*y) (cap : 12*y<322*r+70) : 45≤p+w+3*q := by
  have K : 0<2*r*q-y := by
    by_cases e : 2*r*q-y≤0
    · have := Int.mul_nonneg (show 0≤p by omega) (show 0≤y-2*r*q by omega)
      have := Int.mul_pos (show 0<q by omega) (show 0<x by omega)
      grind
    omega
  by_cases g : 45≤p+w+3*q
  · exact g
  by_cases m : q=14
  · subst q; rw [show p=1 by omega] at l; rw [show w=1 by omega] at f; omega
  have b := Int.mul_nonneg (show 0≤44-3*q-(p+w) by omega) (Int.le_of_lt K)
  have c : q*(27*r-9+q-y)≤(44-3*q)*(2*r*q-y) := by
    rw [show 27*r-9+q-y=x+z by omega]; grind
  by_cases ge : 11≤q
  · have d := Int.mul_nonneg (show 0≤4*q-44 by omega) (Int.le_of_lt K)
    have e := Int.mul_nonneg (show 0≤r by omega) (show 0≤13-q by omega)
    have v := Int.mul_pos (show 0<q by omega) (show 0<27*r-9+q-2*r*q by grind)
    grind
  have m := Int.mul_pos (show 0<44-4*q by omega) (show 0<3*y-26*r-2 by omega)
  have b1 : 0≤(q-8)*(18*q-143) := by
    by_cases l : 8≤q
    · exact Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have b2 := Int.mul_nonneg (show 0≤r-16 by omega) b1
  have b3 : 0≤(q-8)*(291*q-2299) := by
    by_cases l : 8≤q
    · exact Int.mul_nonneg (by omega) (by omega)
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  grind


theorem average (pa : per (3*k) a) (bad : total a 0 (3*k)<9*r*(3*k:Nat)) (i : Nat) :
    phase r a i k<9*(k:Int) := by
  unfold phase
  rw [around pa]
  rw [show ((3*k:Nat):Int)=3*(k:Int) by omega] at bad
  grind

theorem oscillation (s : Word r a u) (pa : per (3*k) a)
    (bad : total a 0 (3*k)<9*r*(3*k:Nat)) (i : Nat) (l : h≤k) :
    a i-a (i+3*h)<8*(k:Int) := by
  have := average pa bad i
  have := slide r a i h
  have := residual s i l
  have := mass s (i+1) h
  omega

theorem noSpike (s : Word r a u) (pa : per (3*k) a)
    (bad : total a 0 (3*k)<9*r*(3*k:Nat))
    (len : 24*(k:Int)<29*r+67 ∨ 240*(k:Int)<297*r-157) (j : Nat) :
    12*a (j+2)<322*r+70 := by
  by_cases t : 322*r+70≤12*a (j+2)
  · have v : ∀ h, h≤k → 9*(h:Int)≤phase r a (j+1) h := by
      intro h
      induction h with
      | zero => simp [phase,total]
      | succ h ih =>
        intro le
        have l := ih (by omega)
        have o := oscillation s pa bad (j+2) (h:=h) (by omega)
        rw [show j+2+3*h=j+3*h+2 by omega] at o
        have := s.hr
        have z : 16*r<a (j+3*h+2) := by omega
        have q : 9≤u (j+3*h+2) := by
          by_cases b : u (j+3*h+2)≤8
          · have p := s.hu (j+3*h)
            have c := s.hu (j+3*h+1)
            have m := s.ha (j+3*h+1)
            have g := Ledger.pair s (j+3*h)
            have := Int.mul_nonneg (show 0≤r by omega) (show 0≤8-u (j+3*h+2) by omega)
            have := Int.mul_pos (show 0<u (j+3*h+1) by omega)
              (show 0<a (j+3*h+2)-2*r*u (j+3*h+2) by grind)
            have := Int.mul_pos (show 0<u (j+3*h+2) by grind) (show 0<a (j+3*h+1) by omega)
            grind
          omega
        rw [grow s,show j+1+3*h+1=j+3*h+2 by omega]
        omega
    have := average pa bad (j+1)
    have := v k (by omega)
    omega
  omega

theorem widthBound (s : Word r a u) (pa : per (3*k) a)
    (bad : total a 0 (3*k)<9*r*(3*k:Nat))
    (len : 24*(k:Int)<29*r+67 ∨ 240*(k:Int)<297*r-157) (j : Nat) :
    3*a (j+2)≤26*r+24*k-1 := by
  by_cases hi : 26*r+24*k-1<3*a (j+2)
  · have z (h : Nat) (e : h<k) : 26*r+2<3*a (j+3*h+2) := by
      have w := oscillation s pa bad (j+2) (h:=h) (by omega)
      rw [show j+2+3*h=j+3*h+2 by omega] at w
      omega
    have e : ∀ t : Nat, t≤k → 45*(t:Int)≤(phase r a j t+phase r a (j+2) t)+3*phase r a (j+1) t := by
      intro t
      induction t with
      | zero => simp [phase,total]
      | succ t ih =>
        intro f
        have m := ih (by omega)
        have l := Ledger.pair s (j+3*t)
        have v := Ledger.pair s (j+3*t+1)
        have w := s.triple (j+3*t+1)
        have p := better (p:=u (j+3*t+1)) (q:=u (j+3*t+2)) (w:=u (j+3*t+3))
          (x:=a (j+3*t+1)) (y:=a (j+3*t+2)) (z:=a (j+3*t+3))
          s.hr (s.hu _) (s.hu _) (s.hu _) (s.ha _) (s.ha _) w l (by grind) (z t (by omega)) (noSpike s pa bad len (j+3*t))
        rw [grow s,grow s,grow s,show j+2+3*t+1=j+3*t+3 by omega,show j+1+3*t+1=j+3*t+2 by omega]
        omega
    have := e k (by omega)
    have := average pa bad j
    have := average pa bad (j+1)
    have := average pa bad (j+2)
    omega
  omega

theorem period (s : Word r a u) (pa : per n a) (pu : per n u)
    (bad : total a 0 n<9*r*n) :
    29*r+67≤8*(n:Int) ∧ 297*r-157≤80*(n:Int) := by
  obtain ⟨j,_,ht,hl,hq,_⟩ := critical s pa pu bad
  obtain ⟨_,z,_,a1,b1⟩ := round (r:=r) pa j
  have v : G r a j n<0 := by omega
  have t := s.triple j
  have p := s.hu j
  have := s.hr
  unfold S at a1 b1
  obtain ⟨k,e⟩|⟨k,e⟩|⟨k,e⟩ := tricho n
  · subst n
    by_cases b : 24*(k:Int)<29*r+67 ∨ 240*(k:Int)<297*r-157
    · have := widthBound s pa bad b j; omega
    omega
  · subst n
    have := phaseOne s v
    omega
  · subst n
    have := phaseTwo s v
    omega
end E612.Excursion
