import PeriodBound
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

structure Pair (r y p q w : Int) : Prop where
  hr : 16≤r
  hp : 1≤p
  hq : 1≤q
  hw : 1≤w
  gap : 0<2*r*q-y
  sum : q*(27*r-9+q-y)≤(p+w)*(2*r*q-y)

theorem atWord (f : Word r a u) (i : Nat) :
    Pair r (a (i+2)) (u (i+1)) (u (i+2)) (u (i+3)) := by
  have v:=f.triple (i+1)
  have l:=Ledger.pair f i
  have t:=Ledger.pair f (i+1)
  simp only [Nat.add_assoc,Nat.reduceAdd] at v t
  refine ⟨f.hr,f.hu i,f.hu (i+1),f.hu (i+2),?_,?_⟩
  · by_cases d : 2*r*u (i+2)≤a (i+2)
    · have :=Int.mul_le_mul_of_nonneg_right d (show 0≤u (i+1) by have :=f.hu i;omega)
      have :=Int.mul_pos (show 0<u (i+2) by have m : 1≤u (i+2):=f.hu (i+1);omega)
        (show 0<a (i+1) by have :=f.ha (i+1);omega)
      grind
    omega
  · rw [show 27*r-9+u (i+2)-a (i+2)=a (i+1)+a (i+3) by omega]
    grind

theorem limit (v : Pair r y p q w) (a : q≤12) (l : h≤y) :
    0<2*r*q-h ∧ q*(27*r-9+q-h)≤(p+w)*(2*r*q-h) := by
  have c:=v.gap;have e:=v.sum;have g:=v.hq;have k:=v.hr
  have f : q≤p+w := by
    by_cases b : p+w<q
    · have :=Int.mul_nonneg (show 0≤q-(p+w) by omega) (Int.le_of_lt c)
      have :=Int.mul_nonneg (show 0≤r by omega) (show 0≤24-2*q by omega)
      have :=Int.mul_pos (show 0<q by omega) (show 0<27*r-9+q-2*r*q by grind)
      grind
    omega
  have :=Int.mul_nonneg (show 0≤p+w-q by omega) (show 0≤y-h by omega)
  exact ⟨by omega,by grind⟩
end E612.Ascent
