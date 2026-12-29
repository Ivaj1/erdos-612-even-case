import LongWord
import HalfCore
namespace E612.Other
open Endpoint Harbor HalfCore
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false

def digits : List Int := [1423,1409,2650,1423,1410,5472,5472]
def loads : List Int := [2832,10,10,11,2833,6882,6895]
def draws : List Int := [1,141,265,130,1,1,1]
def a (i : Nat) := digits.getD (i%7) 0
def u (i : Nat) := loads.getD (i%7) 0
def k (i : Nat) := draws.getD (i%7) 0

def block (i : Nat) : Prop :=
  1≤a i ∧ a i≤10944 ∧ 1≤u i ∧
    a i+a (i+1)+a (i+2)=5472+u (i+1) ∧
    Contact 203 (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) (k (i+1))

instance blockDec (i : Nat) : Decidable (block i) := by
  unfold block Contact;infer_instance

theorem frames : ∀ i : Fin 7, block i.val := by decide +kernel

theorem frame (i : Nat) : block i := by
  have j := frames ⟨i%7,by omega⟩
  change block (i%7) at j
  unfold block a u k at j ⊢
  rw [show (i%7+1)%7=(i+1)%7 by omega,show (i%7+2)%7=(i+2)%7 by omega,
    Nat.mod_mod] at j
  exact j

theorem full : per 7 a ∧ per 7 u ∧
    (∀ i, 1≤a i ∧ a i≤10944 ∧ 1≤u i ∧ a i+a (i+1)+a (i+2)=5472+u (i+1)) ∧
    Checks 203 a u ∧ total a 0 7=203*9*7+6470 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i;unfold a;rw [show (i+7)%7=i%7 by omega]
  · intro i;unfold u;rw [show (i+7)%7=i%7 by omega]
  · intro i;obtain ⟨a0,b0,c0,d0,_⟩:=frame i;exact ⟨a0,b0,c0,d0⟩
  · intro i;exact ⟨k (i+1),(frame i).2.2.2.2⟩
  decide +kernel


open Bridge

theorem support :
    sector 203 (a 1) (a 0) ∧ sector 203 (a 4) (a 3) ∧
    u 1 + u 2 + u 3 - 27 = 4 ∧
    a 4 - a 1 = 1 ∧ a 3 - a 0 = 0 ∧
    Link.delta a 3 - Link.delta a 0 = 1 := by
  unfold sector;decide +kernel

theorem optimal (c s t : Rat)
    (first : c+s*(-13)+t*13≤ -11)
    (second : c+s*0+t*(-1)≤4)
    (third : c+s*1+t*0≤4) :
    c ≤ 31/9 ∧ (c=31/9 → s=5/9 ∧ t= -5/9) := by grind

end E612.Other
