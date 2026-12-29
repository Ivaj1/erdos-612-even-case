import SprayTwo
import HalfCore
namespace E612.Spray
open Endpoint Harbor HalfCore
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false

def digits : List Int := [3,218,269,4,205,281,5,192,293,6,179,305,7,166,317,8,153,329,9,140,339,13,126,348,18,113,356,23,100,364,27,89,368,36,76,372,44,65,373,56,52,374,66,43,372,77,35,368,90,26,363,104,18,357,117,13,349,129,11,338,142,9,327,155,8,315,168,7,303,181,6,291,194,5,279,207,4,267,220,3,477,477]
def loads : List Int := [221,13,14,1,13,14,1,13,14,1,13,14,1,13,14,1,13,14,1,11,15,1,10,15,2,10,15,2,10,14,3,7,16,3,7,15,4,5,17,4,5,15,6,4,15,7,3,16,7,2,16,8,2,15,10,2,14,12,1,14,12,1,14,13,1,14,13,1,14,13,1,14,13,1,14,13,1,14,13,223,480,480]
def draws : List Int := [1,17,20,4,16,21,5,15,21,6,14,22,7,13,23,8,12,24,9,13,23,13,13,24,9,12,24,12,10,26,9,13,23,12,11,25,11,13,22,14,11,25,11,11,25,11,12,23,13,13,23,13,9,24,12,7,25,11,11,25,12,9,24,12,8,23,13,7,22,14,6,21,15,5,20,16,4,20,17,1,1,1]
def a (i : Nat) := digits.getD (i%82) 0
def u (i : Nat) := loads.getD (i%82) 0
def k (i : Nat) := draws.getD (i%82) 0

def block (i : Nat) : Prop :=
  1≤a i ∧ a i≤954 ∧ 1≤u i ∧
    a i+a (i+1)+a (i+2)=477+u (i+1) ∧
    Contact 18 (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) (k (i+1))

instance blockDec (i : Nat) : Decidable (block i) := by
  unfold block Contact;infer_instance

theorem frames : ∀ i : Fin 82, block i.val := by decide +kernel

theorem frame (i : Nat) : block i := by
  have j := frames ⟨i%82,by omega⟩
  change block (i%82) at j
  unfold block a u k at j ⊢
  rw [show (i%82+1)%82=(i+1)%82 by omega,show (i%82+2)%82=(i+2)%82 by omega,
    Nat.mod_mod] at j
  exact j

theorem full : per 82 a ∧ per 82 u ∧
    (∀ i, 1≤a i ∧ a i≤954 ∧ 1≤u i ∧ a i+a (i+1)+a (i+2)=477+u (i+1)) ∧
    Checks 18 a u ∧ total a 0 82=18*9*82+458 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i;unfold a;rw [show (i+82)%82=i%82 by omega]
  · intro i;unfold u;rw [show (i+82)%82=i%82 by omega]
  · intro i;obtain ⟨a0,b0,c0,d0,_⟩:=frame i;exact ⟨a0,b0,c0,d0⟩
  · intro i;exact ⟨k (i+1),(frame i).2.2.2.2⟩
  decide +kernel

end E612.Spray
