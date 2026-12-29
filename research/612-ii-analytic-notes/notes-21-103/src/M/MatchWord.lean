import BridgeJoin
import HalfCore
namespace E612.Match
open Endpoint Harbor HalfCore
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false

def digits : List Int := [24,417,428,23,405,855,855]
def loads : List Int := [441,14,13,1,428,1260,879]
def draws : List Int := [1,30,33,23,1,1,1]
def a (i : Nat) := digits.getD (i%7) 0
def u (i : Nat) := loads.getD (i%7) 0
def k (i : Nat) := draws.getD (i%7) 0

def block (i : Nat) : Prop :=
  1≤a i ∧ a i≤1710 ∧ 1≤u i ∧
    a i+a (i+1)+a (i+2)=855+u (i+1) ∧
    Contact 32 (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) (k (i+1))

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
    (∀ i, 1≤a i ∧ a i≤1710 ∧ 1≤u i ∧ a i+a (i+1)+a (i+2)=855+u (i+1)) ∧
    Checks 32 a u ∧ total a 0 7=32*9*7+991 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i;unfold a;rw [show (i+7)%7=i%7 by omega]
  · intro i;unfold u;rw [show (i+7)%7=i%7 by omega]
  · intro i;obtain ⟨a0,b0,c0,d0,_⟩:=frame i;exact ⟨a0,b0,c0,d0⟩
  · intro i;exact ⟨k (i+1),(frame i).2.2.2.2⟩
  decide +kernel


open Bridge
theorem exactEntry :
    ¬sector 32 (a 1) (a 0) ∧ sector 32 (a 4) (a 3) ∧
    part (lend 32 (a 1)) 9 32 (a 1) (a 2) (a 3) (u 1) (u 2) (u 3)=bank 32 405 23 := by
  unfold sector;decide +kernel

end E612.Match
