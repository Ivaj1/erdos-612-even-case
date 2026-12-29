import PilotSum
import HalfCore
namespace E612.Pilot
open Endpoint Harbor HalfCore
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false

def digits : List Int := [18,301,361,17,289,374,16,277,387,15,265,400,14,253,413,13,241,426,12,229,436,16,215,449,15,203,460,17,190,471,19,178,479,24,165,488,27,153,495,33,140,500,44,124,505,53,111,509,61,100,511,71,88,514,78,80,513,89,69,512,101,59,509,115,48,506,127,41,501,138,37,493,152,29,487,164,26,478,177,21,470,190,17,460,203,15,449,215,16,436,229,12,426,241,13,413,253,14,400,265,15,387,277,16,374,289,17,361,301,18,666,666]
def loads : List Int := [319,14,13,1,14,13,1,14,13,1,14,13,1,14,13,1,14,13,1,11,15,1,14,13,1,12,14,1,12,14,2,10,15,2,11,14,2,9,15,2,7,18,2,7,16,3,7,15,4,6,16,4,7,14,6,5,16,5,4,16,6,3,17,6,3,15,8,3,14,10,2,16,8,2,14,11,2,15,10,2,15,11,1,14,12,1,13,14,1,15,11,1,13,14,1,13,14,1,13,14,1,13,14,1,13,14,1,13,14,319,684,684]
def draws : List Int := [1,22,28,17,21,29,16,20,30,15,19,31,14,19,32,13,18,33,12,21,30,16,16,35,15,17,33,17,16,34,10,18,32,12,15,35,14,17,33,17,20,28,22,18,32,18,16,34,16,17,32,18,13,37,13,16,33,18,18,32,17,20,30,20,16,34,16,14,36,14,19,31,19,15,35,15,13,32,18,11,32,18,17,33,17,15,35,16,16,30,21,12,33,18,13,32,19,14,31,19,15,30,20,16,29,21,17,28,22,1,1,1]
def a (i : Nat) := digits.getD (i%112) 0
def u (i : Nat) := loads.getD (i%112) 0
def k (i : Nat) := draws.getD (i%112) 0

def block (i : Nat) : Prop :=
  1≤a i ∧ a i≤1332 ∧ 1≤u i ∧
    a i+a (i+1)+a (i+2)=666+u (i+1) ∧
    Contact 25 (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) (k (i+1))

instance blockDec (i : Nat) : Decidable (block i) := by
  unfold block Contact;infer_instance

theorem frames : ∀ i : Fin 112, block i.val := by decide +kernel

theorem frame (i : Nat) : block i := by
  have j := frames ⟨i%112,by omega⟩
  change block (i%112) at j
  unfold block a u k at j ⊢
  rw [show (i%112+1)%112=(i+1)%112 by omega,show (i%112+2)%112=(i+2)%112 by omega,
    Nat.mod_mod] at j
  exact j

theorem full : per 112 a ∧ per 112 u ∧
    (∀ i, 1≤a i ∧ a i≤1332 ∧ 1≤u i ∧ a i+a (i+1)+a (i+2)=666+u (i+1)) ∧
    Checks 25 a u ∧ total a 0 112=25*9*112+659 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i;unfold a;rw [show (i+112)%112=i%112 by omega]
  · intro i;unfold u;rw [show (i+112)%112=i%112 by omega]
  · intro i;obtain ⟨a0,b0,c0,d0,_⟩:=frame i;exact ⟨a0,b0,c0,d0⟩
  · intro i;exact ⟨k (i+1),(frame i).2.2.2.2⟩
  decide +kernel

end E612.Pilot
