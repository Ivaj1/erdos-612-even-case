import BankJoin
import HalfCore
namespace E612.Bend
open Endpoint Harbor HalfCore
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option linter.unusedVariables false

def digits : List Int := [28,402,440,25,391,454,22,380,467,21,368,480,20,356,493,19,344,506,18,332,519,17,320,532,16,308,545,15,296,555,19,282,568,18,270,581,17,258,592,19,245,601,25,230,610,30,217,619,33,205,628,36,193,635,42,180,640,52,165,646,59,153,650,68,140,654,76,129,656,86,117,658,95,107,658,106,96,855,855]
def loads : List Int := [430,15,12,1,15,12,1,14,13,1,14,13,1,14,13,1,14,13,1,14,13,1,14,13,1,14,13,1,11,15,1,14,13,1,14,13,1,12,14,1,10,16,1,10,15,2,11,14,2,11,14,2,9,15,2,7,17,2,8,15,3,7,16,3,7,15,4,6,16,4,6,15,5,5,16,5,202,951,883]
def draws : List Int := [1,27,37,25,27,38,22,28,36,21,27,37,20,26,38,19,25,39,18,24,40,17,23,41,16,22,42,15,27,37,19,21,44,18,20,45,17,22,43,19,25,38,25,23,41,15,20,45,17,19,45,18,22,43,21,26,38,26,21,44,20,22,41,23,20,44,19,22,41,22,20,44,19,22,42,22,1,1,1]
def a (i : Nat) := digits.getD (i%79) 0
def u (i : Nat) := loads.getD (i%79) 0
def k (i : Nat) := draws.getD (i%79) 0

def block (i : Nat) : Prop :=
  1≤a i ∧ a i≤1710 ∧ 1≤u i ∧
    a i+a (i+1)+a (i+2)=855+u (i+1) ∧
    Contact 32 (a i) (a (i+1)) (a (i+2)) (u i) (u (i+1)) (u (i+2)) (k (i+1))

instance blockDec (i : Nat) : Decidable (block i) := by
  unfold block Contact;infer_instance

theorem frames : ∀ i : Fin 79, block i.val := by decide +kernel

theorem frame (i : Nat) : block i := by
  have j := frames ⟨i%79,by omega⟩
  change block (i%79) at j
  unfold block a u k at j ⊢
  rw [show (i%79+1)%79=(i+1)%79 by omega,show (i%79+2)%79=(i+2)%79 by omega,
    Nat.mod_mod] at j
  exact j

theorem full : per 79 a ∧ per 79 u ∧
    (∀ i, 1≤a i ∧ a i≤1710 ∧ 1≤u i ∧ a i+a (i+1)+a (i+2)=855+u (i+1)) ∧
    Checks 32 a u ∧ total a 0 79=32*9*79+811 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i;unfold a;rw [show (i+79)%79=i%79 by omega]
  · intro i;unfold u;rw [show (i+79)%79=i%79 by omega]
  · intro i;obtain ⟨a0,b0,c0,d0,_⟩:=frame i;exact ⟨a0,b0,c0,d0⟩
  · intro i;exact ⟨k (i+1),(frame i).2.2.2.2⟩
  decide +kernel


open Bridge Link Hill Bank Reef
theorem corners : ∀ j : Fin 26,
    sector 32 (a (3*j.val+1)) (a (3*j.val)) ∧
    (j.val≤24 → a (3*j.val)≤a (3*j.val+1)) := by
  unfold sector;decide +kernel

theorem sample : Road 32 upper 402 28 107 95 4 7 ∧
    Window 32 95 107 658 106 96 5 16 5 := by
  obtain ⟨pa,pu,h,c,_⟩:=full
  have o := fromChecks (d:=855) (by decide : (2:Int)≤32) (by decide : 0<79) pa pu
    (fun i => (h i).2.2.1) (fun i => (h i).2.2.2) c
  have s : Harbor.Word 9 32 a u := ⟨Or.inr (Or.inr rfl),by decide,fun i=>(h i).1,fun i=>(h (i+1)).2.2.1,
     fun i => (h i).2.2.2,o.pair⟩
  have v : segment (chooseMark 32 a) 0 24 := by
    intro j b
    have l := (corners ⟨j,by omega⟩).1
    have r := (corners ⟨j+1,by omega⟩).1
    simp only [Nat.zero_add,Link.edge,chooseMark,Nat.mul_add,Nat.mul_one] at *
    exact ⟨l,r⟩
  have b : side upper a 0 24 := by
    intro j h
    simp only [Nat.zero_add]
    exact (corners ⟨j,by omega⟩).2 h
  have t := path s c v b
  rw [show net u 0 24=4 by decide +kernel,show loss u 0 24=7 by decide +kernel] at t
  exact ⟨t,Bank.full s c (i:=72) ⟨(corners ⟨24,by decide⟩).1,(corners ⟨25,by decide⟩).1⟩⟩

theorem sharp : tag 32 402 28=7 ∧
    Bank.share 12 10 (-1) (2*4-tag 32 402 28) ∧
    (2*4-tag 32 402 28)*(12+10)< -2*(-1)*12 := by
  unfold Bank.share;decide +kernel
end E612.Bend
