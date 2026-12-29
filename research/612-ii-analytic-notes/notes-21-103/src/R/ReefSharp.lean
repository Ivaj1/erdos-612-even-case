import ReefCycle
namespace E612.Reef
open Bridge Harbor Link Hill
set_option maxHeartbeats 7000000
set_option linter.unusedVariables false
variable {r A B : Int} {i j n k m : Nat} {a u : Harbor.Seq}

open HalfCore

def xs (r : Int) (i : Nat) : Int := match i%8 with
  | 0 => 13*r-4
  | 1 => r-5
  | 2 => 13*r+1
  | 3 => 13*r+9
  | 4 => r-6
  | 5 => 13*r-11
  | _ => 27*r-9

def us (r : Int) (i : Nat) : Int := match i%8 with
  | 0 => 14*r-9
  | 1 => 1
  | 2 => 14
  | 3 => 13
  | 4 => 1
  | 5 => 14*r-17
  | 6 => 40*r-20
  | _ => 40*r-13

def bs (r : Int) (i : Nat) : Int := match i%8 with
  | 1 => r-5
  | 2 => r-1
  | 3 => r+1
  | 4 => r-6
  | _ => 1

theorem ceilings {x q l : Int} (hx : 1≤x) (hq : 1≤q) (h : x≤l*q) :
    ∃ j : Int, (j-1)*q<x ∧ x≤j*q ∧ j≤l := by
  let j := (x-1)/q
  have a : j*q≤x-1 := Int.ediv_mul_le _ (by omega)
  have b : x-1<(j+1)*q := by
    have := Int.emod_lt_of_pos (x-1) (show 0<q by omega)
    have := Int.emod_add_mul_ediv (x-1) q
    unfold j;grind
  refine ⟨j+1,by rw [Int.add_sub_cancel];omega,by omega,?_⟩
  by_cases z : l≤j
  · have := Int.mul_le_mul_of_nonneg_right z (show 0≤q by omega)
    omega
  omega

theorem contacts (hr : 16≤r)
    (h : ∀ i, 1≤a i ∧ 1≤u i ∧ 1≤bs r i ∧ a i≤bs r i*u i ∧ bs r i+bs r (i+1)≤2*r) :
    Checks r a u := by
  intro i
  obtain ⟨_,p,_,f,b⟩:=h i
  obtain ⟨y,q,_,e,c⟩:=h (i+1)
  obtain ⟨_,w,_,g,_⟩:=h (i+2)
  obtain ⟨j,d,t,l⟩:=ceilings y q e
  rw [show i+1+1=i+2 by omega] at c
  have := Int.mul_le_mul_of_nonneg_right (show bs r i ≤ 2*r-j by omega) (show 0≤u i by omega)
  have := Int.mul_le_mul_of_nonneg_right (show bs r (i+2) ≤ 2*r-j by omega) (show 0≤u (i+2) by omega)
  exact ⟨j,d,t,by have := (h i).2.2.1;omega,by omega⟩

theorem cuts (hr : 16≤r) (i : Nat) :
    1≤xs r i ∧ 1≤us r i ∧ 1≤bs r i ∧ xs r i≤bs r i*us r i ∧ bs r i+bs r (i+1)≤2*r ∧
    xs r i≤2*(27*r-9) ∧ xs r i+xs r (i+1)+xs r (i+2)=27*r-9+us r (i+1) := by
  have f : i%8=0 ∨ i%8=1 ∨ i%8=2 ∨ i%8=3 ∨ i%8=4 ∨ i%8=5 ∨ i%8=6 ∨ i%8=7 := by omega
  unfold xs us bs
  rw [show (i+1)%8=(i%8+1)%8 by omega,show (i+2)%8=(i%8+2)%8 by omega]
  rcases f with e|e|e|e|e|e|e|e <;> rw [e] <;> simp <;> omega

theorem sharp (hr : 16≤r) :
    per 8 (xs r) ∧ per 8 (us r) ∧
    (∀ i, 1≤xs r i ∧ xs r i≤2*(27*r-9) ∧ 1≤us r i ∧
      xs r i+xs r (i+1)+xs r (i+2)=27*r-9+us r (i+1)) ∧
    Checks r (xs r) (us r) ∧ HalfCore.total (xs r) 0 8=9*r*8+(36*r-34) ∧
    Hole (chooseMark r (xs r)) 0 4 ∧ massAt (us r) 0 4 = -7 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro i;unfold xs;rw [show (i+8)%8=i%8 by omega]
  · intro i;unfold us;rw [show (i+8)%8=i%8 by omega]
  · intro i;obtain ⟨x,v,_,_,_,y,e⟩:=cuts hr i;exact ⟨x,y,v,e⟩
  · apply contacts hr;intro i
    obtain ⟨x,v,h,y,b,_⟩:=cuts hr i;exact ⟨x,v,h,y,b⟩
  · simp [HalfCore.total,xs];omega
  · refine ⟨by omega,?_,?_,?_⟩
    · simp [chooseMark,sector,xs];omega
    · simp [chooseMark,sector,xs];omega
    intro j l q;have : j=1 ∨ j=2 ∨ j=3 := by omega
    rcases this with e|e|e <;> subst j <;> simp [chooseMark,sector,xs] <;> omega
  simp [massAt,HalfCore.total,us]
end E612.Reef
