import AscentOne
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

variable {A B P b : Int}
def saved (r A x L P b : Int) (m : Nat) :=
  (27*r-9)*(A-2*r-b)≤energy r L x ∧
   (5*A-16*r-60≤5*b ∨ (A-x≤b ∧ 2*(m:Int)≤P))

theorem move (f : Span r L x y z R p q w) (g : saved r A x L P b m) :
    saved r A R z (P+p) (b+(q+13*p-26)) (m+1) := by
  obtain ⟨l,v⟩:=g
  have t:=cost f
  have hr:=f.hr;have b0:=f.hq;have p0:=f.hp;have h:=f.hw;have e:=f.b
  refine ⟨by grind,?_⟩
  by_cases d : p=1
  · subst p
    have q0:=thin f
    left
    by_cases c : q≤12
    · have h1:=q0.2.2 c
      have g1 : 5*A-16*r≤5*b := by
        apply Int.le_of_mul_le_mul_left (a:=27*r-9) _ (by omega)
        grind
      omega
    omega
  omega

def budget (r : Int) (a : HalfCore.Seq) (i m : Nat) :=
  phase r a (i+1) m+13*phase r a i m-26*m
theorem book (s : Word r a u) (hr : 45≤r) (g : phase r a (i+1) k≤9*k+9*r-a i-1)
    (t : 4*(k:Int)≤5*r) (e : m≤k) :
    saved r (a (i+1)) (a (i+3*m+1)) (a (i+3*m)) (phase r a i m) (budget r a i m) m := by
  induction m with
  | zero =>
    simp only [budget,phase,total,Nat.mul_zero,Nat.add_zero,Int.natCast_zero,Int.mul_zero,
      Int.sub_zero,Int.add_zero]
    exact ⟨by rw [Int.sub_zero];exact Int.le_max_left _ _,Or.inr ⟨by omega,by omega⟩⟩
  | succ m ih =>
    have f:=first s hr g t (m:=m) e
    unfold inside at f
    have l:=move f (ih (by omega))
    have v : budget r a i (m+1)=budget r a i m+(u (i+3*m+2)+13*u (i+3*m+1)-26) := by
      unfold budget;rw [grow s,grow s,show i+1+3*m+1=i+3*m+2 by omega];omega
    rw [v,grow s,show i+3*(m+1)=i+3*m+3 by omega]
    exact l

theorem extraOne (s : Word r a u) (hr : 45≤r) (pa : per (3*k+1) a) (pu : per (3*k+1) u)
    (bad : total a 0 (3*k+1)<9*r*(3*k+1:Nat)) :
    623*r-1164≤500*(k:Int) := by
  obtain ⟨i,h,_⟩:=critical s pa pu bad
  by_cases t : 4*(k:Int)≤5*r
  · obtain ⟨a1,a2⟩:=sums s pa bad i
    have v:=(book s hr a2 t (m:=k) (by omega)).2
    unfold budget at v;unfold small S at h;unfold S at a1;omega
  omega
end E612.Ascent
