import AscentRates
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

def lift (r y : Int) := 2*max 0 (y-10*r)+max 0 (y-13*r)+max 0 (y-16*r)
def cut (r : Int) (a : HalfCore.Seq) (i : Nat) := 27*r-9-S a i
def toll (r : Int) (a : HalfCore.Seq) (i k : Nat) :=
  6*(phase r a i k+3*phase r a (i+1) k+phase r a (i+2) k-40*k)

theorem one (v : Pair r y p q w) (g : 6*r+2≤y) :
    lift r (y-p)-lift r (y-w)≤6*(p+3*q+w-40) ∧
    lift r (y-w)-lift r (y-p)≤6*(p+3*q+w-40) := by
  have a:=v.hp;have b:=v.hw;have f:=v.hr;have t:=grade6 v g
  unfold lift
  by_cases d : y<10*r
  · omega
  have k:=grade10 v (by omega)
  by_cases e : y<13*r
  · omega
  have m:=grade13 v (by omega)
  by_cases i : y<16*r
  · omega
  have z:=grade16 v (by omega)
  omega

theorem step (s : Word r a u) (g : 6*r+2≤a (i+2)) :
    let b:=6*(u (i+1)+3*u (i+2)+u (i+3)-40)
    lift r (cut r a i)-lift r (cut r a (i+3))≤b ∧
    lift r (cut r a (i+3))-lift r (cut r a i)≤b := by
  have e:=s.triple i;have f:=s.triple (i+2)
  simp only [Nat.add_assoc,Nat.reduceAdd] at f
  have t : cut r a i=a (i+2)-u (i+1) := by unfold cut S;omega
  have v : cut r a (i+3)=a (i+2)-u (i+3) := by unfold cut S;rw [show i+3+1=i+4 by omega];omega
  rw [t,v];exact one (atWord s i) g

def debit (u : HalfCore.Seq) (i : Nat) := 6*(u (i+1)+3*u (i+2)+u (i+3)-40)
theorem growToll (s : Word r a u) (i m : Nat) :
    toll r a i (m+1)=toll r a i m+debit u (i+3*m) := by
  unfold toll debit
  rw [grow s,grow s,grow s,
    show i+1+3*m+1=i+3*m+2 by omega,show i+2+3*m+1=i+3*m+3 by omega]
  omega

def top (r : Int) (a : HalfCore.Seq) (i m : Nat) := lift r (cut r a (i+3*m))
theorem over (s : Word r a u) (g : ∀ l, l<m → 6*r+2≤a (i+3*l+2)) (v : n≤m) :
    top r a i 0+top r a i m-2*top r a i n≤toll r a i m := by
  suffices top r a i 0-top r a i m≤toll r a i m ∧
      ∀ n, n≤m → top r a i 0+top r a i m-2*top r a i n≤toll r a i m from this.2 n v
  clear v
  induction m with
  | zero =>
    have t : toll r a i 0=0 := by simp [toll,phase,total]
    exact ⟨by omega,fun n h=>by rw [show n=0 by omega];omega⟩
  | succ m ih =>
    obtain ⟨l,t⟩:=ih (fun l h=>g l (by omega))
    have z:=step s (g m (by omega))
    change lift r (cut r a (i+3*m))-lift r (cut r a (i+3*m+3))≤debit u (i+3*m) ∧
      lift r (cut r a (i+3*m+3))-lift r (cut r a (i+3*m))≤debit u (i+3*m) at z
    rw [show i+3*m+3=i+3*(m+1) by omega] at z
    change top r a i m-top r a i (m+1)≤debit u (i+3*m) ∧
      top r a i (m+1)-top r a i m≤debit u (i+3*m) at z
    rw [growToll s]
    exact ⟨by omega,fun n v=>by
      by_cases f : n=m+1
      · rw [f];omega
      · have :=t n (by omega);omega⟩
end E612.Ascent
