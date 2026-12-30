import CanopyWhole
namespace E612.Canopy
open Large HalfCore Ash Ivy
set_option maxHeartbeats 7500000
set_option maxRecDepth 8000
set_option linter.unusedVariables false
variable {T Q v h H M g s f e j' l' D C : Int}
variable {a u : HalfCore.Seq}
variable {lev : Nat → Int}
variable {D0 E0 K0 L0 S0 S1 a0 b0 U0 V0 W0 R0 P0 i0 j0 : Int}
variable {I J K N : Node} {r t x y z p q d b c i j : Int} {A B L R X Y Z U V : Pt} {xs ys : List Pt} {n m k l : Nat} {w : Nat → Pt}

def blank (r : Int) (a : HalfCore.Seq) (i : Nat) : Int :=
  if a i>r-6 ∧ a (i+1)>r-6 ∧ a (i+2)>r-6 ∧ a (i+3)>r-6 then 1 else 0

theorem blankPeriod (pa : per n a) : per n (blank r a) := by
  intro i;unfold blank
  rw [show i+n+1=i+1+n by omega, show i+n+2=i+2+n by omega,show i+n+3=i+3+n by omega]
  rw [pa,pa,pa,pa]

theorem blankTick (h : ∀ i, (w i).a=a i) (i : Nat) :
    tick r w i = blank r a (i+1) := by
  unfold tick blank
  simp only [h,Nat.add_assoc,Nat.reduceAdd]

def chart (r : Int) (a : HalfCore.Seq) (i : Nat) :=
  3*weight r*(total a 1 i-9*r*(i:Int))-rate r*(i:Int)+60*weight r*total (blank r a) 1 i

def income (r : Int) (a : HalfCore.Seq) (n : Nat) :=
  3*weight r*(total a 0 n-9*r*(n:Int))-rate r*(n:Int)+60*weight r*total (blank r a) 0 n

theorem chartStep (r : Int) (h : ∀ i, (w i).a=a i) (i : Nat) :
    chart r a (i+1) = chart r a i + net r w i := by
  unfold chart net
  rw [HalfCore.join a 1 i 1,HalfCore.join (blank r a) 1 i 1,blankTick h,h]
  simp only [total,Int.add_zero,Nat.add_comm 1 i,Int.natCast_add,Int.natCast_one]
  grind

theorem chartLaps (pa : per n a) (i k : Nat) :
    chart r a (i+n*k) = chart r a i + k*income r a n := by
  unfold chart income
  rw [HalfCore.join a,HalfCore.join (blank r a),HalfCore.laps pa,HalfCore.laps (blankPeriod pa)]
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

theorem existTrack (hr : 16≤r) (g : Input r 9 n a u) :
    ∃ w : Nat → Pt, (∀ i, (w i).a=a i) ∧ Track r w (chart r a) := by
  obtain ⟨w,h,d⟩:=inputWalk (nineWide hr) g
  exact ⟨w,h,hr,d.good,d.check,chartStep r h⟩
end E612.Canopy
