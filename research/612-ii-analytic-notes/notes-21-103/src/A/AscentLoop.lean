import AscentPath
namespace E612.Ascent
open Ledger Excursion HalfCore
set_option maxHeartbeats 6500000
set_option linter.unusedVariables false
variable {r x y z p q w L R j s h d : Int} {a u : HalfCore.Seq} {i k l n m : Nat}

theorem low (f : Word r a u) (pa : per (3*k) a) (bad : total a 0 (3*k)<9*r*(3*k:Nat))
    (i : Nat) : ∃ n, n<k ∧ a (i+3*n+2)<10*r := by
  by_cases t : ∃ n, n<k ∧ a (i+3*n+2)<10*r
  · exact t
  have g : ∀ n : Nat, n≤k →
      118*(n:Int)≤2*phase r a i n+9*phase r a (i+1) n+2*phase r a (i+2) n := by
    intro n e
    induction n with
    | zero => simp [phase,total]
    | succ n ih =>
      have :=ih (by omega)
      have v:=grade10 (atWord f (i+3*n)) (by apply Int.le_of_not_gt;intro w;exact t ⟨n,e,w⟩)
      rw [grow f,grow f,grow f,
        show i+1+3*n+1=i+3*n+2 by omega,show i+2+3*n+1=i+3*n+3 by omega]
      omega
  have :=g k (by omega)
  have :=average pa bad i;have :=average pa bad (i+1);have :=average pa bad (i+2)
  omega

theorem travel (s : Word r a u) (pa : per (3*k) a) (bad : total a 0 (3*k)<9*r*(3*k:Nat))
    (i : Nat) :
    cut r a i≤6*r+8*k-1 ∨ 8*cut r a i≤98*r+30*k-30 := by
  by_cases g : ∀ n, n<k → 6*r+2≤a (i+3*n+2)
  · obtain ⟨l,m,h⟩:=low s pa bad i
    have e:=over s g (show l≤k by omega)
    have z : top r a i l=0 := by
      have :=s.triple (i+3*l);have :=s.hu (i+3*l);have :=s.hr
      unfold top lift cut S;omega
    have e0 : top r a i 0=lift r (cut r a i) := rfl
    have e1 : top r a i k=lift r (cut r a i) := by
      unfold top cut S
      rw [show i+3*k+1=i+1+3*k by omega,pa,pa]
    rw [z,e0,e1] at e
    have :=average pa bad i;have :=average pa bad (i+1);have :=average pa bad (i+2)
    unfold toll lift at e
    right;omega
  simp only [Classical.not_forall,Int.not_le] at g
  obtain ⟨l,m,w⟩:=g
  have e:=oscillation s pa bad (i+2) (h:=l) (by omega)
  rw [show i+2+3*l=i+3*l+2 by omega] at e
  have :=s.triple i;have :=s.hu i
  unfold cut S;left;omega

theorem multiple (s : Word r a u) (pa : per (3*k) a) (pu : per (3*k) u)
    (bad : total a 0 (3*k)<9*r*(3*k:Nat)) :
    38*r+26≤24*(k:Int) ∧ 129*r-189≤80*(k:Int) := by
  obtain ⟨j,l,_⟩:=critical s pa pu bad
  have :=travel s pa bad j
  unfold cut at this;unfold small at l
  have :=s.hr;omega
end E612.Ascent
