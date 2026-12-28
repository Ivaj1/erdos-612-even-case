import Divider
namespace E612.Spacing
open Seams Ledger Spine
set_option maxHeartbeats 2800000
set_option linter.unusedVariables false
variable {r L x y z p q v w : Int}
variable {a u : Ledger.Seq} {i j k n m : Nat}

variable {H e : Int}
def rent (u : Ledger.Seq) (i n : Nat) :=
  HalfCore.total u (i+1) n-9*(n:Int)
theorem splice (u : Ledger.Seq) (i m n : Nat) :
    rent u i (m+n)=rent u i m+rent u (i+m) n := by
  unfold rent
  rw [HalfCore.join,show i+1+m=i+m+1 by omega]
  omega
theorem three (u : Ledger.Seq) (i : Nat) :
    rent u i 3=u (i+1)+u (i+2)+u (i+3)-27 := by
  simp [rent,HalfCore.total,Nat.add_assoc]
  <;> omega

def post (a : Ledger.Seq) (i : Nat) := a (i+2)-a i
def amount (u : Ledger.Seq) (i : Nat) := u (i+2)+u (i+3)
structure Stretch (r : Int) (a : Ledger.Seq) (i k : Nat) (H : Int) : Prop where
  small : ∀ j, j≤k → a (i+3*j+1)≤H
  clearL : ∀ j, j<k → ¬mark r a (i+3*j+1)
  clearR : ∀ j, j<k → ¬mark r a (i+3*j+3)

theorem trim (h : Stretch r a i k H) (len : j+m≤k) :
    Stretch r a (i+3*j) m H := by
  constructor
  · intro t b
    rw [show i+3*j+3*t=i+3*(j+t) by omega]
    exact h.small _ (by omega)
  · intro t b
    rw [show i+3*j+3*t=i+3*(j+t) by omega]
    exact h.clearL _ (by omega)
  · intro t b
    rw [show i+3*j+3*t=i+3*(j+t) by omega]
    exact h.clearR _ (by omega)

theorem first (s : Word r a u) (h : Stretch r a i (k+1) H) (cap : H≤2*r) :
    26≤amount u i ∧ (H≤r → 27≤amount u i) ∧
      28≤amount u i+min (u (i+1)) (u (i+4)) := by
  have va := h.small 0 (by omega)
  have vb := h.small 1 (by omega)
  have b1 := h.clearL 0 (by omega)
  have b2 := h.clearR 0 (by omega)
  have t := s.triple (i+1)
  have f := s.triple (i+2)
  have c := pair s (i+1)
  have d := pair s (i+2)
  simp only [mark,Nat.mul_zero,Nat.mul_one,Nat.add_zero,Nat.add_assoc,Nat.reduceAdd] at va vb b1 b2 t f c d
  have c2 : ¬lit r (a (i+3)) (a (i+4)) := by unfold lit at *; omega
  have sub : Tile r (a (i+1)) (a (i+2)) (a (i+3)) (a (i+4)) (u (i+1)) (u (i+2)) (u (i+3)) (u (i+4)) :=
    ⟨s.hr,s.hu i,s.hu (i+3),s.hu (i+1),s.hu (i+2),by omega,by omega,b1,c2,t,f,pair s i,c,d⟩
  obtain ⟨a1,a2,a3⟩ := tile sub
  exact ⟨a1,fun _ => a2 (by omega) (by omega),a3⟩

theorem normal (s : Word r a u) (h : Stretch r a i k H) (cap : H≤2*r) :
    (k:Int)-8≤rent u i (3*k+1) := by
  induction k generalizing i with
  | zero =>
    have := s.hu i
    simp [rent,HalfCore.total]
    <;> omega
  | succ k ih =>
    have v := (first s h cap).2.2
    unfold amount at v
    have g := ih (trim (j:=1) h (by omega))
    rw [Nat.mul_one] at g
    rw [show 3*(k+1)+1=3+(3*k+1) by omega,splice,three]
    omega

theorem along (s : Word r a u) (i : Nat) :
    amount u i=post a i-post a (i+3)+u (i+1)+u (i+4) := by
  have h := s.triple i;have t := s.triple (i+1)
  have d := s.triple (i+2); have c := s.triple (i+3)
  unfold amount post
  simp only [Nat.add_assoc,Nat.reduceAdd] at t d c ⊢
  omega
end E612.Spacing
